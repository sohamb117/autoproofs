/* Experimental exact main-orbit evaluator for Lucy's Moonlight.

   Build: gcc -O3 -std=c11 -D_POSIX_C_SOURCE=200809L main_recursive.c -lgmp -o probe
   Run:   probe TARGET_COST MAX_STEPS OUTPUT_BINARY [MAX_SECONDS]

   F(3q)=8q+3; F(3q+1)=8q+11; F(3q+2)=8q+12.
   Costs are 1,2,2. For every k and n=3^k*q+r:
       F^k(n)=8^k*q+F^k(r),
   and the k costs depend only on r. advance() strips this quotient, then
   computes the low orbit in two recursive halves. This is exact arithmetic
   using the published main map, not a Lean-certified evaluator or proof
   about the blank-tape machine. Step/time limits report unresolved.
   MAX_SECONDS defaults to 570 and must be between 1 and 600. An interrupted
   recursive query is discarded; output retains the last completed state.
   The deadline is cooperative: one GMP operation or cached-power build may
   finish after it. It is not a strict wall-clock timeout.
   The query always starts at C(TARGET_COST,8), so n starts at 4.
   No reachability from the blank tape is asserted for that checkpoint.
   The output file is unsigned big-endian n=b/2, without leading zeros.
*/
#include <errno.h>
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct Power Power;
struct Power { unsigned long k; mpz_t value; Power *left,*right; };
typedef struct { unsigned long modulus; uint64_t *value; uint8_t *cost; } Table;
static Power powers[4096];
static unsigned power_count;
static Table tables[11];
static const unsigned addend[3]={3,11,12};
static double deadline;
static unsigned long visited;
static int timed_out;
static double seconds(void);

static unsigned long argument(const char *s) {
  char *end;errno=0;unsigned long result=strtoul(s,&end,10);
  if(errno||!s[0]||*end||s[0]=='-'){fprintf(stderr,"Invalid nonnegative integer: %s\n",s);exit(2);}
  return result;
}
static void build_tables(void) {
  tables[0]=(Table){1,calloc(1,sizeof(uint64_t)),calloc(1,1)};
  if(!tables[0].value||!tables[0].cost)abort();
  uint64_t multiplier=1;
  for(unsigned k=1;k<=10;k++) {
    Table *old=&tables[k-1],*t=&tables[k];t->modulus=3*old->modulus;
    t->value=malloc(t->modulus*sizeof(uint64_t));t->cost=malloc(t->modulus);
    if(!t->value||!t->cost)abort();
    for(unsigned long r=0;r<t->modulus;r++) {
      unsigned long next=8*(r/3)+addend[r%3],q=next/old->modulus,low=next%old->modulus;
      t->value[r]=multiplier*q+old->value[low];t->cost[r]=(r%3==0?1:2)+old->cost[low];
      /* Verify every table entry by a separate scalar recurrence. */
      uint64_t scalar=r;unsigned cost=0;
      for(unsigned j=0;j<k;j++){unsigned digit=scalar%3;cost+=digit==0?1:2;scalar=8*(scalar/3)+addend[digit];}
      if(scalar!=t->value[r]||cost!=t->cost[r])abort();
    }
    multiplier*=8;
  }
}
static Power *power(unsigned long k) {
  for(unsigned i=0;i<power_count;i++)if(powers[i].k==k)return &powers[i];
  if(power_count==4096)abort();
  Power *p=&powers[power_count++];p->k=k;mpz_init(p->value);
  if(k<=10){mpz_ui_pow_ui(p->value,3,k);p->left=p->right=NULL;}
  else{p->left=power(k/2);p->right=power(k-k/2);mpz_mul(p->value,p->left->value,p->right->value);}
  return p;
}
static unsigned long advance(mpz_t n,Power *p) {
  if((visited++ & 1023UL)==0 && seconds()>=deadline){timed_out=1;return 0;}
  unsigned long k=p->k;
  if(k<=10){
    Table *t=&tables[k];unsigned long r=mpz_fdiv_q_ui(n,n,t->modulus);
    mpz_mul_2exp(n,n,3*k);mpz_add_ui(n,n,t->value[r]);return t->cost[r];
  }
  if(mpz_cmp(n,p->value)<0){
    unsigned long cost=advance(n,p->left);
    if(timed_out)return 0;
    cost+=advance(n,p->right);
    return timed_out?0:cost;
  }
  mpz_t quotient;mpz_init(quotient);mpz_fdiv_qr(quotient,n,n,p->value);
  unsigned long cost=advance(n,p->left);
  if(!timed_out)cost+=advance(n,p->right);
  if(timed_out){mpz_clear(quotient);return 0;}
  mpz_mul_2exp(quotient,quotient,3*k);mpz_add(n,n,quotient);mpz_clear(quotient);return cost;
}
static double seconds(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
int main(int argc,char **argv) {
  if(argc!=4&&argc!=5){fprintf(stderr,"Usage: probe TARGET_COST MAX_STEPS OUTPUT_BINARY [MAX_SECONDS]\n");return 2;}
  if(sizeof(unsigned long)!=8){fprintf(stderr,"Requires 64-bit unsigned long.\n");return 2;}
  unsigned long target=argument(argv[1]),maxsteps=argument(argv[2]);
  if(maxsteps>200000000||target>400000000){fprintf(stderr,"Bounded parameters exceeded.\n");return 2;}
  unsigned long runtime_limit=argc==5?argument(argv[4]):570;
  if(runtime_limit<1||runtime_limit>600){fprintf(stderr,"Runtime limit must be 1..600 seconds.\n");return 2;}
  double started=seconds();deadline=started+runtime_limit;build_tables();double built=seconds();
  mpz_t n,work;mpz_init2(n,maxsteps*3/2+1024);mpz_init2(work,maxsteps*3/2+1024);mpz_set_ui(n,4);
  unsigned long steps=0,cost=0,queries=0;
  const char *stop="step_limit",*action="unresolved";
  while(1){
    unsigned long left=target-cost;
    if(left==0){stop="boundary";action="zero_counter";break;}
    if(left==1){unsigned long r=mpz_fdiv_ui(n,3);if(r!=0){stop="boundary";action=r==1?"reset":"halt";break;}}
    if(steps==maxsteps)break;
    unsigned long k=left<2?1:left/2;if(k>maxsteps-steps)k=maxsteps-steps;
    Power *p=power(k);
    if(seconds()>=deadline){stop="time_limit";break;}
    mpz_set(work,n);
    unsigned long consumed=advance(work,p);
    if(timed_out){stop="time_limit";break;}
    if(consumed>left)abort();
    mpz_swap(n,work);cost+=consumed;steps+=k;queries++;
  }
  double ended=seconds();size_t bytes=0;
  void *data=mpz_export(NULL,&bytes,1,1,1,0,n);FILE *file=fopen(argv[3],"wb");
  if(!file||fwrite(data,1,bytes,file)!=bytes||fclose(file))abort();
  free(data);
  printf("{\"target_cost\":%lu,\"max_steps\":%lu,\"main_steps\":%lu,\"cost_consumed\":%lu,\"remaining\":%lu,\"n_mod_3\":%lu,\"n_bits\":%zu,\"advance_calls\":%lu,\"cached_powers\":%u,\"stop\":\"%s\",\"action\":\"%s\",\"table_seconds\":%.6f,\"run_seconds\":%.6f,\"binary_bytes\":%zu,\"whole_machine_status\":\"unresolved\"}\n",target,maxsteps,steps,cost,target-cost,mpz_fdiv_ui(n,3),mpz_sizeinbase(n,2),queries,power_count,stop,action,built-started,ended-built,bytes);
  for(unsigned i=0;i<power_count;i++)mpz_clear(powers[i].value);
  for(unsigned i=0;i<=10;i++){free(tables[i].value);free(tables[i].cost);}
  mpz_clear(n);mpz_clear(work);return 0;
}
