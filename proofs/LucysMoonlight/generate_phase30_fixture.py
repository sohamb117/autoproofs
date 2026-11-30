"""Emit a core-Lean, kernel-checked finite-table validation fixture.
The input JSON is untrusted: every semantic finite obligation is proved in Lean.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', type=Path, help='untrusted phase-30 exported tables JSON')
parser.add_argument('output', type=Path, help='generated Lean file')
args=parser.parse_args()
src,out=args.source,args.output
source_bytes=src.read_bytes()
x=json.loads(source_bytes)
if (x['target']['a_decimal'],x['target']['b_decimal']) != ('30','8'):
    raise ValueError('This validation fixture is specifically C(30,8)')
Q=len(x['dfa']['transitions'])
lines=['-- Source JSON SHA-256: '+sha256(source_bytes).hexdigest(), '''import proofs.LucysMoonlight.PairedTernary
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Autoproofs.LucysMoonlight.Phase30Fixture
open MainPhaseAutomata PairedTernary
instance {A B : Type} (p : A × B → Prop) [Decidable (∀ a b, p (a,b))] :
    Decidable (∀ x, p x) := decidable_of_iff (∀ a b, p (a,b))
      ⟨fun h ⟨a,b⟩ => h a b, fun h a b => h (a,b)⟩
/-! Validation of the exported DFA for the arbitrary start C(30,8).
No blank reachability or large-checkpoint membership is asserted. -/
''']
def emit(s):
 if ' : Array ' in s and ' := #[' in s:
  header,body=s.split(' := #[',1);body=body[:-1]
  name,typ=header[4:].split(' : Array ',1)
  items=[];depth=0;start=0
  for i,ch in enumerate(body):
   if ch in '([{':depth+=1
   if ch in ')]}':depth-=1
   if ch==',' and depth==0:items.append(body[start:i].strip());start=i+1
  items.append(body[start:].strip())
  def tree(lo,hi):
   if len(set(items[lo:hi]))==1:return items[lo]
   mid=(lo+hi)//2
   return f'(if i < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
  s=f'def {name} (i : Nat) : {typ} := '+tree(0,len(items))
 lines.append(s)
def arr(vals):return '#['+', '.join(map(str,vals))+']'
def tup(vals):return '('+', '.join(map(str,vals))+')'
def digit(symbol):return tup(divmod(symbol,3))
emit(f'abbrev Q := Fin {Q}')
emit('def transitionTable : Array Q := '+arr(sum(x['dfa']['transitions'],[])))
emit('def delta (q : Q) (d : Digit) : Q := transitionTable (9*q.val + 3*d.1.val+d.2.val)')
emit('def acceptanceTable : Array Bool := '+arr(str(b).lower() for b in x['dfa']['accepting']))
emit('def accept (q : Q) : Prop := acceptanceTable q.val = true')
emit('instance (q : Q) : Decidable (accept q) := inferInstanceAs (Decidable (_ = _))')
emit('theorem padding : ∀ q : Q, accept (delta q zeroDigit) ↔ accept q := by decide +kernel')
for prefix,key in [('zero','zero_language_states'),('reset','reset_language_states')]:
    flags=[i in x[key] for i in range(Q)]
    emit(f'def {prefix}Table : Array Bool := '+arr(str(b).lower() for b in flags))
    emit(f'def {prefix}States (q : Q) : Prop := {prefix}Table q.val = true')
    emit(f'instance (q : Q) : Decidable ({prefix}States q) := inferInstanceAs (Decidable (_ = _))')
    init='0' if prefix=='zero' else '(delta 0 resetDigit)'
    emit(f'theorem {prefix}Initial : {prefix}States {init} := by decide +kernel')
    emit(f'theorem {prefix}Closed : ∀ (q : Q) (d : Digit), {prefix}States q → d.1.val = 0 → {prefix}States (delta q d) := by decide +kernel')
    emit(f'theorem {prefix}Reject : ∀ q : Q, {prefix}States q → ¬ accept q := by decide +kernel')
emit('def coeff (e : Fin 2) : Four := if e = 0 then ⟨1,0,-1,0⟩ else ⟨0,-8,0,3⟩')
emit('def digitSum (e : Fin 2) (d : JointDigit) : Int := linear (coeff e) (toFour d)')
emit('''theorem digitSum_value (word : List JointDigit) (e : Fin 2) :
    weightedValue (word.map (digitSum e)) = linear (coeff e) (decodeFour (word.map toFour)) := by
  simpa only [List.map_map, Function.comp_def, digitSum] using weighted_linear (coeff e) (word.map toFour)
''')
for bi,b in enumerate(x['branches']):
    name=b['name']; R=len(b['carry_states']); N=len(b['product_states'])
    emit('namespace '+name)
    emit(f'abbrev R := Fin {R}\nabbrev PIndex := Fin {N}')
    emit('def carryTable : Array (Int × Int) := '+arr(tup(t) for t in b['carry_states']))
    emit('def value (r : R) (e : Fin 2) : Int := if e = 0 then (carryTable r.val).1 else (carryTable r.val).2')
    constants=[e['constant'] for e in b['equations']]
    emit(f'def constant (e : Fin 2) : Int := if e = 0 then {constants[0]} else {constants[1]}')
    entries=[]; indices=[]
    for edges in b['edges']:
        row=[0]*81
        for j,e in enumerate(edges):
            da,db,dc,dd=e['digits']
            entries.append(f'((({da},{db}),({dc},{dd})),{e["target_relation_state"]})')
            row[9*e['input_symbol']+e['output_symbol']]=j
        indices.extend(row)
    emit('def edgeTable : Array (JointDigit × R) := '+arr(entries))
    emit('def entry (r : R) (j : Fin 9) : JointDigit × R := edgeTable (9*r.val+j.val)')
    emit('def symbol (d : JointDigit) : Nat := 27*d.1.1.val+9*d.1.2.val+3*d.2.1.val+d.2.2.val')
    emit('def edgeIndexTable : Array (Fin 9) := '+arr(indices))
    emit('def edgeIndex (r : R) (d : JointDigit) : Fin 9 := edgeIndexTable (81*r.val+symbol d)')
    emit('def guard (r : R) (d : JointDigit) : Prop := ∀ e : Fin 2, (value r e+digitSum e d)%3 = 0')
    emit('instance (r : R) (d : JointDigit) : Decidable (guard r d) := inferInstanceAs (Decidable (∀ e : Fin 2, (value r e+digitSum e d)%3 = 0))')
    emit('def edge (r : R) (d : JointDigit) (z : R) : Prop := ∃ j : Fin 9, (entry r j).1 = d ∧ z = (entry r j).2')
    emit('theorem initialCarry : ∀ e : Fin 2, value 0 e = -constant e := by decide +kernel')
    emit('theorem exactTable : ∀ (r : R) (j : Fin 9) (e : Fin 2), 3*value (entry r j).2 e = value r e+digitSum e (entry r j).1 := by decide +kernel')
    emit('theorem completeTable : ∀ (r : R) (d : JointDigit), guard r d → (entry r (edgeIndex r d)).1 = d := by decide +kernel')
    emit("""theorem exactEdge : ∀ r d z, edge r d z → ∀ e, 3*value z e = value r e+digitSum e d := by
  rintro r d z ⟨j,hd,rfl⟩ e
  rw [← hd]
  exact exactTable r j e
theorem completeEdge : ∀ r d, (∀ e, (value r e+digitSum e d)%3=0) → ∃ z, edge r d z := by
  intro r d hg
  exact ⟨(entry r (edgeIndex r d)).2,edgeIndex r d,completeTable r d hg,rfl⟩
""")
    products=[tuple(t) for t in b['product_states']]; pids={t:i for i,t in enumerate(products)}
    emit('def productTable : Array (R × Q × Q) := '+arr(tup(t) for t in products))
    emit('def product (i : PIndex) : R × Q × Q := productTable i.val')
    pnxt=[]
    for r,qi,qo in products:
        for e in b['edges'][r]:
            xx,yy=e['input_symbol'],e['output_symbol']
            t=(e['target_relation_state'],x['dfa']['transitions'][qi][xx],x['dfa']['transitions'][qo][yy])
            pnxt.append(pids[t])
    emit('def productNextTable : Array PIndex := '+arr(pnxt))
    emit('def productNext (i : PIndex) (j : Fin 9) : PIndex := productNextTable (9*i.val+j.val)')
    emit('def member (r : R) (qi qo : Q) : Prop := ∃ i : PIndex, product i = (r,qi,qo)')
    emit('theorem initialProduct : member 0 0 0 := ⟨0,rfl⟩')
    emit("""theorem productEdges : ∀ (i : PIndex) (j : Fin 9),
    product (productNext i j) = ((entry (product i).1 j).2,
      delta (product i).2.1 (entry (product i).1 j).1.1,
      delta (product i).2.2 (entry (product i).1 j).1.2) := by decide +kernel

theorem closed : ∀ r qi qo d z, member r qi qo → edge r d z →
    member z (delta qi d.1) (delta qo d.2) := by
  rintro r qi qo d z ⟨i,hi⟩ ⟨j,hd,hz⟩
  refine ⟨productNext i j, ?_⟩
  have hp := productEdges i j
  simp only [hi] at hp
  rw [hd,← hz] at hp
  exact hp

theorem finalProducts : ∀ i : PIndex,
    (∀ e : Fin 2, value (product i).1 e = 0) →
      accept (product i).2.1 → accept (product i).2.2 := by decide +kernel

theorem noBadFinal : ∀ r qi qo, member r qi qo → (∀ e, value r e=0) → accept qi → accept qo := by
  rintro r qi qo ⟨i,hi⟩ hz ha
  have h := finalProducts i
  rw [hi] at h
  exact h hz ha
""")
    emit(f'''theorem preserve (word : List JointDigit)
    (hrel : (decode (word.map Prod.fst)).1 = (decode (word.map Prod.snd)).1+{constants[0]} ∧
      3*(decode (word.map Prod.snd)).2 = 8*(decode (word.map Prod.fst)).2+{constants[1]}) :
    accept (dfaRun (fun q d => delta q d.1) 0 word) →
      accept (dfaRun (fun q d => delta q d.2) 0 word) := by
  apply checked_tables_preserve edge value digitSum constant 0 initialCarry exactEdge completeEdge
    (fun q d => delta q d.1) (fun q d => delta q d.2) accept member 0 initialProduct closed noBadFinal word
  intro e
  rw [digitSum_value,decode_joint]
  rcases e with ⟨e,he⟩
  have hh : e=0 ∨ e=1 := by omega
  rcases hh with rfl | rfl <;> simp [coeff,constant,linear] <;> omega
end {name}
''')
emit('''theorem mainWords (word : List JointDigit)
    (h : MainRelation (decode (word.map Prod.fst)) (decode (word.map Prod.snd))) :
    accept (dfaRun (fun q d => delta q d.1) 0 word) →
      accept (dfaRun (fun q d => delta q d.2) 0 word) := by
  rcases h with h | h | h
  · exact main0.preserve word h
  · exact main1.preserve word h
  · exact main2.preserve word h

theorem certificate : MainPhaseCertificate (Numeric delta accept 0) :=
  numeric_main_phase_certificate delta accept 0 padding zeroStates resetStates
    zeroInitial zeroClosed zeroReject resetInitial resetClosed resetReject mainWords
''')
word='['+', '.join(digit(s) for s in x['target']['word'])+']'
emit(f'theorem target_member : Numeric delta accept 0 30 8 := by\n  exact ⟨{word}, by decide +kernel, by decide +kernel⟩')
emit('''theorem fixture_halts : ∃ n, n ≤ 30 ∧ Autoproofs.LucysMoonlight.run n (some (30,8)) = none :=
  main_phase_certificate_halts certificate 30 8 target_member
#print axioms certificate
#print axioms fixture_halts
end Autoproofs.LucysMoonlight.Phase30Fixture
''')
out.write_text('\n\n'.join(lines))
print(out, out.stat().st_size)
