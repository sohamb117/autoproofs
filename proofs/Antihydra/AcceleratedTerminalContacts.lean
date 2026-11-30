import proofs.Antihydra.AcceleratedTerminalForest
import proofs.Antihydra.AcceleratedReturn

namespace Antihydra.AcceleratedTerminalContacts

open AcceleratedTerminalForest AcceleratedDouble AcceleratedReturn

/-- Start of a three-zero block that takes the block surplus from one to zero. -/
def Descent (t k : ℕ) : Prop := evens (3*t)=t+1 ∧ shifted (3*t)=8*k

private theorem height_pos (n : ℕ) : 0<height n 8 := by
  induction n with
  | zero => decide
  | succ n ih => rw [height]; omega

private theorem count_step (n : ℕ) : evens (n+1)=evens n+shifted n%2 := by
  have pos := height_pos n
  unfold shifted
  by_cases h : height n 8%2=0 <;> simp [evens,h] <;> omega

private theorem step (n : ℕ) : shifted (n+1)=Z (shifted n) := by
  have pos := height_pos n
  unfold shifted Z
  rw [height]
  omega

theorem future (s n : ℕ) : shifted (s+n)=Z^[n] (shifted s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,step,ih,Function.iterate_succ_apply']

private def weight (x : ℕ) := x%2+Z x%2+Z (Z x)%2

private theorem block_count (t : ℕ) :
    evens (3*(t+1))=evens (3*t)+weight (shifted (3*t)) := by
  rw [show 3*(t+1)=((3*t+1)+1)+1 by omega,count_step,count_step,count_step]
  simp only [step,weight]
  omega

private theorem empty_iff (x : ℕ) : weight x=0 ↔ x%8=0 := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r<8 ∧ x=8*q+r :=
    ⟨x/8,x%8,Nat.mod_lt _ (by decide),by omega⟩
  interval_cases r <;> unfold weight Z <;> omega

private theorem neutral_iff (x : ℕ) : x%2=1 ∧ weight x=1 ↔ x%8=5 := by
  unfold weight Z
  omega

private theorem descent_data {t k : ℕ} (d : Descent t k) :
    evens (3*(t+1))=t+1 ∧ shifted (3*(t+1))=27*k := by
  have z : weight (shifted (3*t))=0 := (empty_iff _).mpr (by rw [d.2]; omega)
  constructor
  · rw [block_count,d.1,z,Nat.add_zero]
  · rw [show 3*(t+1)=((3*t+1)+1)+1 by omega,step,step,step,d.2]
    unfold Z
    omega

private theorem entry {J : ℕ} (h : First (3*J+1)) (i : ℕ) (hi : i≤J)
    (pos : 0<i) (contact : evens (3*i)=i) :
    ∃ t k, Descent t k ∧ t<i ∧ ∀ l, t<l → l<i → shifted (3*l)%8=5 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have safe := h.2 (3*i) (by omega)
    have c := block_count i
    by_cases old : evens (3*i)=i
    · have ip : 0<i := by
        by_contra! bad
        obtain rfl : i=0 := by omega
        exact (by decide : evens (3*1)≠1) contact
      obtain ⟨t,k,d,ti,run⟩ := ih (by omega) ip old
      have prior := h.2 (3*i+1) (by omega)
      rw [count_step,old] at prior
      have odd : shifted (3*i)%2=1 := by omega
      have weightOne : weight (shifted (3*i))=1 := by omega
      have neutral := (neutral_iff _).mp ⟨odd,weightOne⟩
      refine ⟨t,k,d,by omega,fun l tl li => ?_⟩
      by_cases eq : l=i
      · simpa [eq] using neutral
      · exact run l tl (by omega)
    · have prev : evens (3*i)=i+1 := by omega
      have done : weight (shifted (3*i))=0 := by omega
      have mod := (empty_iff _).mp done
      exact ⟨i,shifted (3*i)/8,⟨prev,by omega⟩,by omega,by intros; omega⟩

/-- At the first failing round, the last descent is followed by copies of
    100 and a zero. The indices in the existential start at the descent exit. -/
theorem first_descent {N : ℕ} (h : First N) :
    ∃ t k r, Descent t k ∧ N=3*(t+1+r)+1 ∧
      (∀ i<r, (Z^[3*i] (27*k))%8=5) ∧ (Z^[3*r] (27*k))%2=0 := by
  let J := evens N
  have shape : N=3*J+1 := (first_exact h).symm
  have hf : First (3*J+1) := shape ▸ h
  have sc := hf.2 (3*J) (by omega)
  have fin := hf.1
  rw [count_step] at fin
  have contact : evens (3*J)=J := by omega
  have last : shifted (3*J)%2=0 := by omega
  have jp : 0<J := by
    by_contra! small
    have n1 : N=1 := by omega
    exact (by decide : ¬3*evens 1<1) (n1 ▸ h.1)
  obtain ⟨t,k,d,lt,run⟩ := entry hf J le_rfl jp contact
  let r := J-(t+1)
  have jr : t+1+r=J := by dsimp [r]; omega
  have transfer (j : ℕ) : shifted (3*(t+1+j))=Z^[3*j] (27*k) := by
    rw [Nat.mul_add,future,(descent_data d).2]
  refine ⟨t,k,r,d,by omega,fun i ir => ?_,?_⟩
  · rw [←transfer]
    exact run (t+1+i) (by omega) (by omega)
  · rw [←transfer,jr]
    exact last

/-- The stated descent and tail force failure even without assumptions
    on the earlier prefixes. -/
theorem descent_fails {t k r : ℕ} (d : Descent t k)
    (run : ∀ i<r, (Z^[3*i] (27*k))%8=5) (last : (Z^[3*r] (27*k))%2=0) :
    3*evens (3*(t+1+r)+1)<3*(t+1+r)+1 := by
  have transfer (j : ℕ) : shifted (3*(t+1+j))=Z^[3*j] (27*k) := by
    rw [Nat.mul_add,future,(descent_data d).2]
  have count (j : ℕ) (hj : j≤r) : evens (3*(t+1+j))=t+1+j := by
    induction j with
    | zero => simpa using (descent_data d).1
    | succ j ih =>
      rw [←Nat.add_assoc,block_count,ih (by omega)]
      have neutral := run j (by omega)
      rw [←transfer] at neutral
      rw [((neutral_iff _).mpr neutral).2]
  rw [count_step,count r le_rfl,transfer,last]
  omega

theorem failure_iff_descent :
    (∃ N, 3*evens N<N) ↔ ∃ t k, Descent t k ∧
      ∃ r, (∀ i<r, (Z^[3*i] (27*k))%8=5) ∧ (Z^[3*r] (27*k))%2=0 := by
  constructor
  · intro ex
    let N := Nat.find ex
    have h : First N := ⟨Nat.find_spec ex,fun m hm => by
      have smaller := Nat.find_min ex hm
      omega⟩
    obtain ⟨t,k,r,d,_,run,last⟩ := first_descent h
    exact ⟨t,k,d,r,run,last⟩
  · rintro ⟨t,k,d,r,run,last⟩
    exact ⟨_,descent_fails d run last⟩

#print axioms first_descent
#print axioms descent_fails
#print axioms failure_iff_descent

end Antihydra.AcceleratedTerminalContacts
