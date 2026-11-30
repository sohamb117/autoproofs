import proofs.LogRank.UniversalCompletion
import Mathlib.Tactic

/-! A protocol with L leaves admits an equivalent depth O(log L)
protocol. A subtree is reached on a rectangle. Testing membership in
that rectangle costs two bits, and its whole subtree can be replaced
by one leaf on the complement. -/

namespace LogRank.ProtocolBalance

open UniversalCompletion

variable {X Y : Type*}

/-- Each terminal node counts once, including repeated output labels. -/
def leaves : Protocol X Y → ℕ
  | .leaf _ => 1
  | .alice _ l r | .bob _ l r => leaves l+leaves r

private def nodes : Protocol X Y → ℕ
  | .leaf _ => 0
  | .alice _ l r | .bob _ l r => nodes l+nodes r+1

private theorem leaves_nodes (p : Protocol X Y) : leaves p=nodes p+1 := by
  induction p <;> simp_all only [leaves,nodes] <;> omega

private theorem cost_nodes (p : Protocol X Y) : p.cost≤nodes p := by
  induction p <;> simp_all only [Protocol.cost,nodes] <;> omega

private theorem pow_children (a b : ℕ) : 2^a+2^b≤(2:ℕ)^(max a b+1) := by
  have l : (2:ℕ)^a ≤ 2^(max a b) := Nat.pow_le_pow_right (by decide) (Nat.le_max_left a b)
  have r : (2:ℕ)^b ≤ 2^(max a b) := Nat.pow_le_pow_right (by decide) (Nat.le_max_right a b)
  rw [pow_succ]
  omega

theorem leaves_le_pow_cost (p : Protocol X Y) : leaves p≤2^p.cost := by
  induction p with
  | leaf z => simp [leaves,Protocol.cost]
  | alice t l r il ir | bob t l r il ir => exact (Nat.add_le_add il ir).trans (pow_children ..)

private inductive Test (X Y : Type*)
  | alice (q : X→Bool) | bob (q : Y→Bool)

private def node (t : Test X Y) (l r : Protocol X Y) : Protocol X Y :=
  match t with | .alice q => .alice q l r | .bob q => .bob q l r

private def graft (t : Test X Y) (b : Bool) (p s : Protocol X Y) : Protocol X Y :=
  if b then node t p s else node t s p

private def row (t : Test X Y) (b : Bool) (x : X) : Bool :=
  match t with | .alice q => q x==b | .bob _ => true

private def col (t : Test X Y) (b : Bool) (y : Y) : Bool :=
  match t with | .alice _ => true | .bob q => q y==b

private theorem eval_graft (t : Test X Y) (b : Bool) (p s : Protocol X Y) (x : X) (y : Y) :
    (graft t b p s).eval x y=if row t b x && col t b y then p.eval x y else s.eval x y := by
  cases t with
  | alice q => cases b <;> cases h:q x <;> simp [graft,node,row,col,Protocol.eval,h]
  | bob q => cases b <;> cases h:q y <;> simp [graft,node,row,col,Protocol.eval,h]

private theorem nodes_graft (t : Test X Y) (b : Bool) (p s : Protocol X Y) :
    nodes (graft t b p s)=nodes p+nodes s+1 := by
  cases t <;> cases b <;> simp [graft,node,nodes,Nat.add_comm]

private structure Cut (p : Protocol X Y) where
  inside : Protocol X Y
  outside : Protocol X Y
  rows : X→Bool
  cols : Y→Bool
  valid : ∀ x y,p.eval x y=if rows x && cols y then inside.eval x y else outside.eval x y
  count : nodes inside+nodes outside=nodes p

private def whole (p : Protocol X Y) : Cut p where
  inside := p
  outside := .leaf 0
  rows := fun _ ↦ true
  cols := fun _ ↦ true
  valid := by simp
  count := by simp [nodes]

private def extend {p : Protocol X Y} (c : Cut p) (t : Test X Y) (b : Bool) (s : Protocol X Y) :
    Cut (graft t b p s) where
  inside := c.inside
  outside := graft t b c.outside s
  rows := fun x ↦ row t b x && c.rows x
  cols := fun y ↦ col t b y && c.cols y
  valid := by
    intro x y
    rw [eval_graft,eval_graft,c.valid]
    cases row t b x <;> cases col t b y <;> cases c.rows x <;> cases c.cols y <;> rfl
  count := by rw [nodes_graft,nodes_graft]; have := c.count; omega

private theorem find_node (t : Test X Y) (l r : Protocol X Y) (k : ℕ)
    (enough : k≤nodes (node t l r))
    (left : k≤nodes l → ∃ c : Cut l,k≤nodes c.inside ∧ nodes c.inside<2*k)
    (right : k≤nodes r → ∃ c : Cut r,k≤nodes c.inside ∧ nodes c.inside<2*k) :
    ∃ c : Cut (node t l r),k≤nodes c.inside ∧ nodes c.inside<2*k := by
  by_cases a:k≤nodes l
  · obtain ⟨c,lo,hi⟩ := left a
    exact ⟨extend c t true r,lo,hi⟩
  by_cases b:k≤nodes r
  · obtain ⟨c,lo,hi⟩ := right b
    exact ⟨extend c t false l,lo,hi⟩
  refine ⟨whole _,enough,?_⟩
  change nodes (node t l r)<2*k
  cases t <;> simp only [node,nodes] <;> omega

private theorem find_cut (p : Protocol X Y) (k : ℕ) (hk : 0<k) (enough : k≤nodes p) :
    ∃ c : Cut p,k≤nodes c.inside ∧ nodes c.inside<2*k := by
  induction p with
  | leaf z => simp only [nodes] at enough; omega
  | alice q l r il ir => exact find_node (.alice q) l r k enough il ir
  | bob q l r il ir => exact find_node (.bob q) l r k enough il ir

private def Fits (p : Protocol X Y) (d : ℕ) : Prop :=
  ∃ q : Protocol X Y,q.cost≤d ∧ ∀ x y,q.eval x y=p.eval x y

private theorem bigger {p : Protocol X Y} {a b : ℕ} (done : Fits p a) (le : a≤b) : Fits p b := by
  obtain ⟨q,hq,eqn⟩ := done
  exact ⟨q,hq.trans le,eqn⟩

private theorem combine {p : Protocol X Y} (c : Cut p) (d : ℕ)
    (inner : Fits c.inside d) (outer : Fits c.outside d) : Fits p (d+2) := by
  obtain ⟨u,hu,eu⟩ := inner
  obtain ⟨v,hv,ev⟩ := outer
  refine ⟨.alice c.rows (.bob c.cols u v) v,?_,?_⟩
  · simp only [Protocol.cost]; omega
  · intro x y
    rw [c.valid]
    cases h:c.rows x <;> cases j:c.cols y <;> simp [Protocol.eval,h,j,eu,ev]

/-- Two cuts suffice to halve the number of internal nodes. Each cut
checks the row and column predicates of a single path rectangle. -/
private theorem balance_nodes (d : ℕ) : ∀ p : Protocol X Y,nodes p≤2^d → Fits p (4*d+1) := by
  induction d with
  | zero =>
    intro p hp
    exact ⟨p,(cost_nodes p).trans hp,fun _ _ ↦ rfl⟩
  | succ d ih =>
    let K := 2^d
    let k := (K+1)/2
    have pos : 0<K := Nat.two_pow_pos d
    have hk : 0<k := by dsimp [k]; omega
    have bounds : 2*k≤K+1 ∧ K≤2*k := by dsimp [k]; omega
    have one (p : Protocol X Y) (hp : nodes p≤K+k) : Fits p ((4*d+1)+2) := by
      by_cases small:nodes p≤K
      · exact bigger (ih p small) (by omega)
      obtain ⟨c,lo,hi⟩ := find_cut p k hk (by omega)
      have count := c.count
      exact combine c _ (ih _ (by change nodes c.inside≤K; omega)) (ih _ (by change nodes c.outside≤K; omega))
    intro p hp
    change nodes p≤2^(d+1) at hp
    rw [pow_succ] at hp
    change nodes p≤K*2 at hp
    by_cases small:nodes p≤K
    · exact bigger (ih p small) (by omega)
    obtain ⟨c,lo,hi⟩ := find_cut p k hk (by omega)
    have count := c.count
    have yes := bigger (ih c.inside (by change nodes c.inside≤K; omega)) (b:=(4*d+1)+2) (by omega)
    have no := one c.outside (by omega)
    apply bigger (combine c _ yes no)
    omega

/-- A protocol with at most 2^d leaves can be rebalanced, with no
restriction on its two input types or its integer output labels. -/
theorem balance (p : Protocol X Y) (d : ℕ) (h : leaves p≤2^d) :
    ∃ q : Protocol X Y,q.cost≤4*d+1 ∧ ∀ x y,q.eval x y=p.eval x y :=
  balance_nodes d p (by have := leaves_nodes p; omega)

end LogRank.ProtocolBalance
