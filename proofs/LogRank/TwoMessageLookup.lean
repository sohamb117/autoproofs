import proofs.LogRank.SymmetricLookup
import proofs.LogRank.TwoStepLookup

/-! A two-message restriction leaves few row profiles in symmetric lookup. -/

namespace LogRank.TwoMessageLookup

open Matrix LogRank.XorCoverProtocol LogRank.TwoStepLookup LogRank.SymmetricLookup

variable {I J Q R V : Type*}

abbrev Tag (R J : Type*) := Option (R ⊕ J)
abbrev Reply (Q : Type*) := Option (Bit ⊕ Q)

def tag : Option (Bob R J V) → Tag R J
  | none => none
  | some (.inl r) => some (.inl r)
  | some (.inr (j,_)) => some (.inr j)

def reply (a : I → Row R) : Tag R J → Option (Alice I J Q) → Reply Q
  | some (.inl r), some x => some (.inl (a x.1 r))
  | some (.inr j), some x => some (.inr (x.2 j))
  | _, _ => none

def read (b : V → Row Q) : Reply Q → Option (Bob R J V) → Bit
  | some (.inl z), some (.inl _) => z
  | some (.inr q), some (.inr (_,v)) => b v q
  | _, _ => 0

private theorem cast_readBit (z : Bit) : ((CodedLookup.readBit ℤ z : ℤ) : Bit) = z := by
  fin_cases z <;> decide

theorem decode_pad (a : I → Row R) (b : V → Row Q)
    (x : Option (Alice I J Q)) (y : Option (Bob R J V)) :
    rowBits (pad (table ℤ a b)) x y = read b (reply a (tag y) x) y := by
  rcases x with _|x <;> rcases y with _|(_|⟨_,_⟩) <;>
    simp [rowBits,pad,table,tag,reply,read,cast_readBit]

abbrev Input (I J Q R V : Type*) := Vertex (Alice I J Q) (Bob R J V)

/-- Bob's reply includes his own tag for the reverse lookup. -/
def bobMessage (a : I → Row R) (t : Tag R J) (w : Input I J Q R V) :
    Tag R J × Reply Q := (tag w.2, reply a t w.1)

/-- On a rectangle fixing Alice's tag and Bob's tag and reply, a row profile
is determined by its reply to Bob's tag plus one bit. -/
theorem cell_rows_le {X Y : Type*} [Fintype X] [Fintype Q] (a : I → Row R) (b : V → Row Q)
    (xs : X → Input I J Q R V) (ys : Y → Input I J Q R V)
    (t u : Tag R J) (v : Reply Q)
    (ht : ∀ x, tag (xs x).2 = t) (hu : ∀ y, tag (ys y).2 = u)
    (hv : ∀ y, reply a t (ys y).1 = v) :
    (rows ((pair (table ℤ a b)).submatrix xs ys)).card ≤ 2 * Fintype.card (Reply Q) := by
  classical
  let M := (pair (table ℤ a b)).submatrix xs ys
  let profile (s : Reply Q × Bit) (y : Y) := read b s.1 (ys y).2 + s.2
  let message (x : X) : Reply Q × Bit := (reply a u (xs x).1, read b v (xs x).2)
  have decode (x : X) : rowBits M x = profile (message x) := by
    funext y
    change rowBits (pair (table ℤ a b)) (xs x) (ys y) = _
    rw [pair_bits,decode_pad,decode_pad,ht,hu,hv]
  have inc : rows M ⊆ Finset.univ.image profile := by
    intro row hr
    obtain ⟨x,rfl⟩ := (mem_rows M row).mp hr
    rw [decode]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have bound := (Finset.card_le_card inc).trans Finset.card_image_le
  simpa [Fintype.card_prod,Bit,ZMod.card,Nat.mul_comm] using bound

/-- The same bound for any two local input maps on which the two messages
actually sent by the players are constant. -/
theorem transcript_rows_le {X Y : Type*} [Fintype X] [Fintype Q] (a : I → Row R) (b : V → Row Q)
    (xs : X → Input I J Q R V) (ys : Y → Input I J Q R V) (t : Tag R J)
    (m : Tag R J × Reply Q) (hx : ∀ x, tag (xs x).2 = t)
    (hy : ∀ y, bobMessage a t (ys y) = m) :
    (rows ((pair (table ℤ a b)).submatrix xs ys)).card ≤ 2 * Fintype.card (Reply Q) :=
  cell_rows_le a b xs ys t m.1 m.2 hx (fun y ↦ congrArg Prod.fst (hy y))
    (fun y ↦ congrArg Prod.snd (hy y))

end LogRank.TwoMessageLookup
