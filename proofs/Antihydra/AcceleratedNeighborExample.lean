import proofs.Antihydra.AcceleratedNeighborOrbit

namespace Antihydra.AcceleratedNeighborExample

open AcceleratedNeighbor AcceleratedNeighborOrbit AcceleratedDouble

open private advance from proofs.Antihydra.AcceleratedDouble

def pair10 (z : ℕ) := (16*(4*z/9-7)%65,32*(z-7)%211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem check_digits : ∀ a b c d e f g h i : Fin 2,
    let v : Word 10 := ![1,a,b,c,d,e,f,g,h,i]
    weight v≤3 → ∀ j : Fin 38, code (d:=4) v≠pair10 (423+j) := by decide

private theorem check_all (w : Word 10) (zero : (w 0).val=1) (wt : weight w≤3) (j : Fin 38) :
    code (d:=4) w≠pair10 (423+j) := by
  let v : Word 10 := ![1,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9]
  have eq : w=v := by
    funext i
    fin_cases i
    · exact Fin.ext zero
    all_goals rfl
  rw [eq]
  exact (check_digits (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (eq ▸ wt) j)
  
/-- Using only the first parity bit and the height after one ordinary
    round, the two checksums exclude every trace of weight at most three. -/
theorem seed10 : 4≤evens 10 := by
  have known : shifted 1=11 := by decide
  have band := AcceleratedEnvelope.local_band (shifted 1) 9
  rw [advance,known] at band
  change 3^9*11≤2^9*shifted 10 ∧ 2^9*shifted 10+2^9≤3^9*(11+1) at band
  norm_num at band
  have prev := midpoint 6 2
  change 4*shifted 10/9=shifted 8 at prev
  have pair : orbitPair 0 4=pair10 (shifted 10) := by
    change (16*(shifted 8-7)%65,32*(shifted 10-7)%211)=_
    rw [←prev]; rfl
  by_contra! low
  let w := actual 0 4
  have wt : weight w≤3 := by have h := actual_weight 0 4; change evens 10=0+weight w at h; omega
  let j : Fin 38 := ⟨shifted 10-423,by omega⟩
  have e : 423+j.val=shifted 10 := by dsimp [j]; omega
  have bad := check_all w (by decide) wt j
  rw [e,code_actual,pair] at bad
  exact bad rfl

#print axioms seed10

end Antihydra.AcceleratedNeighborExample
