import proofs.MatrixMultiplicationRank.ThreePoleRectangles

/-! Compact projection of Tomar's verified table `RT.K3eD_Cls.CL` at
`tejasvi/rank333-f2`, commit `ecc17abf9983c6b3f94d538a0374131e548f548a`.
Source path `lean/RT/K3eD_Cls.lean`, Git blob
`141aec302ff076c6aafc06e7dde4bd4ab0122aae`, file SHA-256
`eab402225030504c2224a4aaa1972e02df880bc83af4723fbf21724809e7224e`.

With `C` the hexadecimal integer in the source's definition of `CL`,
the exact extraction is `sum(((C >> (96*i)) & 511) << (9*i) for i in range(496))`.
Slots 0 through 495 are the class representatives. The nine low bits
consist of four bits of quotient-axis dimension and five of rank lower
bound. The omitted entries are closure slots. `row410` and `row478`
retain all 96 bits of their original records, allowing their defining
equations to be checked. The upstream classification and rank certificates
are external. -/

namespace BinaryCrossingTable

private def packed : Nat :=
  0xa4d62b158a3d5e8f47abd1eaf479bcde6f37a3c9e6d46a34da8d46a351a8d369b49a8d46a349a6d469351a6d46a351a6d26a351a4d369b4da6d369b49a6d269b4da4d369b49a4d169349a4d168b4da6d269b4da6d46934da4d169345a2d268b3da2b359acd62b358acd66b258ac964b259acd64b3592cd64b259acd64b3592cd64b259acd64b258ac964b2592c964b2592c964b258ac964b1592c964b2592c964b258ac55eb158ac55eb1592c562b1592c562b1592c962b157ac562b157abd5eb157ac966b258ac962b258ac964b2592c964b1592c964b259ac964b258ac564b1592c562b1592c964b1592c564b358ac562b1592c562b158ac562b157abd62ae58abd62b058ac562b1582bd5eaf58ac562af58abd5cae59249249249249229149245249248a451e9147a45228f47a3d228f47a3d208f46249229147a45249248a45209149245249249249209047a3d1e91482451e8f4723d1e9047a3d229147a41229047a451e8f48a3d229047a3d1e8f47a451e9147a4522914923d1e9047a3d1e9047a451e8f48a45208f4723d1e8e47a311e8f4623d1e914723d1e8f48a3d228f48a451c8f4723d1e8f4623d1e8f47a3d1e8f47a3d1e8c47a311e8f47a3d229147a311e8e47231188e45a31246f379bcde6f379b8de6f381b8d86f371b8de6f379b0de70379b8d86c361b0de6e371b0d86c371b8d86c379b0de6c361a4d86c361b0d86e379b8de6c379b0de6d361a4d86c361a4d26c349a4dc4c2493098492613092492491892462489846200

def fields (i : Fin 496) : Nat := (packed >>> (9 * i.val)) % 512
def quotientDim (i : Fin 496) : Nat := fields i % 16
def lowerBound (i : Fin 496) : Nat := fields i / 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Killing three dimensions has lower bound 15, and class 410 is the
only three-space whose lower bound is at most 16. Killing four dimensions
has lower bound 14. Killing two has lower bound 18. -/
theorem all_classes : ∀ i : Fin 496,
    (quotientDim i = 6 → 15 ≤ lowerBound i ∧ (lowerBound i ≤ 16 ↔ i.val = 410)) ∧
    (quotientDim i = 5 → 14 ≤ lowerBound i) ∧
    (quotientDim i = 7 → 18 ≤ lowerBound i) := by decide +kernel

private def row410 : Nat := 0x2020202020200f6
private def row478 : Nat := 0x20202020202020127

set_option maxHeartbeats 0 in
/-- The class 410 kernel consists of the physical first row. Its
two-dimensional first-row subspace is class 478 with lower bound 18. -/
theorem row_kernels :
    quotientDim 410 = 6 ∧ lowerBound 410 = 15 ∧
    quotientDim 478 = 7 ∧ lowerBound 478 = 18 ∧
    row410 % 512 = fields 410 ∧ row478 % 512 = fields 478 ∧
    ∀ m : Fin 512,
      (ThreePoleRectangles.inRow row410 m = true ↔ m.val < 8) ∧
      (ThreePoleRectangles.inRow row478 m = true ↔ m.val < 4) := by decide +kernel

#print axioms all_classes
#print axioms row_kernels

end BinaryCrossingTable
