import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
namespace NineTermObstructions

variable {F : Type*} [Field F] [CharZero F]
abbrev V (F : Type*) := Fin 8 → F
abbrev W (F : Type*) := Fin 5 → Fin 5 → F
abbrev Form (F : Type*) [Field F] := V F →ₗ[F] F
def e (i : Fin 8) : Form F := LinearMap.proj i
def assemble (a : Fin 5 → Fin 5 → Form F) : V F →ₗ[F] W F :=
  LinearMap.pi fun i => LinearMap.pi (a i)
def minor (M : W F) (i j k l : Fin 5) := M i k * M j l - M i l * M j k
def simple (M : W F) := ∃ a b : Fin 5 → F, ∀ i j, M i j = a i * b j

theorem simple_minor {M : W F} (h : simple M) (i j k l : Fin 5) : minor M i j k l=0 := by
  obtain ⟨a,b,eq⟩ := h
  simp only [minor,eq]
  ring

theorem no_factorization (M : V F →ₗ[F] W F) (inj : Function.Injective M)
    (L : Form F) (hne : L ≠ 0) (vanish : ∀ x, simple (M x) → L x = 0) :
    ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
      M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  rintro ⟨A,B,factor,hB⟩
  have hi : Function.Injective A := by
    intro x y eq
    apply inj
    simp only [factor,LinearMap.comp_apply,eq]
  let U := LinearEquiv.ofBijective A ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hz : L.comp U.symm.toLinearMap = 0 := by
    apply (Pi.basisFun F (Fin 8)).ext
    intro i
    change L (U.symm ((Pi.basisFun F (Fin 8)) i))=0
    apply vanish
    rw [factor,LinearMap.comp_apply]
    change simple (B (U (U.symm ((Pi.basisFun F (Fin 8)) i))))
    rw [U.apply_symm_apply]
    exact hB i
  apply hne
  apply LinearMap.ext
  intro x
  have z := LinearMap.congr_fun hz (U x)
  simpa using z
def UsesEight (M : V F →ₗ[F] W F) : Prop :=
  ∃ (a : Fin 8 → Form F) (u v : Fin 8 → Fin 5 → F),
    ∀ x i j, M x i j = ∑ k, a k x * (u k i * v k j)

theorem factor_of_eight {M : V F →ₗ[F] W F} (h : UsesEight M) :
    ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
      M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  classical
  obtain ⟨a,u,v,h⟩ := h
  let A : V F →ₗ[F] V F := LinearMap.pi a
  let B : V F →ₗ[F] W F := ∑ k : Fin 8, (e k).smulRight (fun i j => u k i * v k j : W F)
  have hb (x : V F) (i j : Fin 5) : B x i j = ∑ k, x k * (u k i * v k j) := by
    simp [B,e,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply]
  refine ⟨A,B,?_,?_⟩
  · apply LinearMap.ext
    intro x
    funext i j
    change M x i j = B (A x) i j
    rw [hb]
    exact h x i j
  · intro i
    refine ⟨u i,v i,?_⟩
    intro a b
    rw [hb]
    simp [Pi.basisFun_apply,Pi.single_apply,ite_mul,Finset.sum_ite_eq']


namespace C7857_0
-- Scheme 7857, output axis 0, zero-based terms 4, 9, 10, 13, 14, 16, 17, 18, 19.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (e 4), (-(e 4)), (0 : Form F)], ![(0 : Form F), (e 1) + (-(e 7)), (e 4) + (e 7), (-(e 4)) + (-(e 7)), (0 : Form F)], ![(0 : Form F), (0 : Form F), (e 2) + (-(e 4)), (e 1) + (e 4) + (-(e 5)), (-(e 1))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 1) + (e 3) + (-(e 5)), (-(e 1))], ![(0 : Form F), (e 6) + (-(e 7)), (-(e 6)) + (e 7), (e 1) + (-(e 5)) + (-(e 7)), (-(e 1)) + (e 5) + (e 6)]]
def L : Form F := (e 5)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 2 4)) := by
  change (1 : F) * x 1 = (-((-(x 1))))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 2) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 4)) + ((x 2) + (-(x 4)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 0 2) + (-(M x 2 3)) + (M x 3 3) := by
  change (1 : F) * x 3 = ((x 4)) + (-((x 1) + (x 4) + (-(x 5)))) + ((x 1) + (x 3) + (-(x 5)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 2) := by
  change (1 : F) * x 4 = ((x 4))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 2) + (-(M x 2 3)) + (-(M x 2 4)) := by
  change (1 : F) * x 5 = ((x 4)) + (-((x 1) + (x 4) + (-(x 5)))) + (-((-(x 1))))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 1 1)) + (-(M x 2 4)) + (M x 4 1) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 7)))) + (-((-(x 1)))) + ((x 6) + (-(x 7)))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 1 1)) + (-(M x 2 4)) := by
  change (1 : F) * x 7 = (-((x 1) + (-(x 7)))) + (-((-(x 1))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 1 2)) + (minor (M x) 0 4 1 2) + (-(minor (M x) 0 4 2 3)) + (-(minor (M x) 1 2 1 3)) + (-(minor (M x) 1 2 1 4)) + (-(minor (M x) 2 4 1 3)) + (-(minor (M x) 2 4 3 4)) := by
  change (1:F) * ((x 5))^2 = (-(((0 : F)) * ((x 4) + (x 7)) - ((x 4)) * ((x 1) + (-(x 7))))) + (((0 : F)) * ((-(x 6)) + (x 7)) - ((x 4)) * ((x 6) + (-(x 7)))) + (-(((x 4)) * ((x 1) + (-(x 5)) + (-(x 7))) - ((-(x 4))) * ((-(x 6)) + (x 7)))) + (-(((x 1) + (-(x 7))) * ((x 1) + (x 4) + (-(x 5))) - ((-(x 4)) + (-(x 7))) * ((0 : F)))) + (-(((x 1) + (-(x 7))) * ((-(x 1))) - ((0 : F)) * ((0 : F)))) + (-(((0 : F)) * ((x 1) + (-(x 5)) + (-(x 7))) - ((x 1) + (x 4) + (-(x 5))) * ((x 6) + (-(x 7))))) + (-(((x 1) + (x 4) + (-(x 5))) * ((-(x 1)) + (x 5) + (x 6)) - ((-(x 1))) * ((x 1) + (-(x 5)) + (-(x 7)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 0, 1, 0, 0] : V F)
    change (((1 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C7857_0

namespace C13811_2
-- Scheme 13811, output axis 2, zero-based terms 3, 11, 12, 13, 14, 15, 16, 17, 18.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (0 : Form F), (0 : Form F)], ![(0 : Form F), (e 1) + (-(e 6)), (0 : Form F), (0 : Form F), (-(e 5)) + (e 6)], ![(e 2) + (-(e 4)) + (-(e 5)), (-(e 2)) + (e 4) + (e 5) + (e 6), (e 4) + (e 5), (0 : Form F), (e 2) + (-(e 4)) + (-(e 5)) + (-(e 6))], ![(-(e 2)) + (e 4) + (e 5) + (e 7), (e 2) + (-(e 4)) + (-(e 5)) + (-(e 7)), (e 2) + (-(e 4)) + (-(e 5)) + (-(e 7)), (e 3) + (e 7), (-(e 2)) + (e 4) + (e 5) + (e 7)], ![(-(e 4)) + (-(e 7)), (e 4) + (e 7), (e 4) + (e 7), (-(e 4)) + (-(e 7)), (e 5) + (-(e 7))]]
def L : Form F := (e 4) + (e 5)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 1 1) + (M x 2 0) + (M x 2 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 6))) + ((x 2) + (-(x 4)) + (-(x 5))) + ((-(x 2)) + (x 4) + (x 5) + (x 6))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 2 0) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 2) + (-(x 4)) + (-(x 5))) + ((x 4) + (x 5))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 1 4) + (-(M x 2 0)) + (-(M x 2 1)) + (M x 2 2) + (M x 3 3) + (M x 4 0) := by
  change (1 : F) * x 3 = ((-(x 5)) + (x 6)) + (-((x 2) + (-(x 4)) + (-(x 5)))) + (-((-(x 2)) + (x 4) + (x 5) + (x 6))) + ((x 4) + (x 5)) + ((x 3) + (x 7)) + ((-(x 4)) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 1 4) + (-(M x 2 0)) + (-(M x 2 1)) + (M x 2 2) := by
  change (1 : F) * x 4 = ((-(x 5)) + (x 6)) + (-((x 2) + (-(x 4)) + (-(x 5)))) + (-((-(x 2)) + (x 4) + (x 5) + (x 6))) + ((x 4) + (x 5))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 1 4)) + (M x 2 0) + (M x 2 1) := by
  change (1 : F) * x 5 = (-((-(x 5)) + (x 6))) + ((x 2) + (-(x 4)) + (-(x 5))) + ((-(x 2)) + (x 4) + (x 5) + (x 6))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 2 0) + (M x 2 1) := by
  change (1 : F) * x 6 = ((x 2) + (-(x 4)) + (-(x 5))) + ((-(x 2)) + (x 4) + (x 5) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 1 4)) + (M x 2 0) + (M x 2 1) + (-(M x 2 2)) + (-(M x 4 0)) := by
  change (1 : F) * x 7 = (-((-(x 5)) + (x 6))) + ((x 2) + (-(x 4)) + (-(x 5))) + ((-(x 2)) + (x 4) + (x 5) + (x 6)) + (-((x 4) + (x 5))) + (-((-(x 4)) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 2 4 0 1)) + (minor (M x) 2 4 0 2) + (minor (M x) 2 4 2 4) := by
  change (1:F) * ((x 4) + (x 5))^2 = (-(((x 2) + (-(x 4)) + (-(x 5))) * ((x 4) + (x 7)) - ((-(x 2)) + (x 4) + (x 5) + (x 6)) * ((-(x 4)) + (-(x 7))))) + (((x 2) + (-(x 4)) + (-(x 5))) * ((x 4) + (x 7)) - ((x 4) + (x 5)) * ((-(x 4)) + (-(x 7)))) + (((x 4) + (x 5)) * ((x 5) + (-(x 7))) - ((x 2) + (-(x 4)) + (-(x 5)) + (-(x 6))) * ((x 4) + (x 7)))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + ((0 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C13811_2

namespace C13812_2
-- Scheme 13812, output axis 2, zero-based terms 5, 11, 12, 13, 14, 15, 16, 17, 18.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (0 : Form F), (0 : Form F)], ![(e 6), (e 1) + (e 6), (0 : Form F), (0 : Form F), (e 5) + (e 6)], ![(0 : Form F), (0 : Form F), (e 2) + (e 7), (0 : Form F), (e 5) + (e 7)], ![(0 : Form F), (0 : Form F), (-(e 1)) + (e 3) + (e 5) + (-(e 7)), (e 1) + (-(e 5)), (-(e 1)) + (e 3) + (e 5) + (-(e 7))], ![(e 4) + (-(e 6)), (e 4) + (-(e 6)), (-(e 1)) + (e 3) + (-(e 4)) + (e 5), (e 1) + (-(e 3)) + (e 4) + (-(e 5)), (-(e 1)) + (e 3) + (e 5) + (-(e 6))]]
def L : Form F := (e 3) + (e 5)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 1 0)) + (M x 1 1) := by
  change (1 : F) * x 1 = (-((x 6))) + ((x 1) + (x 6))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 1 0)) + (M x 1 4) + (M x 2 2) + (-(M x 2 4)) := by
  change (1 : F) * x 2 = (-((x 6))) + ((x 5) + (x 6)) + ((x 2) + (x 7)) + (-((x 5) + (x 7)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 1 0) + (M x 1 1) + ((-2 : F) * (M x 1 4)) + (M x 2 4) + (M x 3 2) := by
  change (1 : F) * x 3 = ((x 6)) + ((x 1) + (x 6)) + ((-2 : F) * ((x 5) + (x 6))) + ((x 5) + (x 7)) + ((-(x 1)) + (x 3) + (x 5) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 1 0) + (M x 4 0) := by
  change (1 : F) * x 4 = ((x 6)) + ((x 4) + (-(x 6)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 1 0)) + (M x 1 4) := by
  change (1 : F) * x 5 = (-((x 6))) + ((x 5) + (x 6))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 1 0) := by
  change (1 : F) * x 6 = ((x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 1 0) + (-(M x 1 4)) + (M x 2 4) := by
  change (1 : F) * x 7 = ((x 6)) + (-((x 5) + (x 6))) + ((x 5) + (x 7))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 2 1 4) + (minor (M x) 1 3 1 2) + (minor (M x) 1 3 1 3) + (-(minor (M x) 2 4 0 4)) + (minor (M x) 2 4 3 4) + (-(minor (M x) 3 4 0 2)) + (-(minor (M x) 3 4 0 3)) + (-(minor (M x) 3 4 2 3)) := by
  change (1:F) * ((x 3) + (x 5))^2 = (((x 1) + (x 6)) * ((x 5) + (x 7)) - ((x 5) + (x 6)) * ((0 : F))) + (((x 1) + (x 6)) * ((-(x 1)) + (x 3) + (x 5) + (-(x 7))) - ((0 : F)) * ((0 : F))) + (((x 1) + (x 6)) * ((x 1) + (-(x 5))) - ((0 : F)) * ((0 : F))) + (-(((0 : F)) * ((-(x 1)) + (x 3) + (x 5) + (-(x 6))) - ((x 5) + (x 7)) * ((x 4) + (-(x 6))))) + (((0 : F)) * ((-(x 1)) + (x 3) + (x 5) + (-(x 6))) - ((x 5) + (x 7)) * ((x 1) + (-(x 3)) + (x 4) + (-(x 5)))) + (-(((0 : F)) * ((-(x 1)) + (x 3) + (-(x 4)) + (x 5)) - ((-(x 1)) + (x 3) + (x 5) + (-(x 7))) * ((x 4) + (-(x 6))))) + (-(((0 : F)) * ((x 1) + (-(x 3)) + (x 4) + (-(x 5))) - ((x 1) + (-(x 5))) * ((x 4) + (-(x 6))))) + (-(((-(x 1)) + (x 3) + (x 5) + (-(x 7))) * ((x 1) + (-(x 3)) + (x 4) + (-(x 5))) - ((x 1) + (-(x 5))) * ((-(x 1)) + (x 3) + (-(x 4)) + (x 5))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + ((0 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C13812_2

namespace C13813_2
-- Scheme 13813, output axis 2, zero-based terms 4, 11, 12, 13, 14, 15, 16, 17, 18.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (0 : Form F), (0 : Form F)], ![(e 1) + (-(e 4)) + (-(e 5)), (e 4) + (e 5), (e 1) + (-(e 4)) + (-(e 5)) + (-(e 6)), (0 : Form F), (-(e 1)) + (e 4) + (e 5) + (e 6)], ![(0 : Form F), (0 : Form F), (e 2) + (-(e 6)), (0 : Form F), (-(e 5)) + (e 6)], ![(-(e 1)) + (e 4) + (e 5) + (-(e 7)), (e 1) + (-(e 4)) + (-(e 5)) + (e 7), (-(e 1)) + (e 4) + (e 5) + (-(e 7)), (e 3) + (-(e 7)), (e 1) + (-(e 4)) + (-(e 5)) + (e 7)], ![(e 4) + (-(e 7)), (-(e 4)) + (e 7), (e 4) + (-(e 7)), (e 4) + (-(e 7)), (e 5) + (e 7)]]
def L : Form F := (e 4) + (e 5)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 1 0) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 4)) + (-(x 5))) + ((x 4) + (x 5))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 1 0) + (-(M x 1 2)) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 1) + (-(x 4)) + (-(x 5))) + (-((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6)))) + ((x 2) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 1 0)) + (M x 1 1) + (M x 1 2) + (M x 2 4) + (M x 3 3) + (-(M x 4 0)) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 4)) + (-(x 5)))) + ((x 4) + (x 5)) + ((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6))) + ((-(x 5)) + (x 6)) + ((x 3) + (-(x 7))) + (-((x 4) + (-(x 7))))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 1 0)) + (M x 1 1) + (M x 1 2) + (M x 2 4) := by
  change (1 : F) * x 4 = (-((x 1) + (-(x 4)) + (-(x 5)))) + ((x 4) + (x 5)) + ((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6))) + ((-(x 5)) + (x 6))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 1 0) + (-(M x 1 2)) + (-(M x 2 4)) := by
  change (1 : F) * x 5 = ((x 1) + (-(x 4)) + (-(x 5))) + (-((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6)))) + (-((-(x 5)) + (x 6)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 1 0) + (-(M x 1 2)) := by
  change (1 : F) * x 6 = ((x 1) + (-(x 4)) + (-(x 5))) + (-((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 1 0)) + (M x 1 1) + (M x 1 2) + (M x 2 4) + (-(M x 4 0)) := by
  change (1 : F) * x 7 = (-((x 1) + (-(x 4)) + (-(x 5)))) + ((x 4) + (x 5)) + ((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6))) + ((-(x 5)) + (x 6)) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 1 4 0 1)) + (-(minor (M x) 1 4 0 2)) + (minor (M x) 1 4 1 4) := by
  change (1:F) * ((x 4) + (x 5))^2 = (-(((x 1) + (-(x 4)) + (-(x 5))) * ((-(x 4)) + (x 7)) - ((x 4) + (x 5)) * ((x 4) + (-(x 7))))) + (-(((x 1) + (-(x 4)) + (-(x 5))) * ((x 4) + (-(x 7))) - ((x 1) + (-(x 4)) + (-(x 5)) + (-(x 6))) * ((x 4) + (-(x 7))))) + (((x 4) + (x 5)) * ((x 5) + (x 7)) - ((-(x 1)) + (x 4) + (x 5) + (x 6)) * ((-(x 4)) + (x 7)))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + ((0 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C13813_2

namespace C13820_2
-- Scheme 13820, output axis 2, zero-based terms 7, 10, 11, 12, 13, 15, 16, 17, 18.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (0 : Form F), (0 : Form F)], ![(-(e 6)), (e 1) + (e 6), (0 : Form F), (e 6) + (e 7), (e 6) + (e 7)], ![(0 : Form F), (0 : Form F), ((3 : F) • (e 0)) + ((2 : F) • (e 2)) + ((2 : F) • (e 3)) + ((-2 : F) • (e 4)) + (-(e 7)), (0 : Form F), ((-3 : F) • (e 0)) + (-(e 2)) + ((-2 : F) • (e 3)) + ((2 : F) • (e 4)) + (e 5) + (e 7)], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (-(e 7)), (e 5) + (-(e 7))], ![(-(e 4)) + (e 6), (e 4) + (-(e 6)), ((3 : F) • (e 0)) + (e 2) + ((2 : F) • (e 3)) + (-(e 4)) + (-(e 7)), (e 4) + (-(e 6)), ((-3 : F) • (e 0)) + (-(e 2)) + ((-2 : F) • (e 3)) + ((2 : F) • (e 4)) + (-(e 6)) + (e 7)]]
def L : Form F := (e 4) + (e 7)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 1 0) + (M x 1 1) := by
  change (1 : F) * x 1 = ((-(x 6))) + ((x 1) + (x 6))
  ring
theorem coord2 (x : V F) : (2 : F) * x 2 = ((-3 : F) * (M x 0 0)) + ((-3 : F) * (M x 1 0)) + (-(M x 1 3)) + (M x 2 2) + ((-2 : F) * (M x 3 3)) + ((-2 : F) * (M x 4 0)) := by
  change (2 : F) * x 2 = ((-3 : F) * ((x 0))) + ((-3 : F) * ((-(x 6)))) + (-((x 6) + (x 7))) + (((3 : F) * (x 0)) + ((2 : F) * (x 2)) + ((2 : F) * (x 3)) + ((-2 : F) * (x 4)) + (-(x 7))) + ((-2 : F) * ((x 3) + (-(x 7)))) + ((-2 : F) * ((-(x 4)) + (x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 1 0) + (M x 1 3) + (M x 3 3) := by
  change (1 : F) * x 3 = ((-(x 6))) + ((x 6) + (x 7)) + ((x 3) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 1 0)) + (-(M x 4 0)) := by
  change (1 : F) * x 4 = (-((-(x 6)))) + (-((-(x 4)) + (x 6)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 1 0) + (M x 1 3) + (M x 3 4) := by
  change (1 : F) * x 5 = ((-(x 6))) + ((x 6) + (x 7)) + ((x 5) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 1 0)) := by
  change (1 : F) * x 6 = (-((-(x 6))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 1 0) + (M x 1 3) := by
  change (1 : F) * x 7 = ((-(x 6))) + ((x 6) + (x 7))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (2:F) * (L x)^2 = ((-6 : F) * (minor (M x) 0 1 0 3)) + ((-12 : F) * (minor (M x) 0 3 0 4)) + ((3 : F) * (minor (M x) 0 4 0 1)) + ((-2 : F) * (minor (M x) 1 2 0 4)) + ((2 : F) * (minor (M x) 1 2 2 3)) + ((-2 : F) * (minor (M x) 1 3 0 4)) + ((-4 : F) * (minor (M x) 1 3 3 4)) + ((-2 : F) * (minor (M x) 1 4 0 2)) + ((3 : F) * (minor (M x) 1 4 0 3)) + ((-4 : F) * (minor (M x) 1 4 2 3)) + ((-4 : F) * (minor (M x) 2 3 2 4)) + ((8 : F) * (minor (M x) 2 3 3 4)) + (minor (M x) 2 4 0 2) + ((2 : F) * (minor (M x) 2 4 0 4)) + ((10 : F) * (minor (M x) 3 4 0 3)) + ((-2 : F) * (minor (M x) 3 4 0 4)) + ((8 : F) * (minor (M x) 3 4 2 3)) + ((-8 : F) * (minor (M x) 3 4 2 4)) := by
  change (2:F) * ((x 4) + (x 7))^2 = ((-6 : F) * (((x 0)) * ((x 6) + (x 7)) - ((0 : F)) * ((-(x 6))))) + ((-12 : F) * (((x 0)) * ((x 5) + (-(x 7))) - ((0 : F)) * ((0 : F)))) + ((3 : F) * (((x 0)) * ((x 4) + (-(x 6))) - ((0 : F)) * ((-(x 4)) + (x 6)))) + ((-2 : F) * (((-(x 6))) * (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 5) + (x 7)) - ((x 6) + (x 7)) * ((0 : F)))) + ((2 : F) * (((0 : F)) * ((0 : F)) - ((x 6) + (x 7)) * (((3 : F) * (x 0)) + ((2 : F) * (x 2)) + ((2 : F) * (x 3)) + ((-2 : F) * (x 4)) + (-(x 7))))) + ((-2 : F) * (((-(x 6))) * ((x 5) + (-(x 7))) - ((x 6) + (x 7)) * ((0 : F)))) + ((-4 : F) * (((x 6) + (x 7)) * ((x 5) + (-(x 7))) - ((x 6) + (x 7)) * ((x 3) + (-(x 7))))) + ((-2 : F) * (((-(x 6))) * (((3 : F) * (x 0)) + (x 2) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 7))) - ((0 : F)) * ((-(x 4)) + (x 6)))) + ((3 : F) * (((-(x 6))) * ((x 4) + (-(x 6))) - ((x 6) + (x 7)) * ((-(x 4)) + (x 6)))) + ((-4 : F) * (((0 : F)) * ((x 4) + (-(x 6))) - ((x 6) + (x 7)) * (((3 : F) * (x 0)) + (x 2) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 7))))) + ((-4 : F) * ((((3 : F) * (x 0)) + ((2 : F) * (x 2)) + ((2 : F) * (x 3)) + ((-2 : F) * (x 4)) + (-(x 7))) * ((x 5) + (-(x 7))) - (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 5) + (x 7)) * ((0 : F)))) + ((8 : F) * (((0 : F)) * ((x 5) + (-(x 7))) - (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 5) + (x 7)) * ((x 3) + (-(x 7))))) + (((0 : F)) * (((3 : F) * (x 0)) + (x 2) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 7))) - (((3 : F) * (x 0)) + ((2 : F) * (x 2)) + ((2 : F) * (x 3)) + ((-2 : F) * (x 4)) + (-(x 7))) * ((-(x 4)) + (x 6))) + ((2 : F) * (((0 : F)) * (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (-(x 6)) + (x 7)) - (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 5) + (x 7)) * ((-(x 4)) + (x 6)))) + ((10 : F) * (((0 : F)) * ((x 4) + (-(x 6))) - ((x 3) + (-(x 7))) * ((-(x 4)) + (x 6)))) + ((-2 : F) * (((0 : F)) * (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (-(x 6)) + (x 7)) - ((x 5) + (-(x 7))) * ((-(x 4)) + (x 6)))) + ((8 : F) * (((0 : F)) * ((x 4) + (-(x 6))) - ((x 3) + (-(x 7))) * (((3 : F) * (x 0)) + (x 2) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 7))))) + ((-8 : F) * (((0 : F)) * (((-3 : F) * (x 0)) + (-(x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (-(x 6)) + (x 7)) - ((x 5) + (-(x 7))) * (((3 : F) * (x 0)) + (x 2) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 7)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + ((0 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (2:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C13820_2

namespace C13927_2
-- Scheme 13927, output axis 2, zero-based terms 4, 10, 11, 12, 13, 14, 15, 17, 18.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (0 : Form F), (0 : Form F)], ![(e 6), (e 1) + (e 6), (-(e 6)) + (e 7), (0 : Form F), (-(e 6)) + (e 7)], ![(0 : Form F), (0 : Form F), ((2 : F) • (e 2)) + (-(e 7)), (0 : Form F), (e 5) + (-(e 7))], ![(e 1) + (-(e 2)) + (e 3) + (e 4) + (e 6) + (e 7), (e 1) + (-(e 2)) + (e 3) + (e 4) + (e 6) + (e 7), (-(e 1)) + (e 2) + (-(e 3)) + (-(e 4)) + (-(e 6)) + (-(e 7)), (-(e 1)) + (e 2) + (e 3) + (-(e 4)) + (-(e 7)), (-(e 1)) + (e 2) + (-(e 3)) + (-(e 4)) + (-(e 6)) + (-(e 7))], ![(-(e 1)) + (e 2) + (-(e 3)) + (e 4) + (-(e 7)), (-(e 1)) + (e 2) + (-(e 3)) + (e 4) + (-(e 7)), (e 1) + (-(e 2)) + (e 3) + (-(e 4)) + (e 7), (e 1) + (-(e 2)) + (e 3) + (-(e 4)) + (e 7), (e 1) + (-(e 2)) + (e 3) + (e 4) + (e 5) + (e 7)]]
def L : Form F := (e 3) + (-(e 4))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 1 0)) + (M x 1 1) := by
  change (1 : F) * x 1 = (-((x 6))) + ((x 1) + (x 6))
  ring
theorem coord2 (x : V F) : (2 : F) * x 2 = (M x 1 0) + (M x 1 2) + (M x 2 2) := by
  change (2 : F) * x 2 = ((x 6)) + ((-(x 6)) + (x 7)) + (((2 : F) * (x 2)) + (-(x 7)))
  ring
theorem coord3 (x : V F) : (2 : F) * x 3 = (-(M x 1 0)) + (M x 3 0) + (M x 3 3) := by
  change (2 : F) * x 3 = (-((x 6))) + ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)) + ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (2 : F) * x 4 = ((-2 : F) * (M x 1 1)) + (-(M x 1 2)) + (M x 2 2) + (M x 3 0) + (-(M x 3 3)) := by
  change (2 : F) * x 4 = ((-2 : F) * ((x 1) + (x 6))) + (-((-(x 6)) + (x 7))) + (((2 : F) * (x 2)) + (-(x 7))) + ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)) + (-((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 1 0) + (M x 1 2) + (M x 2 4) := by
  change (1 : F) * x 5 = ((x 6)) + ((-(x 6)) + (x 7)) + ((x 5) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 1 0) := by
  change (1 : F) * x 6 = ((x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 1 0) + (M x 1 2) := by
  change (1 : F) * x 7 = ((x 6)) + ((-(x 6)) + (x 7))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (4:F) * (L x)^2 = ((4 : F) * (minor (M x) 1 3 0 1)) + ((2 : F) * (minor (M x) 1 3 0 2)) + (minor (M x) 1 3 0 3) + ((-2 : F) * (minor (M x) 1 3 1 3)) + (minor (M x) 1 3 2 3) + ((2 : F) * (minor (M x) 1 4 0 1)) + (minor (M x) 1 4 0 2) + ((-2 : F) * (minor (M x) 2 3 0 2)) + (minor (M x) 2 3 2 3) + ((-2 : F) * (minor (M x) 2 3 3 4)) + (-(minor (M x) 2 4 0 2)) + ((4 : F) * (minor (M x) 3 4 0 3)) + ((-2 : F) * (minor (M x) 3 4 3 4)) := by
  change (4:F) * ((x 3) + (-(x 4)))^2 = ((4 : F) * (((x 6)) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)) - ((x 1) + (x 6)) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)))) + ((2 : F) * (((x 6)) * ((-(x 1)) + (x 2) + (-(x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) - ((-(x 6)) + (x 7)) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)))) + (((x 6)) * ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))) - ((0 : F)) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7))) + ((-2 : F) * (((x 1) + (x 6)) * ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))) - ((0 : F)) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)))) + (((-(x 6)) + (x 7)) * ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 2) + (-(x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7)))) + ((2 : F) * (((x 6)) * ((-(x 1)) + (x 2) + (-(x 3)) + (x 4) + (-(x 7))) - ((x 1) + (x 6)) * ((-(x 1)) + (x 2) + (-(x 3)) + (x 4) + (-(x 7))))) + (((x 6)) * ((x 1) + (-(x 2)) + (x 3) + (-(x 4)) + (x 7)) - ((-(x 6)) + (x 7)) * ((-(x 1)) + (x 2) + (-(x 3)) + (x 4) + (-(x 7)))) + ((-2 : F) * (((0 : F)) * ((-(x 1)) + (x 2) + (-(x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) - (((2 : F) * (x 2)) + (-(x 7))) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)))) + ((((2 : F) * (x 2)) + (-(x 7))) * ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 2) + (-(x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7)))) + ((-2 : F) * (((0 : F)) * ((-(x 1)) + (x 2) + (-(x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) - ((x 5) + (-(x 7))) * ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))))) + (-(((0 : F)) * ((x 1) + (-(x 2)) + (x 3) + (-(x 4)) + (x 7)) - (((2 : F) * (x 2)) + (-(x 7))) * ((-(x 1)) + (x 2) + (-(x 3)) + (x 4) + (-(x 7))))) + ((4 : F) * (((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 6) + (x 7)) * ((x 1) + (-(x 2)) + (x 3) + (-(x 4)) + (x 7)) - ((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))) * ((-(x 1)) + (x 2) + (-(x 3)) + (x 4) + (-(x 7))))) + ((-2 : F) * (((-(x 1)) + (x 2) + (x 3) + (-(x 4)) + (-(x 7))) * ((x 1) + (-(x 2)) + (x 3) + (x 4) + (x 5) + (x 7)) - ((-(x 1)) + (x 2) + (-(x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) * ((x 1) + (-(x 2)) + (x 3) + (-(x 4)) + (x 7))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (4:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C13927_2

namespace C40051_1
-- Scheme 40051, output axis 1, zero-based terms 6, 10, 11, 13, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (-(e 2)) + (e 3) + (e 5) + (e 6), (e 6), (e 2) + (-(e 3)) + (-(e 5)) + (e 7), (-(e 4)) + (-(e 7))], ![(0 : Form F), (e 1) + (e 2) + (-(e 3)) + (-(e 5)), (0 : Form F), (-(e 2)) + (e 3) + (e 5) + (-(e 7)), (e 4) + (e 7)], ![(0 : Form F), (e 2) + (-(e 3)) + (-(e 5)) + (-(e 6)), (e 2) + (-(e 6)), (-(e 2)) + (e 3) + (e 5) + (-(e 7)), (e 4) + (e 7)], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (-(e 7)), (e 4) + (e 7)], ![(0 : Form F), (-(e 2)) + (e 3) + (e 5) + (e 6), (-(e 5)) + (e 6), (e 2) + (-(e 3)) + (-(e 5)) + (e 7), (-(e 5)) + (-(e 7))]]
def L : Form F := (e 3) + (e 5)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 0 2)) + (M x 1 1) + (-(M x 2 2)) + (M x 3 3) + (-(M x 4 4)) := by
  change (1 : F) * x 1 = (-((x 6))) + ((x 1) + (x 2) + (-(x 3)) + (-(x 5))) + (-((x 2) + (-(x 6)))) + ((x 3) + (-(x 7))) + (-((-(x 5)) + (-(x 7))))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 2) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 6)) + ((x 2) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 2)) + (M x 3 3) + (M x 4 2) + (-(M x 4 4)) := by
  change (1 : F) * x 3 = (-((x 6))) + ((x 3) + (-(x 7))) + ((-(x 5)) + (x 6)) + (-((-(x 5)) + (-(x 7))))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 2) + (-(M x 0 4)) + (-(M x 4 2)) + (M x 4 4) := by
  change (1 : F) * x 4 = ((x 6)) + (-((-(x 4)) + (-(x 7)))) + (-((-(x 5)) + (x 6))) + ((-(x 5)) + (-(x 7)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 2) + (-(M x 4 2)) := by
  change (1 : F) * x 5 = ((x 6)) + (-((-(x 5)) + (x 6)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 2) := by
  change (1 : F) * x 6 = ((x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 2)) + (M x 4 2) + (-(M x 4 4)) := by
  change (1 : F) * x 7 = (-((x 6))) + ((-(x 5)) + (x 6)) + (-((-(x 5)) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 2 4)) + (minor (M x) 0 2 2 4) + (minor (M x) 0 3 1 3) + (minor (M x) 0 3 1 4) + (-(minor (M x) 0 3 3 4)) + (-(minor (M x) 0 4 1 4)) + (minor (M x) 2 3 2 3) + (-(minor (M x) 2 4 2 4)) := by
  change (1:F) * ((x 3) + (x 5))^2 = (-(((x 6)) * ((x 4) + (x 7)) - ((-(x 4)) + (-(x 7))) * ((0 : F)))) + (((x 6)) * ((x 4) + (x 7)) - ((-(x 4)) + (-(x 7))) * ((x 2) + (-(x 6)))) + (((-(x 2)) + (x 3) + (x 5) + (x 6)) * ((x 3) + (-(x 7))) - ((x 2) + (-(x 3)) + (-(x 5)) + (x 7)) * ((0 : F))) + (((-(x 2)) + (x 3) + (x 5) + (x 6)) * ((x 4) + (x 7)) - ((-(x 4)) + (-(x 7))) * ((0 : F))) + (-(((x 2) + (-(x 3)) + (-(x 5)) + (x 7)) * ((x 4) + (x 7)) - ((-(x 4)) + (-(x 7))) * ((x 3) + (-(x 7))))) + (-(((-(x 2)) + (x 3) + (x 5) + (x 6)) * ((-(x 5)) + (-(x 7))) - ((-(x 4)) + (-(x 7))) * ((-(x 2)) + (x 3) + (x 5) + (x 6)))) + (((x 2) + (-(x 6))) * ((x 3) + (-(x 7))) - ((-(x 2)) + (x 3) + (x 5) + (-(x 7))) * ((0 : F))) + (-(((x 2) + (-(x 6))) * ((-(x 5)) + (-(x 7))) - ((x 4) + (x 7)) * ((-(x 5)) + (x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + ((0 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40051_1

namespace C40053_1
-- Scheme 40053, output axis 1, zero-based terms 1, 10, 11, 13, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 1) + (-(e 3)) + (e 6), (0 : Form F), (0 : Form F), (-(e 1)) + (e 3) + (-(e 4)) + (-(e 6))], ![(0 : Form F), (e 3) + (-(e 6)), (0 : Form F), (0 : Form F), (e 1) + (-(e 3)) + (e 4) + (e 6)], ![(0 : Form F), (0 : Form F), (e 2) + (e 6), (-(e 6)) + (e 7), (e 4) + (-(e 7))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (-(e 7)), (-(e 4)) + (e 7)], ![(0 : Form F), (-(e 1)) + (e 3) + (e 5) + (-(e 6)), (-(e 5)) + (-(e 6)), (e 6) + (-(e 7)), (e 1) + (-(e 3)) + (e 6) + (e 7)]]
def L : Form F := (e 3) + (-(e 6))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 3)) + (x 6)) + ((x 3) + (-(x 6)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 1) + (M x 0 4) + (M x 2 2) + (M x 2 3) + (M x 2 4) := by
  change (1 : F) * x 2 = ((x 1) + (-(x 3)) + (x 6)) + ((-(x 1)) + (x 3) + (-(x 4)) + (-(x 6))) + ((x 2) + (x 6)) + ((-(x 6)) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 1)) + (-(M x 0 4)) + (M x 1 1) + (-(M x 2 3)) + (-(M x 2 4)) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 3)) + (x 6))) + (-((-(x 1)) + (x 3) + (-(x 4)) + (-(x 6)))) + ((x 3) + (-(x 6))) + (-((-(x 6)) + (x 7))) + (-((x 4) + (-(x 7))))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 0 1)) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = (-((x 1) + (-(x 3)) + (x 6))) + (-((-(x 1)) + (x 3) + (-(x 4)) + (-(x 6))))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 1) + (M x 0 4) + (M x 2 3) + (M x 2 4) + (-(M x 4 2)) := by
  change (1 : F) * x 5 = ((x 1) + (-(x 3)) + (x 6)) + ((-(x 1)) + (x 3) + (-(x 4)) + (-(x 6))) + ((-(x 6)) + (x 7)) + ((x 4) + (-(x 7))) + (-((-(x 5)) + (-(x 6))))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (-(M x 0 4)) + (-(M x 2 3)) + (-(M x 2 4)) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 3)) + (x 6))) + (-((-(x 1)) + (x 3) + (-(x 4)) + (-(x 6)))) + (-((-(x 6)) + (x 7))) + (-((x 4) + (-(x 7))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 1)) + (-(M x 0 4)) + (-(M x 2 4)) := by
  change (1 : F) * x 7 = (-((x 1) + (-(x 3)) + (x 6))) + (-((-(x 1)) + (x 3) + (-(x 4)) + (-(x 6)))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 2 1 3) + (minor (M x) 1 3 1 3) := by
  change (1:F) * ((x 3) + (-(x 6)))^2 = (((x 3) + (-(x 6))) * ((-(x 6)) + (x 7)) - ((0 : F)) * ((0 : F))) + (((x 3) + (-(x 6))) * ((x 3) + (-(x 7))) - ((0 : F)) * ((0 : F)))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40053_1

namespace C40068_1
-- Scheme 40068, output axis 1, zero-based terms 4, 10, 12, 13, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 1) + (-(e 2)) + (e 5), (0 : Form F), (0 : Form F), (e 1) + (-(e 2)) + (-(e 4)) + (e 5)], ![(0 : Form F), (e 2) + (-(e 5)), (0 : Form F), (0 : Form F), (-(e 1)) + (e 2) + (e 4) + (-(e 5))], ![(0 : Form F), (0 : Form F), (e 2) + (e 7), (0 : Form F), (e 4) + (-(e 7))], ![(0 : Form F), (e 1) + (-(e 2)) + (e 5) + (e 6), (0 : Form F), (e 3) + (-(e 6)), (e 1) + (-(e 2)) + (-(e 4)) + (e 5)], ![(0 : Form F), (-(e 1)) + (e 2) + (-(e 5)) + (-(e 6)), (-(e 5)) + (-(e 7)), (-(e 5)) + (e 6), (-(e 1)) + (e 2) + (-(e 5)) + (e 7)]]
def L : Form F := (e 2) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 2)) + (x 5)) + ((x 2) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 0 1)) + (M x 0 4) + (M x 2 2) + (M x 2 4) := by
  change (1 : F) * x 2 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + ((x 2) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 2 4) + (M x 3 3) + (M x 4 3) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (x 7)) + ((x 4) + (-(x 7))) + ((x 3) + (-(x 6))) + ((-(x 5)) + (x 6))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = ((x 1) + (-(x 2)) + (x 5)) + (-((x 1) + (-(x 2)) + (-(x 4)) + (x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 2 4) := by
  change (1 : F) * x 5 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 2 4) + (M x 4 3) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (-(M x 0 4)) + (-(M x 2 4)) := by
  change (1 : F) * x 7 = ((x 1) + (-(x 2)) + (x 5)) + (-((x 1) + (-(x 2)) + (-(x 4)) + (x 5))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 2 1 2) + (minor (M x) 1 4 1 2) := by
  change (1:F) * ((x 2) + (-(x 5)))^2 = (((x 2) + (-(x 5))) * ((x 2) + (x 7)) - ((0 : F)) * ((0 : F))) + (((x 2) + (-(x 5))) * ((-(x 5)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 2) + (-(x 5)) + (-(x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 1, 0, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40068_1

namespace C40069_1
-- Scheme 40069, output axis 1, zero-based terms 4, 10, 12, 13, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 1) + (-(e 2)) + (e 5), (0 : Form F), (0 : Form F), (e 1) + (-(e 2)) + (-(e 4)) + (e 5)], ![(0 : Form F), (e 2) + (-(e 5)), (0 : Form F), (0 : Form F), (-(e 1)) + (e 2) + (e 4) + (-(e 5))], ![(0 : Form F), (0 : Form F), (e 2) + (e 7), (0 : Form F), (e 4) + (-(e 7))], ![(0 : Form F), (e 1) + (-(e 2)) + (e 5) + (e 6), (0 : Form F), (e 3) + (-(e 6)), (e 1) + (-(e 2)) + (-(e 4)) + (e 5)], ![(0 : Form F), (-(e 1)) + (e 2) + (-(e 5)) + (-(e 6)), (-(e 5)) + (-(e 7)), (-(e 5)) + (e 6), (-(e 1)) + (e 2) + (-(e 5)) + (e 7)]]
def L : Form F := (e 2) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 2)) + (x 5)) + ((x 2) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 0 1)) + (M x 0 4) + (M x 2 2) + (M x 2 4) := by
  change (1 : F) * x 2 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + ((x 2) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 2 4) + (M x 3 3) + (M x 4 3) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (x 7)) + ((x 4) + (-(x 7))) + ((x 3) + (-(x 6))) + ((-(x 5)) + (x 6))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = ((x 1) + (-(x 2)) + (x 5)) + (-((x 1) + (-(x 2)) + (-(x 4)) + (x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 2 4) := by
  change (1 : F) * x 5 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 2 4) + (M x 4 3) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 2)) + (x 5))) + ((x 1) + (-(x 2)) + (-(x 4)) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (-(M x 0 4)) + (-(M x 2 4)) := by
  change (1 : F) * x 7 = ((x 1) + (-(x 2)) + (x 5)) + (-((x 1) + (-(x 2)) + (-(x 4)) + (x 5))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 2 1 2) + (minor (M x) 1 4 1 2) := by
  change (1:F) * ((x 2) + (-(x 5)))^2 = (((x 2) + (-(x 5))) * ((x 2) + (x 7)) - ((0 : F)) * ((0 : F))) + (((x 2) + (-(x 5))) * ((-(x 5)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 2) + (-(x 5)) + (-(x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 1, 0, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40069_1

namespace C40070_1
-- Scheme 40070, output axis 1, zero-based terms 4, 10, 12, 13, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (-(e 1)) + (e 2) + (-(e 5)), (0 : Form F), (0 : Form F), (e 1) + (-(e 2)) + (e 4) + (e 5)], ![(0 : Form F), (e 2) + (-(e 5)), (0 : Form F), (0 : Form F), (e 1) + (-(e 2)) + (e 4) + (e 5)], ![(0 : Form F), (0 : Form F), (e 2) + (-(e 7)), (0 : Form F), (e 4) + (-(e 7))], ![(0 : Form F), (e 1) + (-(e 2)) + (e 5) + (e 6), (0 : Form F), (e 3) + (-(e 6)), (-(e 1)) + (e 2) + (-(e 4)) + (-(e 5))], ![(0 : Form F), (-(e 1)) + (e 2) + (-(e 5)) + (-(e 6)), (-(e 5)) + (e 7), (-(e 5)) + (e 6), (e 1) + (-(e 2)) + (e 5) + (e 7)]]
def L : Form F := (e 2) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 0 1)) + (M x 1 1) := by
  change (1 : F) * x 1 = (-((-(x 1)) + (x 2) + (-(x 5)))) + ((x 2) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 1) + (M x 0 4) + (M x 2 2) + (-(M x 2 4)) := by
  change (1 : F) * x 2 = ((-(x 1)) + (x 2) + (-(x 5))) + ((x 1) + (-(x 2)) + (x 4) + (x 5)) + ((x 2) + (-(x 7))) + (-((x 4) + (-(x 7))))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 0 1) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (-(M x 2 4)) + (M x 3 3) + (M x 4 3) := by
  change (1 : F) * x 3 = ((-(x 1)) + (x 2) + (-(x 5))) + ((x 1) + (-(x 2)) + (x 4) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (-(x 7))) + (-((x 4) + (-(x 7)))) + ((x 3) + (-(x 6))) + ((-(x 5)) + (x 6))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (M x 0 4) := by
  change (1 : F) * x 4 = ((-(x 1)) + (x 2) + (-(x 5))) + ((x 1) + (-(x 2)) + (x 4) + (x 5))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 1) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (-(M x 2 4)) := by
  change (1 : F) * x 5 = ((-(x 1)) + (x 2) + (-(x 5))) + ((x 1) + (-(x 2)) + (x 4) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (-(x 7))) + (-((x 4) + (-(x 7))))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 1) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (-(M x 2 4)) + (M x 4 3) := by
  change (1 : F) * x 6 = ((-(x 1)) + (x 2) + (-(x 5))) + ((x 1) + (-(x 2)) + (x 4) + (x 5)) + (-((x 2) + (-(x 5)))) + ((x 2) + (-(x 7))) + (-((x 4) + (-(x 7)))) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (M x 0 4) + (-(M x 2 4)) := by
  change (1 : F) * x 7 = ((-(x 1)) + (x 2) + (-(x 5))) + ((x 1) + (-(x 2)) + (x 4) + (x 5)) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 2 1 2) + (minor (M x) 1 4 1 2) := by
  change (1:F) * ((x 2) + (-(x 5)))^2 = (((x 2) + (-(x 5))) * ((x 2) + (-(x 7))) - ((0 : F)) * ((0 : F))) + (((x 2) + (-(x 5))) * ((-(x 5)) + (x 7)) - ((0 : F)) * ((-(x 1)) + (x 2) + (-(x 5)) + (-(x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 1, 0, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40070_1

namespace C40087_1
-- Scheme 40087, output axis 1, zero-based terms 3, 9, 10, 11, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (e 1) + (e 2) + (-(e 5)), (0 : Form F), (e 1) + (e 2) + (e 4) + (-(e 5))], ![(0 : Form F), (e 1) + (e 7), (0 : Form F), (0 : Form F), (e 4) + (-(e 7))], ![(0 : Form F), (0 : Form F), (-(e 1)) + (e 5), (0 : Form F), (-(e 1)) + (-(e 2)) + (-(e 4)) + (e 5)], ![(0 : Form F), (0 : Form F), (e 1) + (e 2) + (-(e 5)) + (-(e 6)), (e 3) + (-(e 6)), (e 1) + (e 2) + (e 4) + (-(e 5))], ![(0 : Form F), (-(e 5)) + (-(e 7)), (e 1) + (e 2) + (-(e 5)) + (-(e 6)), (e 5) + (-(e 6)), (e 1) + (e 2) + (-(e 5)) + (e 7)]]
def L : Form F := (e 2) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 2) + (-(M x 0 4)) + (M x 1 1) + (M x 1 4) := by
  change (1 : F) * x 1 = ((x 1) + (x 2) + (-(x 5))) + (-((x 1) + (x 2) + (x 4) + (-(x 5)))) + ((x 1) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 2) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 1) + (x 2) + (-(x 5))) + ((-(x 1)) + (x 5))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 0 2) + (-(M x 0 4)) + (M x 1 1) + (M x 1 4) + (M x 2 2) + (M x 3 3) + (-(M x 4 3)) := by
  change (1 : F) * x 3 = ((x 1) + (x 2) + (-(x 5))) + (-((x 1) + (x 2) + (x 4) + (-(x 5)))) + ((x 1) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 1)) + (x 5)) + ((x 3) + (-(x 6))) + (-((x 5) + (-(x 6))))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 0 2)) + (M x 0 4) := by
  change (1 : F) * x 4 = (-((x 1) + (x 2) + (-(x 5)))) + ((x 1) + (x 2) + (x 4) + (-(x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 2) + (-(M x 0 4)) + (M x 1 1) + (M x 1 4) + (M x 2 2) := by
  change (1 : F) * x 5 = ((x 1) + (x 2) + (-(x 5))) + (-((x 1) + (x 2) + (x 4) + (-(x 5)))) + ((x 1) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 1)) + (x 5))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 2) + (-(M x 0 4)) + (M x 1 1) + (M x 1 4) + (M x 2 2) + (-(M x 4 3)) := by
  change (1 : F) * x 6 = ((x 1) + (x 2) + (-(x 5))) + (-((x 1) + (x 2) + (x 4) + (-(x 5)))) + ((x 1) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 1)) + (x 5)) + (-((x 5) + (-(x 6))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 2)) + (M x 0 4) + (-(M x 1 4)) := by
  change (1 : F) * x 7 = (-((x 1) + (x 2) + (-(x 5)))) + ((x 1) + (x 2) + (x 4) + (-(x 5))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 2 2 4)) + (-(minor (M x) 0 3 2 4)) + (minor (M x) 0 4 3 4) + (-(minor (M x) 1 2 1 2)) + (minor (M x) 1 2 2 4) + (-(minor (M x) 1 3 1 2)) + (minor (M x) 1 3 2 4) + (minor (M x) 1 4 1 3) + (-(minor (M x) 1 4 3 4)) := by
  change (1:F) * ((x 2) + (-(x 5)))^2 = (-(((x 1) + (x 2) + (-(x 5))) * ((-(x 1)) + (-(x 2)) + (-(x 4)) + (x 5)) - ((x 1) + (x 2) + (x 4) + (-(x 5))) * ((-(x 1)) + (x 5)))) + (-(((x 1) + (x 2) + (-(x 5))) * ((x 1) + (x 2) + (x 4) + (-(x 5))) - ((x 1) + (x 2) + (x 4) + (-(x 5))) * ((x 1) + (x 2) + (-(x 5)) + (-(x 6))))) + (((0 : F)) * ((x 1) + (x 2) + (-(x 5)) + (x 7)) - ((x 1) + (x 2) + (x 4) + (-(x 5))) * ((x 5) + (-(x 6)))) + (-(((x 1) + (x 7)) * ((-(x 1)) + (x 5)) - ((0 : F)) * ((0 : F)))) + (((0 : F)) * ((-(x 1)) + (-(x 2)) + (-(x 4)) + (x 5)) - ((x 4) + (-(x 7))) * ((-(x 1)) + (x 5))) + (-(((x 1) + (x 7)) * ((x 1) + (x 2) + (-(x 5)) + (-(x 6))) - ((0 : F)) * ((0 : F)))) + (((0 : F)) * ((x 1) + (x 2) + (x 4) + (-(x 5))) - ((x 4) + (-(x 7))) * ((x 1) + (x 2) + (-(x 5)) + (-(x 6)))) + (((x 1) + (x 7)) * ((x 5) + (-(x 6))) - ((0 : F)) * ((-(x 5)) + (-(x 7)))) + (-(((0 : F)) * ((x 1) + (x 2) + (-(x 5)) + (x 7)) - ((x 4) + (-(x 7))) * ((x 5) + (-(x 6)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 1, 0, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40087_1

namespace C40091_1
-- Scheme 40091, output axis 1, zero-based terms 4, 10, 11, 12, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (e 1) + (-(e 3)) + (-(e 5)), (-(e 1)) + (e 3) + (e 4) + (e 5)], ![(0 : Form F), (e 1) + (-(e 7)), (0 : Form F), (0 : Form F), (e 4) + (-(e 7))], ![(0 : Form F), (0 : Form F), (e 2) + (e 6), (-(e 1)) + (e 3) + (e 5) + (-(e 6)), (e 1) + (-(e 3)) + (-(e 4)) + (-(e 5))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 1) + (-(e 5)), (-(e 1)) + (e 3) + (e 4) + (e 5)], ![(0 : Form F), (-(e 5)) + (e 7), (-(e 5)) + (-(e 6)), (e 1) + (-(e 3)) + (-(e 5)) + (e 6), (-(e 1)) + (e 3) + (e 5) + (e 7)]]
def L : Form F := (e 3) + (e 5)
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 3) + (M x 0 4) + (M x 1 1) + (-(M x 1 4)) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 3)) + (-(x 5))) + ((-(x 1)) + (x 3) + (x 4) + (x 5)) + ((x 1) + (-(x 7))) + (-((x 4) + (-(x 7))))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 3) + (M x 0 4) + (M x 1 1) + (-(M x 1 4)) + (M x 2 2) + (-(M x 3 3)) + (M x 4 2) := by
  change (1 : F) * x 2 = ((x 1) + (-(x 3)) + (-(x 5))) + ((-(x 1)) + (x 3) + (x 4) + (x 5)) + ((x 1) + (-(x 7))) + (-((x 4) + (-(x 7)))) + ((x 2) + (x 6)) + (-((x 1) + (-(x 5)))) + ((-(x 5)) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 3)) + (M x 3 3) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 3)) + (-(x 5)))) + ((x 1) + (-(x 5)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 3) + (M x 0 4) := by
  change (1 : F) * x 4 = ((x 1) + (-(x 3)) + (-(x 5))) + ((-(x 1)) + (x 3) + (x 4) + (x 5))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 3) + (M x 0 4) + (M x 1 1) + (-(M x 1 4)) + (-(M x 3 3)) := by
  change (1 : F) * x 5 = ((x 1) + (-(x 3)) + (-(x 5))) + ((-(x 1)) + (x 3) + (x 4) + (x 5)) + ((x 1) + (-(x 7))) + (-((x 4) + (-(x 7)))) + (-((x 1) + (-(x 5))))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 3)) + (-(M x 0 4)) + (-(M x 1 1)) + (M x 1 4) + (M x 3 3) + (-(M x 4 2)) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 3)) + (-(x 5)))) + (-((-(x 1)) + (x 3) + (x 4) + (x 5))) + (-((x 1) + (-(x 7)))) + ((x 4) + (-(x 7))) + ((x 1) + (-(x 5))) + (-((-(x 5)) + (-(x 6))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 3) + (M x 0 4) + (-(M x 1 4)) := by
  change (1 : F) * x 7 = ((x 1) + (-(x 3)) + (-(x 5))) + ((-(x 1)) + (x 3) + (x 4) + (x 5)) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 2 3 4)) + (-(minor (M x) 0 3 3 4)) + (minor (M x) 0 4 2 4) + (minor (M x) 1 2 1 3) + (minor (M x) 1 2 3 4) + (minor (M x) 1 3 1 3) + (minor (M x) 1 3 3 4) + (-(minor (M x) 1 4 1 2)) + (-(minor (M x) 1 4 2 4)) := by
  change (1:F) * ((x 3) + (x 5))^2 = (-(((x 1) + (-(x 3)) + (-(x 5))) * ((x 1) + (-(x 3)) + (-(x 4)) + (-(x 5))) - ((-(x 1)) + (x 3) + (x 4) + (x 5)) * ((-(x 1)) + (x 3) + (x 5) + (-(x 6))))) + (-(((x 1) + (-(x 3)) + (-(x 5))) * ((-(x 1)) + (x 3) + (x 4) + (x 5)) - ((-(x 1)) + (x 3) + (x 4) + (x 5)) * ((x 1) + (-(x 5))))) + (((0 : F)) * ((-(x 1)) + (x 3) + (x 5) + (x 7)) - ((-(x 1)) + (x 3) + (x 4) + (x 5)) * ((-(x 5)) + (-(x 6)))) + (((x 1) + (-(x 7))) * ((-(x 1)) + (x 3) + (x 5) + (-(x 6))) - ((0 : F)) * ((0 : F))) + (((0 : F)) * ((x 1) + (-(x 3)) + (-(x 4)) + (-(x 5))) - ((x 4) + (-(x 7))) * ((-(x 1)) + (x 3) + (x 5) + (-(x 6)))) + (((x 1) + (-(x 7))) * ((x 1) + (-(x 5))) - ((0 : F)) * ((0 : F))) + (((0 : F)) * ((-(x 1)) + (x 3) + (x 4) + (x 5)) - ((x 4) + (-(x 7))) * ((x 1) + (-(x 5)))) + (-(((x 1) + (-(x 7))) * ((-(x 5)) + (-(x 6))) - ((0 : F)) * ((-(x 5)) + (x 7)))) + (-(((0 : F)) * ((-(x 1)) + (x 3) + (x 5) + (x 7)) - ((x 4) + (-(x 7))) * ((-(x 5)) + (-(x 6)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + ((0 : F))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40091_1

namespace C40092_1
-- Scheme 40092, output axis 1, zero-based terms 8, 10, 11, 12, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 1) + (-(e 3)) + (e 5), (0 : Form F), (0 : Form F), (e 1) + (-(e 3)) + (-(e 4)) + (e 5)], ![(0 : Form F), (e 3) + (-(e 5)), (0 : Form F), (0 : Form F), (-(e 1)) + (e 3) + (e 4) + (-(e 5))], ![(0 : Form F), (e 1) + (-(e 3)) + (e 5) + (e 6), (e 2) + (-(e 6)), (0 : Form F), (e 1) + (-(e 3)) + (-(e 4)) + (e 5)], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (e 7), (e 4) + (-(e 7))], ![(0 : Form F), (-(e 1)) + (e 3) + (-(e 5)) + (-(e 6)), (-(e 5)) + (e 6), (-(e 5)) + (-(e 7)), (-(e 1)) + (e 3) + (-(e 5)) + (e 7)]]
def L : Form F := (e 3) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 3)) + (x 5)) + ((x 3) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 3 3) + (M x 3 4) + (M x 4 2) := by
  change (1 : F) * x 2 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 2) + (-(x 6))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 1)) + (M x 0 4) + (M x 3 3) + (M x 3 4) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + ((x 3) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = ((x 1) + (-(x 3)) + (x 5)) + (-((x 1) + (-(x 3)) + (-(x 4)) + (x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 3 3) + (M x 3 4) := by
  change (1 : F) * x 5 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 3 3) + (M x 3 4) + (M x 4 2) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (-(M x 0 4)) + (-(M x 3 4)) := by
  change (1 : F) * x 7 = ((x 1) + (-(x 3)) + (x 5)) + (-((x 1) + (-(x 3)) + (-(x 4)) + (x 5))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 3 1 3) + (minor (M x) 1 4 1 3) := by
  change (1:F) * ((x 3) + (-(x 5)))^2 = (((x 3) + (-(x 5))) * ((x 3) + (x 7)) - ((0 : F)) * ((0 : F))) + (((x 3) + (-(x 5))) * ((-(x 5)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 3) + (-(x 5)) + (-(x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40092_1

namespace C40093_1
-- Scheme 40093, output axis 1, zero-based terms 7, 10, 11, 12, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 1) + (-(e 3)) + (e 5), (0 : Form F), (0 : Form F), (e 1) + (-(e 3)) + (-(e 4)) + (e 5)], ![(0 : Form F), (e 3) + (-(e 5)), (0 : Form F), (0 : Form F), (-(e 1)) + (e 3) + (e 4) + (-(e 5))], ![(0 : Form F), (e 1) + (-(e 3)) + (e 5) + (e 6), (e 2) + (-(e 6)), (0 : Form F), (e 1) + (-(e 3)) + (-(e 4)) + (e 5)], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (e 7), (e 4) + (-(e 7))], ![(0 : Form F), (-(e 1)) + (e 3) + (-(e 5)) + (-(e 6)), (-(e 5)) + (e 6), (-(e 5)) + (-(e 7)), (-(e 1)) + (e 3) + (-(e 5)) + (e 7)]]
def L : Form F := (e 3) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 3)) + (x 5)) + ((x 3) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 3 3) + (M x 3 4) + (M x 4 2) := by
  change (1 : F) * x 2 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 2) + (-(x 6))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 1)) + (M x 0 4) + (M x 3 3) + (M x 3 4) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + ((x 3) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = ((x 1) + (-(x 3)) + (x 5)) + (-((x 1) + (-(x 3)) + (-(x 4)) + (x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 3 3) + (M x 3 4) := by
  change (1 : F) * x 5 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 3 3) + (M x 3 4) + (M x 4 2) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (-(M x 0 4)) + (-(M x 3 4)) := by
  change (1 : F) * x 7 = ((x 1) + (-(x 3)) + (x 5)) + (-((x 1) + (-(x 3)) + (-(x 4)) + (x 5))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 3 1 3) + (minor (M x) 1 4 1 3) := by
  change (1:F) * ((x 3) + (-(x 5)))^2 = (((x 3) + (-(x 5))) * ((x 3) + (x 7)) - ((0 : F)) * ((0 : F))) + (((x 3) + (-(x 5))) * ((-(x 5)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 3) + (-(x 5)) + (-(x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40093_1

namespace C40094_1
-- Scheme 40094, output axis 1, zero-based terms 6, 10, 11, 12, 14, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 1) + (-(e 3)) + (e 5), (0 : Form F), (0 : Form F), (e 1) + (-(e 3)) + (-(e 4)) + (e 5)], ![(0 : Form F), (e 3) + (-(e 5)), (0 : Form F), (0 : Form F), (-(e 1)) + (e 3) + (e 4) + (-(e 5))], ![(0 : Form F), (e 1) + (-(e 3)) + (e 5) + (e 6), (e 2) + (-(e 6)), (0 : Form F), (e 1) + (-(e 3)) + (-(e 4)) + (e 5)], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (e 7), (e 4) + (-(e 7))], ![(0 : Form F), (-(e 1)) + (e 3) + (-(e 5)) + (-(e 6)), (-(e 5)) + (e 6), (-(e 5)) + (-(e 7)), (-(e 1)) + (e 3) + (-(e 5)) + (e 7)]]
def L : Form F := (e 3) + (-(e 5))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 3)) + (x 5)) + ((x 3) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 2 2) + (M x 3 3) + (M x 3 4) + (M x 4 2) := by
  change (1 : F) * x 2 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 2) + (-(x 6))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 1)) + (M x 0 4) + (M x 3 3) + (M x 3 4) := by
  change (1 : F) * x 3 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + ((x 3) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = ((x 1) + (-(x 3)) + (x 5)) + (-((x 1) + (-(x 3)) + (-(x 4)) + (x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 3 3) + (M x 3 4) := by
  change (1 : F) * x 5 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (M x 0 4) + (-(M x 1 1)) + (M x 3 3) + (M x 3 4) + (M x 4 2) := by
  change (1 : F) * x 6 = (-((x 1) + (-(x 3)) + (x 5))) + ((x 1) + (-(x 3)) + (-(x 4)) + (x 5)) + (-((x 3) + (-(x 5)))) + ((x 3) + (x 7)) + ((x 4) + (-(x 7))) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (-(M x 0 4)) + (-(M x 3 4)) := by
  change (1 : F) * x 7 = ((x 1) + (-(x 3)) + (x 5)) + (-((x 1) + (-(x 3)) + (-(x 4)) + (x 5))) + (-((x 4) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (minor (M x) 1 3 1 3) + (minor (M x) 1 4 1 3) := by
  change (1:F) * ((x 3) + (-(x 5)))^2 = (((x 3) + (-(x 5))) * ((x 3) + (x 7)) - ((0 : F)) * ((0 : F))) + (((x 3) + (-(x 5))) * ((-(x 5)) + (-(x 7))) - ((0 : F)) * ((-(x 1)) + (x 3) + (-(x 5)) + (-(x 6))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40094_1

namespace C40111_1
-- Scheme 40111, output axis 1, zero-based terms 3, 9, 10, 12, 13, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (-(e 7)), (-(e 6)) + (e 7), (0 : Form F), (-(e 4)) + (e 6)], ![(0 : Form F), (e 1) + (-(e 7)), (-(e 6)) + (e 7), (0 : Form F), (-(e 4)) + (e 6)], ![(0 : Form F), (0 : Form F), (e 2) + (e 6), (0 : Form F), (e 4) + (-(e 6))], ![(0 : Form F), (0 : Form F), (0 : Form F), (-(e 0)) + ((2 : F) • (e 2)) + (-(e 3)) + (e 4) + (e 7), (-(e 0)) + ((2 : F) • (e 2)) + ((-2 : F) • (e 3)) + ((2 : F) • (e 4)) + (e 7)], ![(0 : Form F), (-(e 5)) + (e 7), (e 6) + (-(e 7)), (e 0) + ((-2 : F) • (e 2)) + ((2 : F) • (e 3)) + (-(e 4)) + (-(e 5)) + (-(e 7)), (e 0) + ((-2 : F) • (e 2)) + ((2 : F) • (e 3)) + (-(e 4)) + (-(e 6)) + (-(e 7))]]
def L : Form F := (e 4) + (-(e 7))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 0 1)) + (M x 1 1) := by
  change (1 : F) * x 1 = (-((-(x 7)))) + ((x 1) + (-(x 7)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 1) + (M x 0 2) + (M x 2 2) := by
  change (1 : F) * x 2 = ((-(x 7))) + ((-(x 6)) + (x 7)) + ((x 2) + (x 6))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 0)) + (M x 0 2) + (-(M x 0 4)) + ((2 : F) * (M x 2 2)) + (-(M x 3 3)) := by
  change (1 : F) * x 3 = (-((x 0))) + ((-(x 6)) + (x 7)) + (-((-(x 4)) + (x 6))) + ((2 : F) * ((x 2) + (x 6))) + (-((-(x 0)) + ((2 : F) * (x 2)) + (-(x 3)) + (x 4) + (x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 0 1)) + (-(M x 0 2)) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = (-((-(x 7)))) + (-((-(x 6)) + (x 7))) + (-((-(x 4)) + (x 6)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (-(M x 4 1)) := by
  change (1 : F) * x 5 = (-((-(x 7)))) + (-((-(x 5)) + (x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (-(M x 0 2)) := by
  change (1 : F) * x 6 = (-((-(x 7)))) + (-((-(x 6)) + (x 7)))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 1)) := by
  change (1 : F) * x 7 = (-((-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 0 4)) + ((-2 : F) * (minor (M x) 0 2 2 4)) + (-(minor (M x) 0 3 1 4)) + (-(minor (M x) 0 3 2 4)) + ((2 : F) * (minor (M x) 0 3 3 4)) + (minor (M x) 0 4 0 1) + (minor (M x) 0 4 1 2) + (-(minor (M x) 0 4 1 3)) + (-(minor (M x) 0 4 2 3)) + (minor (M x) 0 4 3 4) + ((2 : F) * (minor (M x) 2 4 1 2)) + (minor (M x) 2 4 1 4) + ((-2 : F) * (minor (M x) 3 4 1 3)) + (minor (M x) 3 4 1 4) := by
  change (1:F) * ((x 4) + (-(x 7)))^2 = (-(((x 0)) * ((-(x 4)) + (x 6)) - ((-(x 4)) + (x 6)) * ((0 : F)))) + ((-2 : F) * (((-(x 6)) + (x 7)) * ((x 4) + (-(x 6))) - ((-(x 4)) + (x 6)) * ((x 2) + (x 6)))) + (-(((-(x 7))) * ((-(x 0)) + ((2 : F) * (x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 7)) - ((-(x 4)) + (x 6)) * ((0 : F)))) + (-(((-(x 6)) + (x 7)) * ((-(x 0)) + ((2 : F) * (x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 7)) - ((-(x 4)) + (x 6)) * ((0 : F)))) + ((2 : F) * (((0 : F)) * ((-(x 0)) + ((2 : F) * (x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 7)) - ((-(x 4)) + (x 6)) * ((-(x 0)) + ((2 : F) * (x 2)) + (-(x 3)) + (x 4) + (x 7)))) + (((x 0)) * ((-(x 5)) + (x 7)) - ((-(x 7))) * ((0 : F))) + (((-(x 7))) * ((x 6) + (-(x 7))) - ((-(x 6)) + (x 7)) * ((-(x 5)) + (x 7))) + (-(((-(x 7))) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 5)) + (-(x 7))) - ((0 : F)) * ((-(x 5)) + (x 7)))) + (-(((-(x 6)) + (x 7)) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 5)) + (-(x 7))) - ((0 : F)) * ((x 6) + (-(x 7))))) + (((0 : F)) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) - ((-(x 4)) + (x 6)) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 5)) + (-(x 7)))) + ((2 : F) * (((0 : F)) * ((x 6) + (-(x 7))) - ((x 2) + (x 6)) * ((-(x 5)) + (x 7)))) + (((0 : F)) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) - ((x 4) + (-(x 6))) * ((-(x 5)) + (x 7))) + ((-2 : F) * (((0 : F)) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 5)) + (-(x 7))) - ((-(x 0)) + ((2 : F) * (x 2)) + (-(x 3)) + (x 4) + (x 7)) * ((-(x 5)) + (x 7)))) + (((0 : F)) * ((x 0) + ((-2 : F) * (x 2)) + ((2 : F) * (x 3)) + (-(x 4)) + (-(x 6)) + (-(x 7))) - ((-(x 0)) + ((2 : F) * (x 2)) + ((-2 : F) * (x 3)) + ((2 : F) * (x 4)) + (x 7)) * ((-(x 5)) + (x 7)))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40111_1

namespace C40119_1
-- Scheme 40119, output axis 1, zero-based terms 1, 10, 11, 12, 13, 14, 15, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 5), (0 : Form F), (e 5) + (-(e 7)), (-(e 0)) + ((2 : F) • (e 1)) + (-(e 2)) + (-(e 3)) + (e 7)], ![(0 : Form F), (e 1) + (-(e 5)), (0 : Form F), (-(e 5)) + (e 7), (e 0) + ((-2 : F) • (e 1)) + (e 2) + (e 3) + (-(e 7))], ![(0 : Form F), (-(e 5)) + (e 6), (e 2) + (-(e 6)), (-(e 5)) + (e 7), (e 0) + ((-2 : F) • (e 1)) + (e 2) + (e 3) + (-(e 7))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 3) + (-(e 7)), (-(e 0)) + ((2 : F) • (e 1)) + (-(e 2)) + (-(e 3)) + (e 7)], ![(0 : Form F), (e 5) + (-(e 6)), (-(e 4)) + (e 6), (e 5) + (-(e 7)), (-(e 4)) + (e 7)]]
def L : Form F := (e 2) + (-(e 3))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 5)) + ((x 1) + (-(x 5)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 1) + (M x 2 1) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 5)) + ((-(x 5)) + (x 6)) + ((x 2) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 0 1) + (-(M x 0 3)) + (M x 3 3) := by
  change (1 : F) * x 3 = ((x 5)) + (-((x 5) + (-(x 7)))) + ((x 3) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (M x 2 1) + (-(M x 4 2)) := by
  change (1 : F) * x 4 = ((x 5)) + ((-(x 5)) + (x 6)) + (-((-(x 4)) + (x 6)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 1) := by
  change (1 : F) * x 5 = ((x 5))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 1) + (M x 2 1) := by
  change (1 : F) * x 6 = ((x 5)) + ((-(x 5)) + (x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) + (-(M x 0 3)) := by
  change (1 : F) * x 7 = ((x 5)) + (-((x 5) + (-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = ((-2 : F) * (minor (M x) 0 1 0 3)) + ((4 : F) * (minor (M x) 0 1 1 3)) + (-(minor (M x) 0 2 0 2)) + (minor (M x) 0 2 1 2) + ((-2 : F) * (minor (M x) 0 2 1 3)) + (minor (M x) 0 2 1 4) + ((-4 : F) * (minor (M x) 0 2 2 3)) + (minor (M x) 0 2 2 4) + (-(minor (M x) 0 3 0 3)) + (minor (M x) 0 3 1 3) + (minor (M x) 0 3 1 4) + (minor (M x) 0 3 3 4) + (-(minor (M x) 0 4 2 3)) + (-(minor (M x) 0 4 3 4)) + ((2 : F) * (minor (M x) 1 2 1 2)) + ((2 : F) * (minor (M x) 1 3 1 3)) + ((-3 : F) * (minor (M x) 2 3 1 3)) + ((-4 : F) * (minor (M x) 2 3 2 3)) + (minor (M x) 2 4 1 2) + (-(minor (M x) 2 4 1 4)) := by
  change (1:F) * ((x 2) + (-(x 3)))^2 = ((-2 : F) * (((x 0)) * ((-(x 5)) + (x 7)) - ((x 5) + (-(x 7))) * ((0 : F)))) + ((4 : F) * (((x 5)) * ((-(x 5)) + (x 7)) - ((x 5) + (-(x 7))) * ((x 1) + (-(x 5))))) + (-(((x 0)) * ((x 2) + (-(x 6))) - ((0 : F)) * ((0 : F)))) + (((x 5)) * ((x 2) + (-(x 6))) - ((0 : F)) * ((-(x 5)) + (x 6))) + ((-2 : F) * (((x 5)) * ((-(x 5)) + (x 7)) - ((x 5) + (-(x 7))) * ((-(x 5)) + (x 6)))) + (((x 5)) * ((x 0) + ((-2 : F) * (x 1)) + (x 2) + (x 3) + (-(x 7))) - ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) * ((-(x 5)) + (x 6))) + ((-4 : F) * (((0 : F)) * ((-(x 5)) + (x 7)) - ((x 5) + (-(x 7))) * ((x 2) + (-(x 6))))) + (((0 : F)) * ((x 0) + ((-2 : F) * (x 1)) + (x 2) + (x 3) + (-(x 7))) - ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) * ((x 2) + (-(x 6)))) + (-(((x 0)) * ((x 3) + (-(x 7))) - ((x 5) + (-(x 7))) * ((0 : F)))) + (((x 5)) * ((x 3) + (-(x 7))) - ((x 5) + (-(x 7))) * ((0 : F))) + (((x 5)) * ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) - ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) * ((0 : F))) + (((x 5) + (-(x 7))) * ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) - ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) * ((x 3) + (-(x 7)))) + (-(((0 : F)) * ((x 5) + (-(x 7))) - ((x 5) + (-(x 7))) * ((-(x 4)) + (x 6)))) + (-(((x 5) + (-(x 7))) * ((-(x 4)) + (x 7)) - ((-(x 0)) + ((2 : F) * (x 1)) + (-(x 2)) + (-(x 3)) + (x 7)) * ((x 5) + (-(x 7))))) + ((2 : F) * (((x 1) + (-(x 5))) * ((x 2) + (-(x 6))) - ((0 : F)) * ((-(x 5)) + (x 6)))) + ((2 : F) * (((x 1) + (-(x 5))) * ((x 3) + (-(x 7))) - ((-(x 5)) + (x 7)) * ((0 : F)))) + ((-3 : F) * (((-(x 5)) + (x 6)) * ((x 3) + (-(x 7))) - ((-(x 5)) + (x 7)) * ((0 : F)))) + ((-4 : F) * (((x 2) + (-(x 6))) * ((x 3) + (-(x 7))) - ((-(x 5)) + (x 7)) * ((0 : F)))) + (((-(x 5)) + (x 6)) * ((-(x 4)) + (x 6)) - ((x 2) + (-(x 6))) * ((x 5) + (-(x 6)))) + (-(((-(x 5)) + (x 6)) * ((-(x 4)) + (x 7)) - ((x 0) + ((-2 : F) * (x 1)) + (x 2) + (x 3) + (-(x 7))) * ((x 5) + (-(x 6)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 1, 0, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40119_1

namespace C40406_1
-- Scheme 40406, output axis 1, zero-based terms 7, 12, 13, 14, 15, 16, 17, 18, 22.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (0 : Form F), (0 : Form F), (0 : Form F), (0 : Form F)], ![(0 : Form F), (e 1) + (-(e 7)), (0 : Form F), (0 : Form F), (e 4) + (-(e 7))], ![(0 : Form F), (0 : Form F), (-(e 0)) + (e 2) + (-(e 3)) + (-(e 4)) + ((2 : F) • (e 5)), (0 : Form F), (-(e 0)) + (-(e 3)) + ((2 : F) • (e 5))], ![(0 : Form F), (0 : Form F), (-(e 0)) + (-(e 3)) + (-(e 4)) + ((2 : F) • (e 5)) + (e 6), (e 3) + (-(e 6)), (-(e 0)) + (-(e 3)) + ((2 : F) • (e 5))], ![(e 5), (-(e 5)) + (e 7), (-(e 0)) + (-(e 3)) + (-(e 4)) + ((2 : F) • (e 5)) + (e 6), (e 5) + (-(e 6)), (-(e 0)) + (-(e 3)) + (-(e 4)) + ((2 : F) • (e 5)) + (e 7)]]
def L : Form F := (e 3) + (-(e 4))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 1 1) + (M x 4 0) + (M x 4 1) := by
  change (1 : F) * x 1 = ((x 1) + (-(x 7))) + ((x 5)) + ((-(x 5)) + (x 7))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 0) + (M x 1 4) + (M x 2 2) + (M x 3 3) + (M x 4 1) + (-(M x 4 3)) := by
  change (1 : F) * x 2 = ((x 0)) + ((x 4) + (-(x 7))) + ((-(x 0)) + (x 2) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5))) + ((x 3) + (-(x 6))) + ((-(x 5)) + (x 7)) + (-((x 5) + (-(x 6))))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 3 3) + (M x 4 0) + (-(M x 4 3)) := by
  change (1 : F) * x 3 = ((x 3) + (-(x 6))) + ((x 5)) + (-((x 5) + (-(x 6))))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 1 4) + (M x 4 0) + (M x 4 1) := by
  change (1 : F) * x 4 = ((x 4) + (-(x 7))) + ((x 5)) + ((-(x 5)) + (x 7))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 4 0) := by
  change (1 : F) * x 5 = ((x 5))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 4 0) + (-(M x 4 3)) := by
  change (1 : F) * x 6 = ((x 5)) + (-((x 5) + (-(x 6))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 4 0) + (M x 4 1) := by
  change (1 : F) * x 7 = ((x 5)) + ((-(x 5)) + (x 7))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 0 4)) + (-(minor (M x) 0 3 0 3)) + (minor (M x) 0 4 0 1) + (minor (M x) 0 4 0 3) + (minor (M x) 1 3 2 4) + ((3 : F) * (minor (M x) 1 3 3 4)) + ((-2 : F) * (minor (M x) 1 4 0 4)) + ((-2 : F) * (minor (M x) 1 4 3 4)) + (minor (M x) 2 3 3 4) + (minor (M x) 2 4 0 4) + ((-2 : F) * (minor (M x) 2 4 1 4)) + (-(minor (M x) 2 4 3 4)) + (-(minor (M x) 3 4 0 2)) + (-(minor (M x) 3 4 0 3)) + (minor (M x) 3 4 1 2) + (minor (M x) 3 4 1 3) := by
  change (1:F) * ((x 3) + (-(x 4)))^2 = (-(((x 0)) * ((x 4) + (-(x 7))) - ((0 : F)) * ((0 : F)))) + (-(((x 0)) * ((x 3) + (-(x 6))) - ((0 : F)) * ((0 : F)))) + (((x 0)) * ((-(x 5)) + (x 7)) - ((0 : F)) * ((x 5))) + (((x 0)) * ((x 5) + (-(x 6))) - ((0 : F)) * ((x 5))) + (((0 : F)) * ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) - ((x 4) + (-(x 7))) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 6))) + ((3 : F) * (((0 : F)) * ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) - ((x 4) + (-(x 7))) * ((x 3) + (-(x 6))))) + ((-2 : F) * (((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 7)) - ((x 4) + (-(x 7))) * ((x 5)))) + ((-2 : F) * (((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 7)) - ((x 4) + (-(x 7))) * ((x 5) + (-(x 6))))) + (((0 : F)) * ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) - ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) * ((x 3) + (-(x 6)))) + (((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 7)) - ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) * ((x 5))) + ((-2 : F) * (((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 7)) - ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) * ((-(x 5)) + (x 7)))) + (-(((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 7)) - ((-(x 0)) + (-(x 3)) + ((2 : F) * (x 5))) * ((x 5) + (-(x 6))))) + (-(((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 6)) - ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 6)) * ((x 5)))) + (-(((0 : F)) * ((x 5) + (-(x 6))) - ((x 3) + (-(x 6))) * ((x 5)))) + (((0 : F)) * ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 6)) - ((-(x 0)) + (-(x 3)) + (-(x 4)) + ((2 : F) * (x 5)) + (x 6)) * ((-(x 5)) + (x 7))) + (((0 : F)) * ((x 5) + (-(x 6))) - ((x 3) + (-(x 6))) * ((-(x 5)) + (x 7)))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40406_1

namespace C40591_1
-- Scheme 40591, output axis 1, zero-based terms 3, 9, 11, 12, 13, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (-(e 7)), (0 : Form F), (-(e 0)) + (-(e 4)) + (e 6) + (e 7), (e 0) + (-(e 6))], ![(0 : Form F), (e 1) + (e 7), (0 : Form F), (e 0) + (e 4) + (-(e 6)) + (-(e 7)), (-(e 0)) + (e 6)], ![(0 : Form F), (e 6) + (-(e 7)), (e 2) + (-(e 6)), (-(e 0)) + (-(e 4)) + (e 6) + (e 7), (e 0) + (-(e 6))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 0) + (e 3) + (e 4) + (-(e 6)), (-(e 0)) + (e 6)], ![(0 : Form F), (e 6) + (-(e 7)), (e 5) + (-(e 6)), (-(e 0)) + (-(e 4)) + (e 6) + (e 7), (e 0) + (e 4) + (-(e 5)) + (-(e 6))]]
def L : Form F := (e 4) + (-(e 6))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((-(x 7))) + ((x 1) + (x 7))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 0) + (-(M x 0 4)) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 0)) + (-((x 0) + (-(x 6)))) + ((x 2) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 0 1) + (M x 0 3) + (M x 3 3) := by
  change (1 : F) * x 3 = ((-(x 7))) + ((-(x 0)) + (-(x 4)) + (x 6) + (x 7)) + ((x 0) + (x 3) + (x 4) + (-(x 6)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 0 1)) + (-(M x 0 3)) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = (-((-(x 7)))) + (-((-(x 0)) + (-(x 4)) + (x 6) + (x 7))) + (-((x 0) + (-(x 6))))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 0) + (-(M x 0 4)) + (M x 4 2) := by
  change (1 : F) * x 5 = ((x 0)) + (-((x 0) + (-(x 6)))) + ((x 5) + (-(x 6)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 0) + (-(M x 0 4)) := by
  change (1 : F) * x 6 = ((x 0)) + (-((x 0) + (-(x 6))))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 1)) := by
  change (1 : F) * x 7 = (-((-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 0 3)) + (-(minor (M x) 0 1 0 4)) + (minor (M x) 0 2 0 1) + (minor (M x) 0 2 1 4) + (-(minor (M x) 0 4 1 2)) + (-(minor (M x) 0 4 1 4)) + (minor (M x) 0 4 2 3) + (-(minor (M x) 0 4 3 4)) := by
  change (1:F) * ((x 4) + (-(x 6)))^2 = (-(((x 0)) * ((x 0) + (x 4) + (-(x 6)) + (-(x 7))) - ((-(x 0)) + (-(x 4)) + (x 6) + (x 7)) * ((0 : F)))) + (-(((x 0)) * ((-(x 0)) + (x 6)) - ((x 0) + (-(x 6))) * ((0 : F)))) + (((x 0)) * ((x 6) + (-(x 7))) - ((-(x 7))) * ((0 : F))) + (((-(x 7))) * ((x 0) + (-(x 6))) - ((x 0) + (-(x 6))) * ((x 6) + (-(x 7)))) + (-(((-(x 7))) * ((x 5) + (-(x 6))) - ((0 : F)) * ((x 6) + (-(x 7))))) + (-(((-(x 7))) * ((x 0) + (x 4) + (-(x 5)) + (-(x 6))) - ((x 0) + (-(x 6))) * ((x 6) + (-(x 7))))) + (((0 : F)) * ((-(x 0)) + (-(x 4)) + (x 6) + (x 7)) - ((-(x 0)) + (-(x 4)) + (x 6) + (x 7)) * ((x 5) + (-(x 6)))) + (-(((-(x 0)) + (-(x 4)) + (x 6) + (x 7)) * ((x 0) + (x 4) + (-(x 5)) + (-(x 6))) - ((x 0) + (-(x 6))) * ((-(x 0)) + (-(x 4)) + (x 6) + (x 7))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40591_1

namespace C40593_1
-- Scheme 40593, output axis 1, zero-based terms 7, 9, 10, 12, 13, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (-(e 7)), (e 6) + (-(e 7)), (0 : Form F), (-(e 4)) + (e 6)], ![(0 : Form F), (e 1) + (-(e 7)), (e 6) + (-(e 7)), (0 : Form F), (-(e 4)) + (e 6)], ![(0 : Form F), (0 : Form F), (e 2) + (-(e 6)), (0 : Form F), (e 4) + (-(e 6))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 0) + (e 3) + (e 4) + (-(e 7)), (-(e 0)) + (e 7)], ![(0 : Form F), (-(e 5)) + (e 7), (-(e 6)) + (e 7), (-(e 0)) + (-(e 4)) + (e 5) + (e 7), (e 0) + (e 4) + (-(e 6)) + (-(e 7))]]
def L : Form F := (e 4) + (-(e 7))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 0 1)) + (M x 1 1) := by
  change (1 : F) * x 1 = (-((-(x 7)))) + ((x 1) + (-(x 7)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (-(M x 0 1)) + (M x 0 2) + (M x 2 2) := by
  change (1 : F) * x 2 = (-((-(x 7)))) + ((x 6) + (-(x 7))) + ((x 2) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 0)) + (-(M x 0 2)) + (M x 0 4) + (M x 3 3) := by
  change (1 : F) * x 3 = (-((x 0))) + (-((x 6) + (-(x 7)))) + ((-(x 4)) + (x 6)) + ((x 0) + (x 3) + (x 4) + (-(x 7)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (-(M x 0 1)) + (M x 0 2) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = (-((-(x 7)))) + ((x 6) + (-(x 7))) + (-((-(x 4)) + (x 6)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (-(M x 4 1)) := by
  change (1 : F) * x 5 = (-((-(x 7)))) + (-((-(x 5)) + (x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (M x 0 2) := by
  change (1 : F) * x 6 = (-((-(x 7)))) + ((x 6) + (-(x 7)))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 1)) := by
  change (1 : F) * x 7 = (-((-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 0 2)) + (minor (M x) 0 1 0 4) + (-(minor (M x) 0 3 1 4)) + (minor (M x) 0 4 1 2) + (-(minor (M x) 0 4 1 4)) + (-(minor (M x) 0 4 2 3)) + (-(minor (M x) 0 4 3 4)) := by
  change (1:F) * ((x 4) + (-(x 7)))^2 = (-(((x 0)) * ((x 6) + (-(x 7))) - ((x 6) + (-(x 7))) * ((0 : F)))) + (((x 0)) * ((-(x 4)) + (x 6)) - ((-(x 4)) + (x 6)) * ((0 : F))) + (-(((-(x 7))) * ((-(x 0)) + (x 7)) - ((-(x 4)) + (x 6)) * ((0 : F)))) + (((-(x 7))) * ((-(x 6)) + (x 7)) - ((x 6) + (-(x 7))) * ((-(x 5)) + (x 7))) + (-(((-(x 7))) * ((x 0) + (x 4) + (-(x 6)) + (-(x 7))) - ((-(x 4)) + (x 6)) * ((-(x 5)) + (x 7)))) + (-(((x 6) + (-(x 7))) * ((-(x 0)) + (-(x 4)) + (x 5) + (x 7)) - ((0 : F)) * ((-(x 6)) + (x 7)))) + (-(((0 : F)) * ((x 0) + (x 4) + (-(x 6)) + (-(x 7))) - ((-(x 4)) + (x 6)) * ((-(x 0)) + (-(x 4)) + (x 5) + (x 7))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40593_1

namespace C40594_1
-- Scheme 40594, output axis 1, zero-based terms 3, 9, 10, 12, 13, 15, 16, 17, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 7), (e 6) + (-(e 7)), (0 : Form F), (-(e 4)) + (e 6)], ![(0 : Form F), (e 1) + (-(e 7)), (-(e 6)) + (e 7), (0 : Form F), (e 4) + (-(e 6))], ![(0 : Form F), (0 : Form F), (e 2) + (-(e 6)), (0 : Form F), (e 4) + (-(e 6))], ![(0 : Form F), (0 : Form F), (0 : Form F), (e 0) + (e 3) + (-(e 4)) + (e 7), (-(e 0)) + (-(e 7))], ![(0 : Form F), (-(e 5)) + (e 7), (e 6) + (-(e 7)), (-(e 0)) + (e 4) + (-(e 5)) + (-(e 7)), (e 0) + (-(e 4)) + (e 6) + (e 7)]]
def L : Form F := (e 4) + (-(e 7))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 7)) + ((x 1) + (-(x 7)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 1) + (M x 0 2) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 7)) + ((x 6) + (-(x 7))) + ((x 2) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (-(M x 0 0)) + (M x 0 2) + (-(M x 0 4)) + (M x 3 3) := by
  change (1 : F) * x 3 = (-((x 0))) + ((x 6) + (-(x 7))) + (-((-(x 4)) + (x 6))) + ((x 0) + (x 3) + (-(x 4)) + (x 7))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (M x 0 2) + (-(M x 0 4)) := by
  change (1 : F) * x 4 = ((x 7)) + ((x 6) + (-(x 7))) + (-((-(x 4)) + (x 6)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 1) + (-(M x 4 1)) := by
  change (1 : F) * x 5 = ((x 7)) + (-((-(x 5)) + (x 7)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 1) + (M x 0 2) := by
  change (1 : F) * x 6 = ((x 7)) + ((x 6) + (-(x 7)))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (M x 0 1) := by
  change (1 : F) * x 7 = ((x 7))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = (-(minor (M x) 0 1 0 2)) + (minor (M x) 0 1 0 4) + (-(minor (M x) 0 3 1 4)) + (minor (M x) 0 4 1 2) + (-(minor (M x) 0 4 1 4)) + (minor (M x) 0 4 2 3) + (minor (M x) 0 4 3 4) := by
  change (1:F) * ((x 4) + (-(x 7)))^2 = (-(((x 0)) * ((-(x 6)) + (x 7)) - ((x 6) + (-(x 7))) * ((0 : F)))) + (((x 0)) * ((x 4) + (-(x 6))) - ((-(x 4)) + (x 6)) * ((0 : F))) + (-(((x 7)) * ((-(x 0)) + (-(x 7))) - ((-(x 4)) + (x 6)) * ((0 : F)))) + (((x 7)) * ((x 6) + (-(x 7))) - ((x 6) + (-(x 7))) * ((-(x 5)) + (x 7))) + (-(((x 7)) * ((x 0) + (-(x 4)) + (x 6) + (x 7)) - ((-(x 4)) + (x 6)) * ((-(x 5)) + (x 7)))) + (((x 6) + (-(x 7))) * ((-(x 0)) + (x 4) + (-(x 5)) + (-(x 7))) - ((0 : F)) * ((x 6) + (-(x 7)))) + (((0 : F)) * ((x 0) + (-(x 4)) + (x 6) + (x 7)) - ((-(x 4)) + (x 6)) * ((-(x 0)) + (x 4) + (-(x 5)) + (-(x 7))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 0, 1, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40594_1

namespace C40596_1
-- Scheme 40596, output axis 1, zero-based terms 7, 10, 11, 12, 13, 14, 15, 16, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (e 6), (e 6) + (e 7), (0 : Form F), ((2 : F) • (e 0)) + (-(e 2)) + (-(e 3)) + (-(e 7))], ![(0 : Form F), (e 1) + (-(e 6)), (-(e 6)) + (-(e 7)), (0 : Form F), ((-2 : F) • (e 0)) + (e 2) + (e 3) + (e 7)], ![(0 : Form F), (0 : Form F), (e 2) + (e 7), (0 : Form F), ((2 : F) • (e 0)) + (-(e 2)) + (-(e 3)) + (-(e 7))], ![(0 : Form F), (e 5) + (-(e 6)), (-(e 6)) + (-(e 7)), (e 3) + (-(e 5)), ((-2 : F) • (e 0)) + (e 2) + (e 3) + (e 7)], ![(0 : Form F), (e 5) + (-(e 6)), (-(e 6)) + (-(e 7)), (e 4) + (-(e 5)), (e 4) + (e 7)]]
def L : Form F := (e 2) + (-(e 3))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (M x 0 1) + (M x 1 1) := by
  change (1 : F) * x 1 = ((x 6)) + ((x 1) + (-(x 6)))
  ring
theorem coord2 (x : V F) : (1 : F) * x 2 = (M x 0 1) + (-(M x 0 2)) + (M x 2 2) := by
  change (1 : F) * x 2 = ((x 6)) + (-((x 6) + (x 7))) + ((x 2) + (x 7))
  ring
theorem coord3 (x : V F) : (1 : F) * x 3 = (M x 0 1) + (M x 3 1) + (M x 3 3) := by
  change (1 : F) * x 3 = ((x 6)) + ((x 5) + (-(x 6))) + ((x 3) + (-(x 5)))
  ring
theorem coord4 (x : V F) : (1 : F) * x 4 = (M x 0 1) + (M x 3 1) + (M x 4 3) := by
  change (1 : F) * x 4 = ((x 6)) + ((x 5) + (-(x 6))) + ((x 4) + (-(x 5)))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (M x 0 1) + (M x 3 1) := by
  change (1 : F) * x 5 = ((x 6)) + ((x 5) + (-(x 6)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (M x 0 1) := by
  change (1 : F) * x 6 = ((x 6))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 1)) + (M x 0 2) := by
  change (1 : F) * x 7 = (-((x 6))) + ((x 6) + (x 7))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (1:F) * (L x)^2 = ((4 : F) * (minor (M x) 0 1 0 2)) + ((2 : F) * (minor (M x) 0 2 0 2)) + (-(minor (M x) 0 2 1 2)) + ((2 : F) * (minor (M x) 0 2 1 4)) + (minor (M x) 0 2 2 4) + ((2 : F) * (minor (M x) 0 3 0 1)) + ((2 : F) * (minor (M x) 0 3 0 3)) + ((-3 : F) * (minor (M x) 0 3 1 2)) + (-(minor (M x) 0 3 1 3)) + ((2 : F) * (minor (M x) 0 3 1 4)) + ((4 : F) * (minor (M x) 0 3 2 3)) + (minor (M x) 0 3 3 4) + (minor (M x) 0 4 1 3) + (-(minor (M x) 0 4 1 4)) + (-(minor (M x) 0 4 2 3)) + (minor (M x) 0 4 2 4) + ((4 : F) * (minor (M x) 2 3 1 2)) + ((-4 : F) * (minor (M x) 2 3 2 3)) := by
  change (1:F) * ((x 2) + (-(x 3)))^2 = ((4 : F) * (((x 0)) * ((-(x 6)) + (-(x 7))) - ((x 6) + (x 7)) * ((0 : F)))) + ((2 : F) * (((x 0)) * ((x 2) + (x 7)) - ((x 6) + (x 7)) * ((0 : F)))) + (-(((x 6)) * ((x 2) + (x 7)) - ((x 6) + (x 7)) * ((0 : F)))) + ((2 : F) * (((x 6)) * (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) - (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) * ((0 : F)))) + (((x 6) + (x 7)) * (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) - (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) * ((x 2) + (x 7))) + ((2 : F) * (((x 0)) * ((x 5) + (-(x 6))) - ((x 6)) * ((0 : F)))) + ((2 : F) * (((x 0)) * ((x 3) + (-(x 5))) - ((0 : F)) * ((0 : F)))) + ((-3 : F) * (((x 6)) * ((-(x 6)) + (-(x 7))) - ((x 6) + (x 7)) * ((x 5) + (-(x 6))))) + (-(((x 6)) * ((x 3) + (-(x 5))) - ((0 : F)) * ((x 5) + (-(x 6))))) + ((2 : F) * (((x 6)) * (((-2 : F) * (x 0)) + (x 2) + (x 3) + (x 7)) - (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) * ((x 5) + (-(x 6))))) + ((4 : F) * (((x 6) + (x 7)) * ((x 3) + (-(x 5))) - ((0 : F)) * ((-(x 6)) + (-(x 7))))) + (((0 : F)) * (((-2 : F) * (x 0)) + (x 2) + (x 3) + (x 7)) - (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) * ((x 3) + (-(x 5)))) + (((x 6)) * ((x 4) + (-(x 5))) - ((0 : F)) * ((x 5) + (-(x 6)))) + (-(((x 6)) * ((x 4) + (x 7)) - (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) * ((x 5) + (-(x 6))))) + (-(((x 6) + (x 7)) * ((x 4) + (-(x 5))) - ((0 : F)) * ((-(x 6)) + (-(x 7))))) + (((x 6) + (x 7)) * ((x 4) + (x 7)) - (((2 : F) * (x 0)) + (-(x 2)) + (-(x 3)) + (-(x 7))) * ((-(x 6)) + (-(x 7)))) + ((4 : F) * (((0 : F)) * ((-(x 6)) + (-(x 7))) - ((x 2) + (x 7)) * ((x 5) + (-(x 6))))) + ((-4 : F) * (((x 2) + (x 7)) * ((x 3) + (-(x 5))) - ((0 : F)) * ((-(x 6)) + (-(x 7)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 1, 0, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (1:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40596_1

namespace C40598_1
-- Scheme 40598, output axis 1, zero-based terms 7, 9, 10, 12, 13, 14, 15, 16, 21.
def M : V F →ₗ[F] W F := assemble ![![(e 0), (-(e 7)), (0 : Form F), (-(e 0)) + (-(e 2)) + (-(e 3)) + (-(e 4)) + (e 6) + (e 7), (-(e 0)) + (-(e 2)) + (-(e 3)) + (e 4) + (e 6)], ![(0 : Form F), (e 1) + (-(e 7)), (0 : Form F), (-(e 0)) + (-(e 2)) + (-(e 3)) + (-(e 4)) + (e 6) + (e 7), (-(e 0)) + (-(e 2)) + (-(e 3)) + (e 4) + (e 6)], ![(0 : Form F), (-(e 6)) + (e 7), ((2 : F) • (e 2)) + (-(e 6)), (e 0) + (e 2) + (e 3) + (e 4) + (-(e 6)) + (-(e 7)), (e 0) + (e 2) + (e 3) + (-(e 4)) + (-(e 6))], ![(0 : Form F), (0 : Form F), (0 : Form F), (-(e 0)) + (-(e 2)) + (e 3) + (-(e 4)) + (e 6), (-(e 0)) + (-(e 2)) + (-(e 3)) + (e 4) + (e 6)], ![(0 : Form F), (-(e 6)) + (e 7), (e 5) + (-(e 6)), (e 0) + (e 2) + (e 3) + (e 4) + (-(e 6)) + (-(e 7)), (e 0) + (e 2) + (e 3) + (e 4) + (-(e 5)) + (-(e 6))]]
def L : Form F := (e 3) + (-(e 4))
theorem coord0 (x : V F) : (1 : F) * x 0 = (M x 0 0) := by
  change (1 : F) * x 0 = ((x 0))
  ring
theorem coord1 (x : V F) : (1 : F) * x 1 = (-(M x 0 1)) + (M x 1 1) := by
  change (1 : F) * x 1 = (-((-(x 7)))) + ((x 1) + (-(x 7)))
  ring
theorem coord2 (x : V F) : (2 : F) * x 2 = (-(M x 0 1)) + (-(M x 2 1)) + (M x 2 2) := by
  change (2 : F) * x 2 = (-((-(x 7)))) + (-((-(x 6)) + (x 7))) + (((2 : F) * (x 2)) + (-(x 6)))
  ring
theorem coord3 (x : V F) : (2 : F) * x 3 = ((-2 : F) * (M x 0 0)) + ((-2 : F) * (M x 0 1)) + (-(M x 0 3)) + (-(M x 0 4)) + (-(M x 2 1)) + (-(M x 2 2)) := by
  change (2 : F) * x 3 = ((-2 : F) * ((x 0))) + ((-2 : F) * ((-(x 7)))) + (-((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7))) + (-((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6))) + (-((-(x 6)) + (x 7))) + (-(((2 : F) * (x 2)) + (-(x 6))))
  ring
theorem coord4 (x : V F) : (2 : F) * x 4 = (-(M x 0 1)) + (-(M x 0 3)) + (M x 0 4) := by
  change (2 : F) * x 4 = (-((-(x 7)))) + (-((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7))) + ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6))
  ring
theorem coord5 (x : V F) : (1 : F) * x 5 = (-(M x 0 1)) + (-(M x 2 1)) + (M x 4 2) := by
  change (1 : F) * x 5 = (-((-(x 7)))) + (-((-(x 6)) + (x 7))) + ((x 5) + (-(x 6)))
  ring
theorem coord6 (x : V F) : (1 : F) * x 6 = (-(M x 0 1)) + (-(M x 2 1)) := by
  change (1 : F) * x 6 = (-((-(x 7)))) + (-((-(x 6)) + (x 7)))
  ring
theorem coord7 (x : V F) : (1 : F) * x 7 = (-(M x 0 1)) := by
  change (1 : F) * x 7 = (-((-(x 7))))
  ring
theorem injective_M : Function.Injective (M (F:=F)) := by
  intro x y eq
  funext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord0,coord0,eq]
  · change x 1 = y 1
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord1,coord1,eq]
  · change x 2 = y 2
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord2,coord2,eq]
  · change x 3 = y 3
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord3,coord3,eq]
  · change x 4 = y 4
    apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
    rw [coord4,coord4,eq]
  · change x 5 = y 5
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord5,coord5,eq]
  · change x 6 = y 6
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord6,coord6,eq]
  · change x 7 = y 7
    apply mul_left_cancel₀ (by norm_num : (1:F) ≠ 0)
    rw [coord7,coord7,eq]
theorem square (x : V F) : (4:F) * (L x)^2 = ((4 : F) * (minor (M x) 0 1 0 3)) + ((-2 : F) * (minor (M x) 0 1 0 4)) + ((-2 : F) * (minor (M x) 0 2 1 3)) + (minor (M x) 0 2 1 4) + ((-2 : F) * (minor (M x) 0 2 2 3)) + (minor (M x) 0 2 2 4) + ((-2 : F) * (minor (M x) 0 3 0 3)) + (-(minor (M x) 0 3 1 3)) + ((4 : F) * (minor (M x) 0 3 3 4)) + (minor (M x) 2 3 1 3) + (-(minor (M x) 2 3 2 3)) + ((2 : F) * (minor (M x) 3 4 2 3)) + ((-2 : F) * (minor (M x) 3 4 3 4)) := by
  change (4:F) * ((x 3) + (-(x 4)))^2 = ((4 : F) * (((x 0)) * ((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) * ((0 : F)))) + ((-2 : F) * (((x 0)) * ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) * ((0 : F)))) + ((-2 : F) * (((-(x 7))) * ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 6)) + (-(x 7))) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) * ((-(x 6)) + (x 7)))) + (((-(x 7))) * ((x 0) + (x 2) + (x 3) + (-(x 4)) + (-(x 6))) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) * ((-(x 6)) + (x 7))) + ((-2 : F) * (((0 : F)) * ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 6)) + (-(x 7))) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) * (((2 : F) * (x 2)) + (-(x 6))))) + (((0 : F)) * ((x 0) + (x 2) + (x 3) + (-(x 4)) + (-(x 6))) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) * (((2 : F) * (x 2)) + (-(x 6)))) + ((-2 : F) * (((x 0)) * ((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) * ((0 : F)))) + (-(((-(x 7))) * ((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) * ((0 : F)))) + ((4 : F) * (((-(x 0)) + (-(x 2)) + (-(x 3)) + (-(x 4)) + (x 6) + (x 7)) * ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) * ((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)))) + (((-(x 6)) + (x 7)) * ((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)) - ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 6)) + (-(x 7))) * ((0 : F))) + (-((((2 : F) * (x 2)) + (-(x 6))) * ((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)) - ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 6)) + (-(x 7))) * ((0 : F)))) + ((2 : F) * (((0 : F)) * ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 6)) + (-(x 7))) - ((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)) * ((x 5) + (-(x 6))))) + ((-2 : F) * (((-(x 0)) + (-(x 2)) + (x 3) + (-(x 4)) + (x 6)) * ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 5)) + (-(x 6))) - ((-(x 0)) + (-(x 2)) + (-(x 3)) + (x 4) + (x 6)) * ((x 0) + (x 2) + (x 3) + (x 4) + (-(x 6)) + (-(x 7)))))
  ring
theorem obstruction : ¬ ∃ (A : V F →ₗ[F] V F) (B : V F →ₗ[F] W F),
    M = B.comp A ∧ ∀ i, simple (B ((Pi.basisFun F (Fin 8)) i)) := by
  apply no_factorization M injective_M L
  · intro eq
    have v := LinearMap.congr_fun eq (![0, 0, 0, 1, 0, 0, 0, 0] : V F)
    change (((1 : F)) + (-((0 : F)))) = 0 at v
    norm_num at v
  · intro x h
    have z := square x
    simp only [simple_minor h, mul_zero, neg_zero, add_zero] at z
    have nz : (4:F) ≠ 0 := by norm_num
    exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left nz)
theorem no_eight_products : ¬ UsesEight (M (F:=F)) := fun h => obstruction (factor_of_eight h)
#print axioms no_eight_products
end C40598_1

end NineTermObstructions
