import Mathlib.Tactic.Ring
namespace RationalExchange3060
variable {F : Type*} [CommRing F]
variable (a b : Fin 9 → F)
def p0 : F := ((2)*(a 0) + (-2)*(a 2) + (2)*(a 6) + (-2)*(a 8)) * ((2)*(b 6) + (2)*(b 8))
def p1 : F := ((-2)*(a 3) + (-2)*(a 4) + (2)*(a 5)) * ((2)*(b 6))
def p2 : F := (a 3) * ((8)*(b 0) + (-8)*(b 1) + (-8)*(b 3) + (8)*(b 4) + (-8)*(b 7))
def p3 : F := ((-2)*(a 6) + (-2)*(a 7) + (2)*(a 8)) * ((2)*(b 5))
def p4 : F := ((2)*(a 1) + (2)*(a 7)) * (b 3 + b 5)
def p5 : F := ((2)*(a 1) + (-2)*(a 7)) * ((-2)*(b 0) + (2)*(b 3))
def p6 : F := ((-2)*(a 0) + (-2)*(a 6)) * ((-2)*(b 0) + (-2)*(b 2) + (-2)*(b 6) + (-2)*(b 8))
def p7 : F := ((-2)*(a 0) + (-2)*(a 1) + (2)*(a 2) + (-2)*(a 3) + (-2)*(a 4) + (2)*(a 5)) * ((2)*(b 5))
def p8 : F := ((2)*(a 1) + (2)*(a 4) + (-2)*(a 7)) * ((2)*(b 4))
def p9 : F := ((2)*(a 6) + (-2)*(a 8)) * ((-2)*(b 2) + (2)*(b 5))
def p10 : F := ((-2)*(a 8)) * ((2)*(b 2) + (2)*(b 8))
def p11 : F := ((-2)*(a 3) + (2)*(a 5)) * ((-2)*(b 7))
def p12 : F := ((2)*(a 3) + (2)*(a 4)) * ((2)*(b 3) + (-2)*(b 4) + (2)*(b 6))
def p13 : F := ((-2)*(a 2) + (-2)*(a 5) + (2)*(a 8)) * ((2)*(b 5) + (2)*(b 7) + (2)*(b 8))
def p14 : F := ((2)*(a 0) + (2)*(a 3) + (-2)*(a 6)) * ((-2)*(b 1) + (-2)*(b 2) + (2)*(b 5))
def p15 : F := ((2)*(a 0) + (-2)*(a 2) + a 3 + (-1)*(a 5)) * ((-2)*(b 7))
def p16 : F := ((-2)*(a 2) + (2)*(a 3) + (2)*(a 4) + (-2)*(a 5)) * ((2)*(b 5) + (-2)*(b 6))
def p17 : F := ((2)*(a 0) + (2)*(a 6) + (-2)*(a 8)) * ((-2)*(b 2) + (2)*(b 5) + (-2)*(b 6) + (-2)*(b 8))
def p18 : F := ((2)*(a 1) + (-2)*(a 3) + (-2)*(a 7)) * ((-2)*(b 0) + (2)*(b 3) + (-2)*(b 4))
def p19 : F := ((2)*(a 0) + (2)*(a 3) + (-2)*(a 8)) * ((2)*(b 2) + (-2)*(b 5) + (-2)*(b 7))
def p20 : F := ((2)*(a 0) + a 1 + (-1)*(a 7)) * ((2)*(b 0) + (2)*(b 5))
def p21 : F := ((-2)*(a 1) + (4)*(a 3)) * ((-2)*(b 0) + (2)*(b 1) + (4)*(b 3) + (-4)*(b 4) + (2)*(b 5) + (2)*(b 7))
def p22 : F := ((-2)*(a 0) + (-1)*(a 1) + (-2)*(a 3)) * ((-2)*(b 0) + (2)*(b 1) + (-2)*(b 5) + (2)*(b 7))
theorem entry0 : (-2)*(p1 a b) + (2)*(p4 a b) + p5 a b + (2)*(p7 a b) + (2)*(p16 a b) + (2)*(p20 a b) = 8*(a 0 * b 0 + a 1 * b 3 + a 2 * b 6) := by
  unfold p1 p4 p5 p7 p16 p20
  ring
#print axioms entry0
theorem entry1 : (2)*(p1 a b) + (-2)*(p5 a b) + (2)*(p8 a b) + (2)*(p12 a b) + (2)*(p18 a b) = 8*(a 3 * b 0 + a 4 * b 3 + a 5 * b 6) := by
  unfold p1 p5 p8 p12 p18
  ring
#print axioms entry1
theorem entry2 : (2)*(p3 a b) + (2)*(p4 a b) + (-1)*(p5 a b) + (2)*(p6 a b) + (2)*(p10 a b) + (2)*(p17 a b) + (-2)*(p20 a b) = 8*(a 6 * b 0 + a 7 * b 3 + a 8 * b 6) := by
  unfold p3 p4 p5 p6 p10 p17 p20
  ring
#print axioms entry2
theorem entry3 : (2)*(p2 a b) + (2)*(p4 a b) + p5 a b + p11 a b + (2)*(p15 a b) + (2)*(p20 a b) + p21 a b + (-2)*(p22 a b) = 8*(a 0 * b 1 + a 1 * b 4 + a 2 * b 7) := by
  unfold p2 p4 p5 p11 p15 p20 p21 p22
  ring
#print axioms entry3
theorem entry4 : (-1)*(p2 a b) + (-2)*(p5 a b) + (2)*(p8 a b) + (-2)*(p11 a b) + (2)*(p18 a b) = 8*(a 3 * b 1 + a 4 * b 4 + a 5 * b 7) := by
  unfold p2 p5 p8 p11 p18
  ring
#print axioms entry4
theorem entry5 : p2 a b + (2)*(p4 a b) + (-1)*(p5 a b) + (2)*(p9 a b) + (2)*(p14 a b) + (2)*(p18 a b) + (2)*(p19 a b) + (2)*(p20 a b) + p21 a b + (-2)*(p22 a b) = 8*(a 6 * b 1 + a 7 * b 4 + a 8 * b 7) := by
  unfold p2 p4 p5 p9 p14 p18 p19 p20 p21 p22
  ring
#print axioms entry5
theorem entry6 : (-2)*(p0 a b) + (2)*(p1 a b) + (-2)*(p7 a b) + (2)*(p9 a b) + (-2)*(p16 a b) + (-2)*(p17 a b) = 8*(a 0 * b 2 + a 1 * b 5 + a 2 * b 8) := by
  unfold p0 p1 p7 p9 p16 p17
  ring
#print axioms entry6
theorem entry7 : (2)*(p0 a b) + (-2)*(p1 a b) + (-2)*(p9 a b) + (-2)*(p10 a b) + p11 a b + (-2)*(p13 a b) + (-2)*(p15 a b) + (2)*(p16 a b) + (2)*(p17 a b) + (2)*(p19 a b) = 8*(a 3 * b 2 + a 4 * b 5 + a 5 * b 8) := by
  unfold p0 p1 p9 p10 p11 p13 p15 p16 p17 p19
  ring
#print axioms entry7
theorem entry8 : (-2)*(p3 a b) + (-2)*(p9 a b) + (-2)*(p10 a b) = 8*(a 6 * b 2 + a 7 * b 5 + a 8 * b 8) := by
  unfold p3 p9 p10
  ring
#print axioms entry8
end RationalExchange3060
