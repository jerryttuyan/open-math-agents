import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponent bound for a divisor of a power plus one represented by an affine
function of a power of the same base. The application to ordinary-prime ancestor
paths uses only positive even edge multipliers. -/

namespace OMA.SourceCharge

/-- A divisor of `z ^ e + 1` cannot lie just below an `A`-multiple of `z ^ j`
with `j > e / 2`, when the positive deficit is smaller than `A`. -/
theorem twice_charge_le_exponent {z e j r A B : ℕ}
    (hz : 3 ≤ z) (hB : 0 < B) (hBA : B < A)
    (hrep : r + B = A * z ^ j) (hdiv : r ∣ z ^ e + 1)
    (hje : j ≤ e) : 2 * j ≤ e := by
  by_contra hbad
  let t := e - j
  have het : e = j + t := by dsimp [t]; omega
  have htj : t + 1 ≤ j := by dsimp [t]; omega
  have hA : 0 < A := by omega
  have hx : 1 ≤ z ^ t := Nat.one_le_pow _ _ (by omega)
  have hpow : 3 * z ^ t ≤ z ^ j := by
    have H := Nat.pow_le_pow_right (by omega : 0 < z) htj
    rw [pow_succ] at H
    nlinarith
  have hsmall : A + B * z ^ t < r := by
    have H := Nat.mul_le_mul_left A hpow
    have I := Nat.mul_lt_mul_of_pos_right hBA (show 0 < z ^ t by omega)
    have J := Nat.mul_le_mul_left A hx
    nlinarith
  have hsum : r ∣ r * z ^ t + (A + B * z ^ t) := by
    have H : r ∣ A * (z ^ e + 1) := dvd_mul_of_dvd_right hdiv A
    have E : A * (z ^ e + 1) = r * z ^ t + (A + B * z ^ t) := by
      rw [het, pow_add]
      nlinarith [congrArg (fun x : ℕ => x * z ^ t) hrep]
    rwa [E] at H
  have hd : r ∣ A + B * z ^ t := (Nat.dvd_add_iff_right (dvd_mul_right r _)).mpr hsum
  have hpos : 0 < A + B * z ^ t := by omega
  have H := Nat.le_of_dvd hpos hd
  omega

/-- Passing through one ordinary ancestor preserves the affine representation
`r = alpha * p - beta` with a deficit below `alpha`. -/
theorem ancestor_step {p r s alpha beta m : ℕ}
    (hb : beta < alpha)
    (hr : r + beta = alpha * p) (hm : 2 ≤ m)
    (hs : s + 1 = m * r) :
    s + (m * beta + 1) = (m * alpha) * p ∧
      m * beta + 1 < m * alpha := by
  constructor
  · nlinarith [congrArg (fun x : ℕ => m * x) hr]
  · have H := Nat.mul_le_mul_left m (show beta + 1 ≤ alpha by omega)
    nlinarith

/-- The source exponent bound applied to an ordinary descendant with an affine
ancestor representation and an even multiplier in its successor. -/
theorem descendant_twice_charge_le_exponent {z e j p r alpha beta D : ℕ}
    (hz : 3 ≤ z) (ha : 0 < alpha) (hb : beta < alpha)
    (hr : r + beta = alpha * p) (hD : 2 ≤ D)
    (hp : p + 1 = D * z ^ j) (hdiv : r ∣ z ^ e + 1)
    (hje : j ≤ e) : 2 * j ≤ e := by
  apply twice_charge_le_exponent (z := z) (e := e) (j := j) (r := r)
    (B := alpha + beta) (A := alpha * D) hz
  · omega
  · have H := Nat.mul_le_mul_left alpha hD
    nlinarith
  · nlinarith [congrArg (fun x : ℕ => alpha * x) hp]
  · exact hdiv
  · exact hje

end OMA.SourceCharge

#print axioms OMA.SourceCharge.twice_charge_le_exponent
#print axioms OMA.SourceCharge.ancestor_step
#print axioms OMA.SourceCharge.descendant_twice_charge_le_exponent
