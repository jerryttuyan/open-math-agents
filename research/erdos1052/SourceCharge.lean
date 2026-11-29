import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponent bound for a divisor of a power plus one represented by an affine
function of a power of the same base. The application to ordinary-prime ancestor
paths uses only positive even edge multipliers. -/

namespace OMA.SourceCharge

/-- The exponent in the affine representation is at most the source exponent.
This is a size consequence of divisibility, with no valuation-balance premise. -/
theorem charge_le_source_exponent {z e j r A B : ℕ}
    (hz : 3 ≤ z) (hBA : B < A)
    (hrep : r + B = A * z ^ j) (hdiv : r ∣ z ^ e + 1) : j ≤ e := by
  by_contra H
  have hj : e + 1 ≤ j := by omega
  have hA : 1 ≤ A := by omega
  have hx : 1 ≤ z ^ j := Nat.one_le_pow _ _ (by omega)
  have hy : 1 ≤ z ^ e := Nat.one_le_pow _ _ (by omega)
  have hr : z ^ j ≤ r := by
    have H := Nat.mul_le_mul_right (z ^ j - 1) hA
    have E : z ^ j - 1 + 1 = z ^ j := by omega
    nlinarith
  have hp : 3 * z ^ e ≤ z ^ j := by
    have H := Nat.pow_le_pow_right (by omega : 0 < z) hj
    rw [pow_succ] at H
    nlinarith
  have hd := Nat.le_of_dvd (by omega : 0 < z ^ e + 1) hdiv
  omega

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

/-- The half-exponent equality is impossible for an odd divisor when the base
power is `1` modulo `4` and its affine coefficient is even. -/
theorem no_square_source_affine {x r A B : ℕ}
    (hx : 3 ≤ x) (hx4 : x % 4 = 1) (hA2 : A % 2 = 0)
    (hr2 : r % 2 = 1) (hBA : B < A)
    (hrep : r + B = A * x) (hdiv : r ∣ x ^ 2 + 1) : False := by
  obtain ⟨T, hT⟩ := hdiv
  have hTpos : 0 < T := by
    by_contra H
    have ht : T = 0 := by omega
    simp only [ht, mul_zero] at hT
    omega
  have hmain : x ^ 2 + 1 + B * T = A * x * T := by
    nlinarith [congrArg (fun v : ℕ => v * T) hrep]
  have hdx : x ∣ B * T + 1 := by
    have hxx : x ∣ x ^ 2 := ⟨x, by ring⟩
    have H : x ∣ x ^ 2 + (B * T + 1) := by
      have E : x ^ 2 + (B * T + 1) = x * (A * T) := by nlinarith
      rw [E]
      exact dvd_mul_right x _
    exact (Nat.dvd_add_iff_right hxx).mpr H
  obtain ⟨k, hk⟩ := hdx
  have hkeq : A * T = x + k := by
    have E : x * (A * T) = x * (x + k) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) E
  have hkpos : 0 < k := by
    by_contra H
    have hz : k = 0 := by omega
    simp only [hz, mul_zero] at hk
    omega
  have hlt := Nat.mul_lt_mul_of_pos_right hBA hTpos
  have hkone : k = 1 := by
    by_contra H
    have hk2 : 2 ≤ k := by omega
    have H := Nat.mul_le_mul_left (x - 1) hk2
    have hxsub : x - 1 + 1 = x := by omega
    nlinarith
  subst k
  have hgap : T * (A - B) = 2 := by
    have H : A - B + B = A := Nat.sub_add_cancel (by omega)
    nlinarith
  have ht_le : T ≤ 2 := by
    have H := Nat.mul_le_mul_left T (show 1 ≤ A - B by omega)
    omega
  have hx2 : x % 2 = 1 := by omega
  have ht2 : T % 2 = 0 := by
    have H := congrArg (fun v : ℕ => v % 2) hT
    simp only [Nat.add_mod, Nat.pow_mod, hx2, one_pow, Nat.mul_mod, hr2,
      one_mul, Nat.one_mod, Nat.reduceAdd, Nat.mod_self] at H
    omega
  have ht : T = 2 := by omega
  subst T
  omega

/-- For an odd source divisor and an even coefficient, a base congruent to `1`
modulo `4` strengthens the non-strict half-exponent bound to a strict bound. -/
theorem twice_charge_lt_exponent {z e j r A B : ℕ}
    (hz : 3 ≤ z) (hz4 : z % 4 = 1) (he : 0 < e)
    (hr2 : r % 2 = 1) (hA2 : A % 2 = 0)
    (hB : 0 < B) (hBA : B < A)
    (hrep : r + B = A * z ^ j) (hdiv : r ∣ z ^ e + 1) : 2 * j < e := by
  have hje := charge_le_source_exponent hz hBA hrep hdiv
  have H := twice_charge_le_exponent hz hB hBA hrep hdiv hje
  rcases lt_or_eq_of_le H with H | H
  · exact H
  exfalso
  have hj : 1 ≤ j := by omega
  have hx : 3 ≤ z ^ j := by
    have H := Nat.pow_le_pow_right (by omega : 0 < z) hj
    exact hz.trans (by simpa only [pow_one] using H)
  have hx4 : z ^ j % 4 = 1 := by rw [Nat.pow_mod, hz4, one_pow]; decide
  have hexp : z ^ e = (z ^ j) ^ 2 := by rw [← H, Nat.mul_comm 2 j, pow_mul]
  apply no_square_source_affine hx hx4 hA2 hr2 hBA hrep
  rwa [hexp] at hdiv

/-- Strict bound for a descendant of an odd source root when the base is `1`
modulo `4` and the descendant's successor has an even complementary factor. -/
theorem descendant_twice_charge_lt_exponent {z e j p r alpha beta D : ℕ}
    (hz : 3 ≤ z) (hz4 : z % 4 = 1) (he : 0 < e)
    (hr2 : r % 2 = 1) (ha : 0 < alpha) (hb : beta < alpha)
    (hr : r + beta = alpha * p) (hD : 2 ≤ D) (hD2 : D % 2 = 0)
    (hp : p + 1 = D * z ^ j) (hdiv : r ∣ z ^ e + 1) : 2 * j < e := by
  apply twice_charge_lt_exponent (z := z) (e := e) (j := j) (r := r)
    (B := alpha + beta) (A := alpha * D) hz hz4 he hr2
  · rw [Nat.mul_mod, hD2]
    simp
  · omega
  · have H := Nat.mul_le_mul_left alpha hD
    nlinarith
  · nlinarith [congrArg (fun x : ℕ => alpha * x) hp]
  · exact hdiv

end OMA.SourceCharge

#print axioms OMA.SourceCharge.twice_charge_le_exponent
#print axioms OMA.SourceCharge.charge_le_source_exponent
#print axioms OMA.SourceCharge.ancestor_step
#print axioms OMA.SourceCharge.descendant_twice_charge_le_exponent
#print axioms OMA.SourceCharge.no_square_source_affine
#print axioms OMA.SourceCharge.twice_charge_lt_exponent
#print axioms OMA.SourceCharge.descendant_twice_charge_lt_exponent
