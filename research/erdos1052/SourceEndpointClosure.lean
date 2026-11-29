import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/-!
Compulsory seed-factor exclusion in the repeated-41 branch.
The modular-power implementation/proof is adapted from aroth01's accepted
open-math-agents PR #45154, as used in OMA.SourcePath.LucasCertificate.
The odd-half divisor lemma is adapted from the public odd-index reduction.
-/

namespace OMA.SourceIndex

open Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by rw [pow_succ] at h; omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zmod_pow_eq (p f b e : ℕ) (he : e < 256 ^ f) :
    (b : ZMod p) ^ e = (powMod p f b e : ZMod p) := by
  rw [powMod_eq p f b e he]
  simp

theorem forbidden_prime : Nat.Prime 9660557 := by norm_num

theorem forced_factor : 9660557 ∣ (4 : ℕ) ^ 142067 + 1 := by
  have hmod : (4 : ℕ) ^ 142067 % 9660557 = 9660556 := by
    rw [← powMod_eq 9660557 3 4 142067 (by decide)]
    decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hmod]

theorem odd_half_divisor {m d : ℕ} (hm : m % 4 = 2) (hd : d ∣ m / 2) :
    4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

theorem prime_mem_of_dvd_product {q : ℕ} (hq : q.Prime) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → q ∣ ∏ p ∈ P, p → q ∈ P := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ hd
    simp only [Finset.prod_empty] at hd
    exact False.elim (hq.not_dvd_one hd)
  | @insert r P hr ih =>
    intro hP hd
    rw [Finset.prod_insert hr] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have he := (Nat.prime_dvd_prime_iff_eq hq (hP r (Finset.mem_insert_self _ _))).mp hd
      exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (ih (fun p hp => hP p (Finset.mem_insert_of_mem hp)) hd)

/-- A new prime congruent to two modulo three in the binary seed would give
a second supplier of three alongside the simple prime five. -/
theorem bad_seed_factor_impossible {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq41 : q ≠ 41)
    (hq3 : q % 3 = 2) (hd : q ∣ 2 ^ m + 1) : False := by
  have hleft : q ∣ (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  rw [E] at hleft
  have hprod : q ∣ ∏ p ∈ P, p := by
    rcases hq.dvd_mul.mp hleft with ht | ht
    · rcases hq.dvd_mul.mp ht with htwo | h41
      · have := hq.dvd_of_dvd_pow htwo
        exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this))
      · have := hq.dvd_of_dvd_pow h41
        exact False.elim (hq41 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp this))
    · exact ht
  have hqP := prime_mem_of_dvd_product hq P hP hprod
  have hpair : ({q, 5} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hqP h5
  have hpairprod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p + 1) hpair
  rw [Finset.prod_pair hq5] at hpairprod
  have h9 : 9 ∣ ∏ p ∈ P, (p + 1) :=
    (show 3 * 3 ∣ (q + 1) * (5 + 1) from
      mul_dvd_mul (by omega : 3 ∣ q + 1) (by decide)).trans hpairprod
  have h9left : 9 ∣ (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) :=
    dvd_mul_of_dvd_right h9 _
  rw [E] at h9left
  have hnot : ¬ 3 ∣ 2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P.erase 3, p := by
    intro hd3
    have hp3 : Nat.Prime 3 := by norm_num
    rcases hp3.dvd_mul.mp hd3 with ht | ht
    · rcases hp3.dvd_mul.mp ht with htwo | h41
      · exact (by decide : ¬ 3 ∣ 2) (hp3.dvd_of_dvd_pow htwo)
      · exact (by decide : ¬ 3 ∣ 41) (hp3.dvd_of_dvd_pow h41)
    · have hm := prime_mem_of_dvd_product hp3 (P.erase 3)
        (fun p hp => hP p (Finset.mem_of_mem_erase hp)) ht
      exact (Finset.mem_erase.mp hm).1 rfl
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) h3] at h9left
  have hreorder : 2 ^ (m + 1) * 41 ^ e * (3 * ∏ p ∈ P.erase 3, p) =
      3 * (2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P.erase 3, p) := by ac_rfl
  rw [hreorder] at h9left
  exact hnot ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h9left)

theorem exclude_142067 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) : ¬ 142067 ∣ m / 2 := by
  intro hd
  exact bad_seed_factor_impossible hP h3 h5 E forbidden_prime
    (by decide) (by decide) (by decide) (by decide)
    (forced_factor.trans (odd_half_divisor hm hd))

end OMA.SourceIndex


namespace OMA.SourceIndex

lemma endpoint_odd_index_dvd_order :
    142067 ∣ orderOf (2 : ZMod 24013165221904381) := by
  have hp : Nat.Prime 142067 := by norm_num
  have hperiod : (2 : ZMod 24013165221904381) ^ (142067 * 11268469676) = 1 := by
    rw [show (2 : ZMod 24013165221904381) ^ (142067 * 11268469676) =
        (powMod 24013165221904381 7 2 (142067 * 11268469676) : ZMod 24013165221904381) by
      simpa only [Nat.cast_ofNat] using
        zmod_pow_eq 24013165221904381 7 2 (142067 * 11268469676) (by decide)]
    rw [show powMod 24013165221904381 7 2 (142067 * 11268469676) = 1 by decide +kernel]
    norm_num
  have hn : (2 : ZMod 24013165221904381) ^ 11268469676 ≠ 1 := by
    rw [show (2 : ZMod 24013165221904381) ^ 11268469676 =
        (powMod 24013165221904381 7 2 11268469676 : ZMod 24013165221904381) by
      simpa only [Nat.cast_ofNat] using
        zmod_pow_eq 24013165221904381 7 2 11268469676 (by decide)]
    rw [show powMod 24013165221904381 7 2 11268469676 = 23670778689680833 by decide +kernel]
    decide +kernel
  by_contra h
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm
  have hd := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hperiod)
  exact hn (orderOf_dvd_iff_pow_eq_one.mp hd)

/-- The previously exhibited endpoint cannot actually be a binary supplier
in a complete repeated-41 balance, at any admissible binary exponent. -/
theorem old_endpoint_not_binary {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) : ¬ 24013165221904381 ∣ 2 ^ m + 1 := by
  intro hd
  have hz0 : (2 : ZMod 24013165221904381) ^ m + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 24013165221904381).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hz : (2 : ZMod 24013165221904381) ^ m = -1 := eq_neg_of_add_eq_zero_left hz0
  have hz2 : (2 : ZMod 24013165221904381) ^ (m * 2) = 1 := by
    rw [pow_mul, hz]
    norm_num
  have hp : Nat.Prime 142067 := by norm_num
  have hnot : ¬142067 ∣ 2 := by norm_num
  have hord : 142067 ∣ m * 2 :=
    endpoint_odd_index_dvd_order.trans (orderOf_dvd_of_pow_eq_one hz2)
  have hd : 142067 ∣ m := (hp.dvd_mul.mp hord).resolve_right hnot
  have heven : m = 2 * (m / 2) := by omega
  rw [heven] at hd
  exact exclude_142067 hP h3 h5 E hm ((hp.dvd_mul.mp hd).resolve_left hnot)

theorem old_endpoint_not_repeated {e : ℕ} (he : 4 ∣ e) :
    ¬ 24013165221904381 ∣ 41 ^ e + 1 := by
  intro hd
  have hz0 : (41 : ZMod 24013165221904381) ^ e + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (41 ^ e + 1) 24013165221904381).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hz : (41 : ZMod 24013165221904381) ^ e = -1 := eq_neg_of_add_eq_zero_left hz0
  have hperiod : (41 : ZMod 24013165221904381) ^ (4 * 6003291305476095) = 1 := by
    rw [show (41 : ZMod 24013165221904381) ^ (4 * 6003291305476095) =
        (powMod 24013165221904381 7 41 (4 * 6003291305476095) : ZMod 24013165221904381) by
      simpa only [Nat.cast_ofNat] using
        zmod_pow_eq 24013165221904381 7 41 (4 * 6003291305476095) (by decide)]
    rw [show powMod 24013165221904381 7 41 (4 * 6003291305476095) = 1 by decide +kernel]
    norm_num
  obtain ⟨u, hu⟩ := he
  have h1 : (41 : ZMod 24013165221904381) ^ (e * 6003291305476095) = 1 := by
    rw [hu, show 4 * u * 6003291305476095 = (4 * 6003291305476095) * u by omega,
      pow_mul, hperiod, one_pow]
  have hn : (41 : ZMod 24013165221904381) ^ (e * 6003291305476095) = -1 := by
    rw [pow_mul, hz]
    exact (show Odd (6003291305476095 : ℕ) from ⟨3001645652738047, by norm_num⟩).neg_one_pow
  exact (by decide : (1 : ZMod 24013165221904381) ≠ -1) (h1.symm.trans hn)

theorem old_family_impossible (t : ℕ) {e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∈ P) (h5 : 5 ∈ P) :
    (2 ^ (800438840730146 * 142067 ^ (2 * t)) + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) ≠
      2 ^ (800438840730146 * 142067 ^ (2 * t) + 1) * 41 ^ e * ∏ p ∈ P, p := by
  intro E
  have ht : (142067 ^ (2 * t) : ℕ) % 4 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hm : (800438840730146 * 142067 ^ (2 * t)) % 4 = 2 := by
    rw [Nat.mul_mod, ht]
  apply exclude_142067 hP h3 h5 E hm
  refine ⟨2817117419 * 142067 ^ (2 * t), ?_⟩
  rw [show 800438840730146 = 2 * (142067 * 2817117419) by norm_num,
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_assoc]

end OMA.SourceIndex
