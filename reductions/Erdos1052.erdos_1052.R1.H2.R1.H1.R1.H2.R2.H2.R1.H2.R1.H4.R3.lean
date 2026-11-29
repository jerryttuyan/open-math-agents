import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H4.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H4
-- Credit: @jerryttuyan


/-!
Under the exact prime-53 hypothesis, levels 21, 22, 29, 34, 45, 55, 57, 64, 68,
and 78 of the 2-adic valuation of the exponent of 53 are impossible.
Each modular certificate supplies a prime 2 modulo 3, and 5 is independently
reachable from 2^a+1. Their successor factors give two contributions to 3.
The uniform bound on the exponent of 2 in n remains open.
-/

namespace OMA.Local53
open scoped BigOperators

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cast_pow_zero53 (p b : ℕ) : (b : ZMod p) ^ (0 : ℕ) = ((1 : ℕ) : ZMod p) := by simp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cast_pow_bit53 {p b k r s v : ℕ} (h : (b : ZMod p)^k = (r : ℕ))
    (hr : (r*r*b^v)%p = s%p) : (b : ZMod p)^(2*k+v) = (s : ℕ) := by
  rw [pow_add, mul_comm 2 k, pow_mul, h, pow_two]
  norm_cast
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hr

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cast_neg53 {p r : ℕ} (h : (r+1)%p = 0) : (r : ZMod p) = -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  exact_mod_cast (ZMod.natCast_eq_natCast_iff' (r+1) 0 p).mpr (by simpa using h)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cast_ne_one53 {p r : ℕ} (h : r%p ≠ 1%p) : (r : ZMod p) ≠ 1 := by
  intro he
  apply h
  exact (ZMod.natCast_eq_natCast_iff' r 1 p).mp (by simpa using he)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cast_pow_fold53 {p b : ℕ} (bits : List ℕ) {k r : ℕ}
    (h : (b : ZMod p)^k = (r : ℕ)) :
    (b : ZMod p)^(bits.foldl (fun n v => 2*n+v) k) =
      ((bits.foldl (fun x v => (x*x*b^v)%p) r : ℕ) : ZMod p) := by
  induction bits generalizing k r with
  | nil => simpa using h
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (cast_pow_bit53 h (by rw [Nat.mod_mod]))


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_534639542273_53_2097152 : (53 : ZMod 534639542273)^2097152 = (534639542272 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 534639542273 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 2097152 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%534639542273) 1 = 534639542272 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 534639542273)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 534639542273)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_534639542273_3_534639542272 : (3 : ZMod 534639542273)^534639542272 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 534639542273 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 534639542272 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%534639542273) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 534639542273)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 534639542273)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_534639542273_3_267319771136 : (3 : ZMod 534639542273)^267319771136 = (534639542272 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 534639542273 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 267319771136 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%534639542273) 1 = 534639542272 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 534639542273)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 534639542273)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_534639542273_3_48603594752 : (3 : ZMod 534639542273)^48603594752 = (131324922026 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 534639542273 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 48603594752 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%534639542273) 1 = 131324922026 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 534639542273)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 534639542273)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_534639542273_3_184549376 : (3 : ZMod 534639542273)^184549376 = (14321993341 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 534639542273 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 184549376 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%534639542273) 1 = 14321993341 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 534639542273)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 534639542273)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_534639542273 : Nat.Prime 534639542273 := by
  refine lucas_primality 534639542273 3 (by simpa using pwr_534639542273_3_534639542272) ?_
  intro q hq hd
  change q ∣ ((2^24) * ((11^1) * ((2897^1)))) at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with hd | hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (534639542273 - 1 : ℕ) / 2 = 267319771136 by decide, pwr_534639542273_3_267319771136]
    exact cast_ne_one53 (r := 534639542272) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (534639542273 - 1 : ℕ) / 11 = 48603594752 by decide, pwr_534639542273_3_48603594752]
    exact cast_ne_one53 (r := 131324922026) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2897)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (534639542273 - 1 : ℕ) / 2897 = 184549376 by decide, pwr_534639542273_3_184549376]
    exact cast_ne_one53 (r := 14321993341) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_534639542273 : (53 : ZMod 534639542273) ^ (2^21 : ℕ) = -1 :=
  (pwr_534639542273_53_2097152).trans (cast_neg53 (by decide +kernel))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_469762049_53_4194304 : (53 : ZMod 469762049)^4194304 = (469762048 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 469762049 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 4194304 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%469762049) 1 = 469762048 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 469762049)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 469762049)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_469762049_3_469762048 : (3 : ZMod 469762049)^469762048 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 469762049 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 469762048 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%469762049) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 469762049)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 469762049)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_469762049_3_234881024 : (3 : ZMod 469762049)^234881024 = (469762048 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 469762049 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 234881024 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%469762049) 1 = 469762048 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 469762049)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 469762049)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_469762049_3_67108864 : (3 : ZMod 469762049)^67108864 = (132422475 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 469762049 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 67108864 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%469762049) 1 = 132422475 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 469762049)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 469762049)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_469762049 : Nat.Prime 469762049 := by
  refine lucas_primality 469762049 3 (by simpa using pwr_469762049_3_469762048) ?_
  intro q hq hd
  change q ∣ ((2^26) * ((7^1))) at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (469762049 - 1 : ℕ) / 2 = 234881024 by decide, pwr_469762049_3_234881024]
    exact cast_ne_one53 (r := 469762048) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (469762049 - 1 : ℕ) / 7 = 67108864 by decide, pwr_469762049_3_67108864]
    exact cast_ne_one53 (r := 132422475) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_469762049 : (53 : ZMod 469762049) ^ (2^22 : ℕ) = -1 :=
  (pwr_469762049_53_4194304).trans (cast_neg53 (by decide +kernel))


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma five_div_binary {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hea : a = 4 * (a / 4) + 2 := by omega
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hea, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow]
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma forbidden_root {a e d w p : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hd : 0 < d) (hw : Odd w) (he : e = d * w)
    (pP : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (p5 : p ≠ 5)
    (pr : p ∣ 1 + 53 ^ d) (h9 : 3 * 3 ∣ (p + 1) * (5 + 1)) : False := by
  have hm : ∀ x ∈ ({p, 5} : Finset ℕ), ∃ r : ℕ,
      r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (5 * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · subst x
      exact ⟨p,pP,p2,pz,dvd_mul_of_dvd_right pr _,Relation.ReflTransGen.refl⟩
    · subst x
      exact ⟨5, by decide, by decide, by decide, dvd_mul_right 5 _, Relation.ReflTransGen.refl⟩
  have hn := (H d w hd hw he).2 5 (five_div_binary ha) {p,5} hm 3
    (by decide) (by decide) (by decide)
  apply hn
  simpa [Finset.prod_insert, p5] using dvd_mul_of_dvd_right h9 (5 * (1 + 53 ^ d))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma dvd_root {p t : ℕ} (h : (53 : ZMod p) ^ (2 ^ t : ℕ) = -1) :
    p ∣ 1 + 53 ^ (2 ^ t : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h]
  simp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_21 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 21 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_534639542273 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 21) residues_534639542273

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_22 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 22 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_469762049 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 22) residues_469762049


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_75161927681_53_536870912 : (53 : ZMod 75161927681)^536870912 = (75161927680 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 75161927681 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 536870912 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%75161927681) 1 = 75161927680 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 75161927681)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 75161927681)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_75161927681_3_75161927680 : (3 : ZMod 75161927681)^75161927680 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 75161927681 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 75161927680 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%75161927681) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 75161927681)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 75161927681)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_75161927681_3_37580963840 : (3 : ZMod 75161927681)^37580963840 = (75161927680 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 75161927681 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 37580963840 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%75161927681) 1 = 75161927680 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 75161927681)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 75161927681)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_75161927681_3_15032385536 : (3 : ZMod 75161927681)^15032385536 = (72486350525 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 75161927681 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 15032385536 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%75161927681) 1 = 72486350525 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 75161927681)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 75161927681)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_75161927681_3_10737418240 : (3 : ZMod 75161927681)^10737418240 = (45715681479 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 75161927681 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 10737418240 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%75161927681) 1 = 45715681479 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 75161927681)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 75161927681)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_75161927681 : Nat.Prime 75161927681 := by
  refine lucas_primality 75161927681 3 (by simpa using pwr_75161927681_3_75161927680) ?_
  intro r hr hd
  change r ∣ (2^31 * (5^1 * 7^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (75161927681 - 1 : ℕ) / 2 = 37580963840 by decide, pwr_75161927681_3_37580963840]
    exact cast_ne_one53 (r := 75161927680) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (75161927681 - 1 : ℕ) / 5 = 15032385536 by decide, pwr_75161927681_3_15032385536]
    exact cast_ne_one53 (r := 72486350525) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (75161927681 - 1 : ℕ) / 7 = 10737418240 by decide, pwr_75161927681_3_10737418240]
    exact cast_ne_one53 (r := 45715681479) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_75161927681 : (53 : ZMod 75161927681) ^ (2^29 : ℕ) = -1 :=
  (pwr_75161927681_53_536870912).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_29 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 29 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_75161927681 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 29) residues_75161927681


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12232066859009_53_17179869184 : (53 : ZMod 12232066859009)^17179869184 = (12232066859008 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12232066859009 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 17179869184 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%12232066859009) 1 = 12232066859008 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 12232066859009)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12232066859009)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12232066859009_3_12232066859008 : (3 : ZMod 12232066859009)^12232066859008 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12232066859009 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 12232066859008 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%12232066859009) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 12232066859009)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12232066859009)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12232066859009_3_6116033429504 : (3 : ZMod 12232066859009)^6116033429504 = (12232066859008 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12232066859009 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 6116033429504 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%12232066859009) 1 = 12232066859008 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 12232066859009)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12232066859009)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12232066859009_3_137438953472 : (3 : ZMod 12232066859009)^137438953472 = (4013725946891 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12232066859009 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 137438953472 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%12232066859009) 1 = 4013725946891 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 12232066859009)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12232066859009)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_12232066859009 : Nat.Prime 12232066859009 := by
  refine lucas_primality 12232066859009 3 (by simpa using pwr_12232066859009_3_12232066859008) ?_
  intro r hr hd
  change r ∣ (2^37 * (89^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (12232066859009 - 1 : ℕ) / 2 = 6116033429504 by decide, pwr_12232066859009_3_6116033429504]
    exact cast_ne_one53 (r := 12232066859008) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 89)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (12232066859009 - 1 : ℕ) / 89 = 137438953472 by decide, pwr_12232066859009_3_137438953472]
    exact cast_ne_one53 (r := 4013725946891) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_12232066859009 : (53 : ZMod 12232066859009) ^ (2^34 : ℕ) = -1 :=
  (pwr_12232066859009_53_17179869184).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_34 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 34 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_12232066859009 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 34) residues_12232066859009


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_50524758319562753_53_35184372088832 : (53 : ZMod 50524758319562753)^35184372088832 = (50524758319562752 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 50524758319562753 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 35184372088832 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%50524758319562753) 1 = 50524758319562752 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 50524758319562753)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 50524758319562753)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_50524758319562753_3_50524758319562752 : (3 : ZMod 50524758319562753)^50524758319562752 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 50524758319562753 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 50524758319562752 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%50524758319562753) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 50524758319562753)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 50524758319562753)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_50524758319562753_3_25262379159781376 : (3 : ZMod 50524758319562753)^25262379159781376 = (50524758319562752 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 50524758319562753 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 25262379159781376 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%50524758319562753) 1 = 50524758319562752 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 50524758319562753)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 50524758319562753)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_50524758319562753_3_140737488355328 : (3 : ZMod 50524758319562753)^140737488355328 = (32446516949430868 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 50524758319562753 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 140737488355328 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%50524758319562753) 1 = 32446516949430868 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 50524758319562753)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 50524758319562753)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_50524758319562753 : Nat.Prime 50524758319562753 := by
  refine lucas_primality 50524758319562753 3 (by simpa using pwr_50524758319562753_3_50524758319562752) ?_
  intro r hr hd
  change r ∣ (2^47 * (359^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (50524758319562753 - 1 : ℕ) / 2 = 25262379159781376 by decide, pwr_50524758319562753_3_25262379159781376]
    exact cast_ne_one53 (r := 50524758319562752) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 359)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (50524758319562753 - 1 : ℕ) / 359 = 140737488355328 by decide, pwr_50524758319562753_3_140737488355328]
    exact cast_ne_one53 (r := 32446516949430868) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_50524758319562753 : (53 : ZMod 50524758319562753) ^ (2^45 : ℕ) = -1 :=
  (pwr_50524758319562753_53_35184372088832).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_45 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 45 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_50524758319562753 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 45) residues_50524758319562753


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_7634646203506540675073_53_36028797018963968 : (53 : ZMod 7634646203506540675073)^36028797018963968 = (7634646203506540675072 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 7634646203506540675073 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 36028797018963968 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%7634646203506540675073) 1 = 7634646203506540675072 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 7634646203506540675073)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 7634646203506540675073)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_7634646203506540675073_5_7634646203506540675072 : (5 : ZMod 7634646203506540675073)^7634646203506540675072 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 7634646203506540675073 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 7634646203506540675072 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%7634646203506540675073) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 7634646203506540675073)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 7634646203506540675073)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_7634646203506540675073_5_3817323101753270337536 : (5 : ZMod 7634646203506540675073)^3817323101753270337536 = (7634646203506540675072 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 7634646203506540675073 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 3817323101753270337536 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%7634646203506540675073) 1 = 7634646203506540675072 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 7634646203506540675073)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 7634646203506540675073)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_7634646203506540675073_5_1090663743358077239296 : (5 : ZMod 7634646203506540675073)^1090663743358077239296 = (3950398848176069213221 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 7634646203506540675073 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 1090663743358077239296 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%7634646203506540675073) 1 = 3950398848176069213221 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 7634646203506540675073)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 7634646203506540675073)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_7634646203506540675073_5_694058745773321879552 : (5 : ZMod 7634646203506540675073)^694058745773321879552 = (6068170324693787521801 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 7634646203506540675073 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 694058745773321879552 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%7634646203506540675073) 1 = 6068170324693787521801 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 7634646203506540675073)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 7634646203506540675073)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_7634646203506540675073_5_177549911709454434304 : (5 : ZMod 7634646203506540675073)^177549911709454434304 = (5513757927435955547188 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 7634646203506540675073 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 177549911709454434304 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%7634646203506540675073) 1 = 5513757927435955547188 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 7634646203506540675073)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 7634646203506540675073)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_7634646203506540675073 : Nat.Prime 7634646203506540675073 := by
  refine lucas_primality 7634646203506540675073 5 (by simpa using pwr_7634646203506540675073_5_7634646203506540675072) ?_
  intro r hr hd
  change r ∣ (2^61 * (7^1 * (11^1 * 43^1))) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd | hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (7634646203506540675073 - 1 : ℕ) / 2 = 3817323101753270337536 by decide, pwr_7634646203506540675073_5_3817323101753270337536]
    exact cast_ne_one53 (r := 7634646203506540675072) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (7634646203506540675073 - 1 : ℕ) / 7 = 1090663743358077239296 by decide, pwr_7634646203506540675073_5_1090663743358077239296]
    exact cast_ne_one53 (r := 3950398848176069213221) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (7634646203506540675073 - 1 : ℕ) / 11 = 694058745773321879552 by decide, pwr_7634646203506540675073_5_694058745773321879552]
    exact cast_ne_one53 (r := 6068170324693787521801) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 43)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (7634646203506540675073 - 1 : ℕ) / 43 = 177549911709454434304 by decide, pwr_7634646203506540675073_5_177549911709454434304]
    exact cast_ne_one53 (r := 5513757927435955547188) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_7634646203506540675073 : (53 : ZMod 7634646203506540675073) ^ (2^55 : ℕ) = -1 :=
  (pwr_7634646203506540675073_53_36028797018963968).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_55 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 55 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_7634646203506540675073 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 55) residues_7634646203506540675073


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_35740566642812256257_53_144115188075855872 : (53 : ZMod 35740566642812256257)^144115188075855872 = (35740566642812256256 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 35740566642812256257 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 144115188075855872 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%35740566642812256257) 1 = 35740566642812256256 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 35740566642812256257)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 35740566642812256257)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_35740566642812256257_3_35740566642812256256 : (3 : ZMod 35740566642812256257)^35740566642812256256 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 35740566642812256257 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 35740566642812256256 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%35740566642812256257) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 35740566642812256257)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 35740566642812256257)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_35740566642812256257_3_17870283321406128128 : (3 : ZMod 35740566642812256257)^17870283321406128128 = (35740566642812256256 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 35740566642812256257 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 17870283321406128128 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%35740566642812256257) 1 = 35740566642812256256 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 35740566642812256257)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 35740566642812256257)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_35740566642812256257_3_1152921504606846976 : (3 : ZMod 35740566642812256257)^1152921504606846976 = (25527901042872287709 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 35740566642812256257 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 1152921504606846976 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%35740566642812256257) 1 = 25527901042872287709 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 35740566642812256257)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 35740566642812256257)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_35740566642812256257 : Nat.Prime 35740566642812256257 := by
  refine lucas_primality 35740566642812256257 3 (by simpa using pwr_35740566642812256257_3_35740566642812256256) ?_
  intro r hr hd
  change r ∣ (2^60 * (31^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (35740566642812256257 - 1 : ℕ) / 2 = 17870283321406128128 by decide, pwr_35740566642812256257_3_17870283321406128128]
    exact cast_ne_one53 (r := 35740566642812256256) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 31)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (35740566642812256257 - 1 : ℕ) / 31 = 1152921504606846976 by decide, pwr_35740566642812256257_3_1152921504606846976]
    exact cast_ne_one53 (r := 25527901042872287709) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_35740566642812256257 : (53 : ZMod 35740566642812256257) ^ (2^57 : ℕ) = -1 :=
  (pwr_35740566642812256257_53_144115188075855872).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_57 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 57 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_35740566642812256257 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 57) residues_35740566642812256257


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_13244762244923458060289_53_18446744073709551616 : (53 : ZMod 13244762244923458060289)^18446744073709551616 = (13244762244923458060288 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 13244762244923458060289 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 18446744073709551616 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%13244762244923458060289) 1 = 13244762244923458060288 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 13244762244923458060289)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 13244762244923458060289)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_13244762244923458060289_3_13244762244923458060288 : (3 : ZMod 13244762244923458060289)^13244762244923458060288 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 13244762244923458060289 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 13244762244923458060288 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%13244762244923458060289) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 13244762244923458060289)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 13244762244923458060289)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_13244762244923458060289_3_6622381122461729030144 : (3 : ZMod 13244762244923458060289)^6622381122461729030144 = (13244762244923458060288 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 13244762244923458060289 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 6622381122461729030144 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%13244762244923458060289) 1 = 13244762244923458060288 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 13244762244923458060289)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 13244762244923458060289)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_13244762244923458060289_3_36893488147419103232 : (3 : ZMod 13244762244923458060289)^36893488147419103232 = (6621688911801590641147 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 13244762244923458060289 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 36893488147419103232 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%13244762244923458060289) 1 = 6621688911801590641147 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 13244762244923458060289)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 13244762244923458060289)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_13244762244923458060289 : Nat.Prime 13244762244923458060289 := by
  refine lucas_primality 13244762244923458060289 3 (by simpa using pwr_13244762244923458060289_3_13244762244923458060288) ?_
  intro r hr hd
  change r ∣ (2^65 * (359^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (13244762244923458060289 - 1 : ℕ) / 2 = 6622381122461729030144 by decide, pwr_13244762244923458060289_3_6622381122461729030144]
    exact cast_ne_one53 (r := 13244762244923458060288) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 359)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (13244762244923458060289 - 1 : ℕ) / 359 = 36893488147419103232 by decide, pwr_13244762244923458060289_3_36893488147419103232]
    exact cast_ne_one53 (r := 6621688911801590641147) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_13244762244923458060289 : (53 : ZMod 13244762244923458060289) ^ (2^64 : ℕ) = -1 :=
  (pwr_13244762244923458060289_53_18446744073709551616).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_64 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 64 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_13244762244923458060289 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 64) residues_13244762244923458060289


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12145926593940727489626113_53_295147905179352825856 : (53 : ZMod 12145926593940727489626113)^295147905179352825856 = (12145926593940727489626112 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12145926593940727489626113 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 295147905179352825856 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%12145926593940727489626113) 1 = 12145926593940727489626112 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 12145926593940727489626113)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12145926593940727489626113)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12145926593940727489626113_3_12145926593940727489626112 : (3 : ZMod 12145926593940727489626113)^12145926593940727489626112 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12145926593940727489626113 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 12145926593940727489626112 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%12145926593940727489626113) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 12145926593940727489626113)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12145926593940727489626113)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12145926593940727489626113_3_6072963296970363744813056 : (3 : ZMod 12145926593940727489626113)^6072963296970363744813056 = (12145926593940727489626112 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12145926593940727489626113 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 6072963296970363744813056 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%12145926593940727489626113) 1 = 12145926593940727489626112 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 12145926593940727489626113)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12145926593940727489626113)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_12145926593940727489626113_3_18889465931478580854784 : (3 : ZMod 12145926593940727489626113)^18889465931478580854784 = (7338832124349156541686244 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 12145926593940727489626113 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 18889465931478580854784 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%12145926593940727489626113) 1 = 7338832124349156541686244 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 12145926593940727489626113)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 12145926593940727489626113)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_12145926593940727489626113 : Nat.Prime 12145926593940727489626113 := by
  refine lucas_primality 12145926593940727489626113 3 (by simpa using pwr_12145926593940727489626113_3_12145926593940727489626112) ?_
  intro r hr hd
  change r ∣ (2^74 * (643^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (12145926593940727489626113 - 1 : ℕ) / 2 = 6072963296970363744813056 by decide, pwr_12145926593940727489626113_3_6072963296970363744813056]
    exact cast_ne_one53 (r := 12145926593940727489626112) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 643)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (12145926593940727489626113 - 1 : ℕ) / 643 = 18889465931478580854784 by decide, pwr_12145926593940727489626113_3_18889465931478580854784]
    exact cast_ne_one53 (r := 7338832124349156541686244) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_12145926593940727489626113 : (53 : ZMod 12145926593940727489626113) ^ (2^68 : ℕ) = -1 :=
  (pwr_12145926593940727489626113_53_295147905179352825856).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_68 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 68 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_12145926593940727489626113 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 68) residues_12145926593940727489626113


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_722937640129548246474293249_53_302231454903657293676544 : (53 : ZMod 722937640129548246474293249)^302231454903657293676544 = (722937640129548246474293248 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 722937640129548246474293249 53)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 302231454903657293676544 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*53^v)%722937640129548246474293249) 1 = 722937640129548246474293248 := by decide +kernel
  exact (congrArg (fun z : ℕ => (53 : ZMod 722937640129548246474293249)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 722937640129548246474293249)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_722937640129548246474293249_3_722937640129548246474293248 : (3 : ZMod 722937640129548246474293249)^722937640129548246474293248 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 722937640129548246474293249 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 722937640129548246474293248 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%722937640129548246474293249) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 722937640129548246474293249)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 722937640129548246474293249)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_722937640129548246474293249_3_361468820064774123237146624 : (3 : ZMod 722937640129548246474293249)^361468820064774123237146624 = (722937640129548246474293248 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 722937640129548246474293249 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 361468820064774123237146624 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%722937640129548246474293249) 1 = 722937640129548246474293248 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 722937640129548246474293249)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 722937640129548246474293249)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_722937640129548246474293249_3_55610587702272942036484096 : (3 : ZMod 722937640129548246474293249)^55610587702272942036484096 = (447230370662190715991640757 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 722937640129548246474293249 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 55610587702272942036484096 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%722937640129548246474293249) 1 = 447230370662190715991640757 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 722937640129548246474293249)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 722937640129548246474293249)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem pwr_722937640129548246474293249_3_31432071309980358542360576 : (3 : ZMod 722937640129548246474293249)^31432071309980358542360576 = (429870772613875578882006949 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold53 bits (cast_pow_zero53 722937640129548246474293249 3)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 31432071309980358542360576 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*3^v)%722937640129548246474293249) 1 = 429870772613875578882006949 := by decide +kernel
  exact (congrArg (fun z : ℕ => (3 : ZMod 722937640129548246474293249)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 722937640129548246474293249)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_722937640129548246474293249 : Nat.Prime 722937640129548246474293249 := by
  refine lucas_primality 722937640129548246474293249 3 (by simpa using pwr_722937640129548246474293249_3_722937640129548246474293248) ?_
  intro r hr hd
  change r ∣ (2^81 * (13^1 * 23^1)) at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (722937640129548246474293249 - 1 : ℕ) / 2 = 361468820064774123237146624 by decide, pwr_722937640129548246474293249_3_361468820064774123237146624]
    exact cast_ne_one53 (r := 722937640129548246474293248) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (722937640129548246474293249 - 1 : ℕ) / 13 = 55610587702272942036484096 by decide, pwr_722937640129548246474293249_3_55610587702272942036484096]
    exact cast_ne_one53 (r := 447230370662190715991640757) (by decide +kernel)
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 23)).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [show (722937640129548246474293249 - 1 : ℕ) / 23 = 31432071309980358542360576 by decide, pwr_722937640129548246474293249_3_31432071309980358542360576]
    exact cast_ne_one53 (r := 429870772613875578882006949) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem residues_722937640129548246474293249 : (53 : ZMod 722937640129548246474293249) ^ (2^78 : ℕ) = -1 :=
  (pwr_722937640129548246474293249_53_302231454903657293676544).trans (cast_neg53 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma not_dyadic_78 {a e w : ℕ} (ha : a % 4 = 2) (H : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    Nat.Coprime w (1 + 53 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p)) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1))
    (hw : Odd w) : e ≠ 2 ^ 78 * w := by
  intro he
  refine forbidden_root ha H (by decide) hw he prime_722937640129548246474293249 (by decide) (by decide)
    (by decide) ?_ (by decide +kernel)
  exact dvd_root (t := 78) residues_722937640129548246474293249

end OMA.Local53

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H4_R3
open OMA.Local53
open scoped BigOperators

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({53} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    n.factorization z % 2097152 ≠ 0 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({53} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    n.factorization z % 8388608 = 0 →
    n.factorization z % 1073741824 ≠ 536870912 →
    n.factorization z % 34359738368 ≠ 17179869184 →
    n.factorization z % 70368744177664 ≠ 35184372088832 →
    n.factorization z % 72057594037927936 ≠ 36028797018963968 →
    n.factorization z % 288230376151711744 ≠ 144115188075855872 →
    n.factorization z % 36893488147419103232 ≠ 18446744073709551616 →
    n.factorization z % 590295810358705651712 ≠ 295147905179352825856 →
    n.factorization z % 604462909807314587353088 ≠ 302231454903657293676544 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn z hz hs he ha ha20 ha28 h3 h5 h7 h13 hclosure hcore
  have hz' : z = 53 := Finset.mem_singleton.mp hz
  subst z
  have hp : Nat.Prime 2 := by decide
  have ha' : (n.factorization 2) % 4 = 2 := by
    simpa [Nat.factorization_def, hp] using ha
  have hns := hclosure
  have h21 : n.factorization 53 % 4194304 ≠ 2097152 := by
    intro hm
    let x := n.factorization 53 / 4194304
    have he' : n.factorization 53 = 2 ^ 21 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_21 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h22 : n.factorization 53 % 8388608 ≠ 4194304 := by
    intro hm
    let x := n.factorization 53 / 8388608
    have he' : n.factorization 53 = 2 ^ 22 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_22 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h29 : n.factorization 53 % 1073741824 ≠ 536870912 := by
    intro hm
    let x := n.factorization 53 / 1073741824
    have he' : n.factorization 53 = 2 ^ 29 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_29 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h34 : n.factorization 53 % 34359738368 ≠ 17179869184 := by
    intro hm
    let x := n.factorization 53 / 34359738368
    have he' : n.factorization 53 = 2 ^ 34 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_34 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h45 : n.factorization 53 % 70368744177664 ≠ 35184372088832 := by
    intro hm
    let x := n.factorization 53 / 70368744177664
    have he' : n.factorization 53 = 2 ^ 45 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_45 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h55 : n.factorization 53 % 72057594037927936 ≠ 36028797018963968 := by
    intro hm
    let x := n.factorization 53 / 72057594037927936
    have he' : n.factorization 53 = 2 ^ 55 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_55 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h57 : n.factorization 53 % 288230376151711744 ≠ 144115188075855872 := by
    intro hm
    let x := n.factorization 53 / 288230376151711744
    have he' : n.factorization 53 = 2 ^ 57 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_57 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h64 : n.factorization 53 % 36893488147419103232 ≠ 18446744073709551616 := by
    intro hm
    let x := n.factorization 53 / 36893488147419103232
    have he' : n.factorization 53 = 2 ^ 64 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_64 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h68 : n.factorization 53 % 590295810358705651712 ≠ 295147905179352825856 := by
    intro hm
    let x := n.factorization 53 / 590295810358705651712
    have he' : n.factorization 53 = 2 ^ 68 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_68 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  have h78 : n.factorization 53 % 604462909807314587353088 ≠ 302231454903657293676544 := by
    intro hm
    let x := n.factorization 53 / 604462909807314587353088
    have he' : n.factorization 53 = 2 ^ 78 * (2 * x + 1) := by
      dsimp [x]
      omega
    exact not_dyadic_78 ha' hns (show Odd (2*x+1) from ⟨x, rfl⟩) he'
  by_cases hlow : n.factorization 53 % 2097152 = 0
  · have hhigh : n.factorization 53 % 8388608 = 0 := by omega
    exact (hA2 n hn 53 (by simp) hs he ha ha20 ha28 h3 h5 h7 h13 hclosure hhigh h29
        h34 h45 h55 h57 h64 h68 h78 hcore).trans
      (le_max_right _ _)
  · exact (hA1 n hn 53 (by simp) hs he ha ha20 ha28 h3 h5 h7 h13 hclosure hlow hcore).trans
      (le_max_left _ _)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H4_R3

