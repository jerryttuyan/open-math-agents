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

/-- Public standard prime-divisor argument, included to allow composite
forbidden-factor certificates without a primality assumption on that factor. -/
theorem exists_prime_mod3_two : ∀ M : ℕ, M % 3 = 2 →
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hM2 : 2 ≤ M := by omega
    by_cases hp : M.Prime
    · exact ⟨M, hp, dvd_refl M, hM⟩
    · obtain ⟨a, ha, ha2, haM⟩ := Nat.exists_dvd_of_not_prime2 hM2 hp
      obtain ⟨b, rfl⟩ := ha
      have hb1 : 1 < b := by nlinarith
      have hbM : b < a * b := by nlinarith
      have hmul : (a % 3 * (b % 3)) % 3 = 2 := by rw [← Nat.mul_mod]; exact hM
      have ha3 : a % 3 = 2 ∨ b % 3 = 2 := by
        have htab : ∀ x y : Fin 3, (x.val * y.val) % 3 = 2 → x.val = 2 ∨ y.val = 2 := by decide
        exact htab ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩
          ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩ hmul
      rcases ha3 with ha2 | hb2
      · obtain ⟨q, hqp, hqa, hq2⟩ := ih a haM ha2
        exact ⟨q, hqp, hqa.trans (dvd_mul_right a b), hq2⟩
      · obtain ⟨q, hqp, hqb, hq2⟩ := ih b hbM hb2
        exact ⟨q, hqp, hqb.trans (dvd_mul_left b a), hq2⟩

/-- A reusable compulsory-factor rejection rule for the full balance.
The certified divisor F need not be prime. -/
theorem exclude_index_of_forbidden_divisor {m e d F : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hF : F ∣ 4 ^ d + 1)
    (hF3 : F % 3 = 2) (hF2 : ¬ 2 ∣ F) (hF5 : ¬ 5 ∣ F) (hF41 : ¬ 41 ∣ F) :
    ¬ d ∣ m / 2 := by
  intro hd
  obtain ⟨q, hq, hqF, hq3⟩ := exists_prime_mod3_two F hF3
  exact bad_seed_factor_impossible hP h3 h5 E hq
    (fun h => hF2 (h ▸ hqF)) (fun h => hF5 (h ▸ hqF))
    (fun h => hF41 (h ▸ hqF)) hq3
    (hqF.trans (hF.trans (odd_half_divisor hm hd)))

theorem forced_factor_large :
    189025693947772959867494915534935637918837 ∣
      (4 : ℕ) ^ 904792806428291561524703304366040121 + 1 := by
  have hmod : (4 : ℕ) ^ 904792806428291561524703304366040121 %
      189025693947772959867494915534935637918837 =
      189025693947772959867494915534935637918836 := by
    rw [← powMod_eq 189025693947772959867494915534935637918837 16 4
      904792806428291561524703304366040121 (by decide)]
    decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hmod]

theorem exclude_large_index {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) : ¬ 904792806428291561524703304366040121 ∣ m / 2 := by
  exact exclude_index_of_forbidden_divisor hP h3 h5 E hm forced_factor_large
    (by decide) (by decide) (by decide) (by decide)


theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ (L : List ℕ), (∀ r ∈ L, r.Prime) → q ∣ L.prod → q ∈ L
  | [], _, h => by simpa using hq.not_dvd_one h
  | r :: L, hL, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hr | ht
    · have he : q = r := (Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).mp hr
      simp [he]
    · have hm := prime_mem_of_dvd_prod hq L (fun s hs => hL s (by simp [hs])) ht
      simp [hm]

theorem lucas_of_list (p b f : ℕ) (L : List ℕ)
    (hf : p - 1 = L.prod) (hL : ∀ r ∈ L, r.Prime)
    (hp : 1 < p) (he : p - 1 < 256 ^ f)
    (hb : powMod p f b (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f b ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (b : ZMod p)
  · rw [zmod_pow_eq p f b (p - 1) he, hb, Nat.cast_one]
  · intro q hq hqp
    have hmem : q ∈ L := prime_mem_of_dvd_prod hq L hL (hf ▸ hqp)
    have hqe : (p - 1) / q < 256 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) he
    rw [zmod_pow_eq p f b ((p - 1) / q) hqe]
    intro h
    apply hd q hmem
    have hv := congrArg ZMod.val h
    have hmod : powMod p f b ((p - 1) / q) < p := by
      rw [powMod_eq p f b ((p - 1) / q) hqe]
      exact Nat.mod_lt _ (by omega)
    simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hmod,
      Nat.mod_eq_of_lt hp] using hv


theorem prime_cert_2 : Nat.Prime 2 := Nat.prime_two

theorem prime_cert_17 : Nat.Prime 17 := by
  apply lucas_of_list 17 3 1 [2, 2, 2, 2]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_5 : Nat.Prime 5 := by
  apply lucas_of_list 5 2 1 [2, 2]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals decide +kernel

theorem prime_cert_251 : Nat.Prime 251 := by
  apply lucas_of_list 251 6 1 [2, 5, 5, 5]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_5
    · exact prime_cert_5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_3 : Nat.Prime 3 := by
  apply lucas_of_list 3 2 1 [2]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · exact prime_cert_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    all_goals decide +kernel

theorem prime_cert_11 : Nat.Prime 11 := by
  apply lucas_of_list 11 2 1 [2, 5]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals decide +kernel

theorem prime_cert_23 : Nat.Prime 23 := by
  apply lucas_of_list 23 5 1 [2, 11]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals decide +kernel

theorem prime_cert_47 : Nat.Prime 47 := by
  apply lucas_of_list 47 5 1 [2, 23]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_23
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals decide +kernel

theorem prime_cert_283 : Nat.Prime 283 := by
  apply lucas_of_list 283 3 2 [2, 3, 47]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_47
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_142067 : Nat.Prime 142067 := by
  apply lucas_of_list 142067 2 3 [2, 251, 283]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_251
    · exact prime_cert_283
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_9660557 : Nat.Prime 9660557 := by
  apply lucas_of_list 9660557 3 3 [2, 2, 17, 142067]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_17
    · exact prime_cert_142067
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_7 : Nat.Prime 7 := by
  apply lucas_of_list 7 3 1 [2, 3]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals decide +kernel

theorem prime_cert_691 : Nat.Prime 691 := by
  apply lucas_of_list 691 3 2 [2, 3, 5, 23]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_23
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_6911 : Nat.Prime 6911 := by
  apply lucas_of_list 6911 7 2 [2, 5, 691]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_691
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_37 : Nat.Prime 37 := by
  apply lucas_of_list 37 2 1 [2, 2, 3, 3]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_127 : Nat.Prime 127 := by
  apply lucas_of_list 127 3 1 [2, 3, 3, 7]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_13 : Nat.Prime 13 := by
  apply lucas_of_list 13 2 1 [2, 2, 3]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_79 : Nat.Prime 79 := by
  apply lucas_of_list 79 3 1 [2, 3, 13]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_317 : Nat.Prime 317 := by
  apply lucas_of_list 317 2 2 [2, 2, 79]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_79
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_107249977 : Nat.Prime 107249977 := by
  apply lucas_of_list 107249977 10 4 [2, 2, 2, 3, 3, 37, 127, 317]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_3
    · exact prime_cert_37
    · exact prime_cert_127
    · exact prime_cert_317
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_cert_62261185647949 : Nat.Prime 62261185647949 := by
  apply lucas_of_list 62261185647949 6 6 [2, 2, 3, 7, 6911, 107249977]
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_6911
    · exact prime_cert_107249977
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel


theorem seed_prime_mem {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
    (hd : q ∣ 2 ^ m + 1) : q ∈ P := by
  have hleft : q ∣ (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  rw [E] at hleft
  apply prime_mem_of_dvd_product hq P hP
  rcases hq.dvd_mul.mp hleft with ht | ht
  · rcases hq.dvd_mul.mp ht with htwo | h41
    · exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow htwo)))
    · exact False.elim (hq41 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp
        (hq.dvd_of_dvd_pow h41)))
  · exact ht

theorem simple_square_not_dvd_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hrP : r ∈ P)
    (hr2 : r ≠ 2) (hr41 : r ≠ 41) :
    ¬ r ^ 2 ∣ 2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p := by
  have hnot : ¬ r ∣ 2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P.erase r, p := by
    intro hd
    rcases hr.dvd_mul.mp hd with ht | ht
    · rcases hr.dvd_mul.mp ht with htwo | h41
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow htwo))
      · exact hr41 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp
          (hr.dvd_of_dvd_pow h41))
    · have hm := prime_mem_of_dvd_product hr (P.erase r)
        (fun p hp => hP p (Finset.mem_of_mem_erase hp)) ht
      exact (Finset.mem_erase.mp hm).1 rfl
  intro hs
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hs
  have heq : 2 ^ (m + 1) * 41 ^ e * (r * ∏ p ∈ P.erase r, p) =
      r * (2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P.erase r, p) := by ac_rfl
  rw [heq, pow_two] at hs
  exact hnot ((Nat.mul_dvd_mul_iff_left hr.pos).mp hs)

/-- A binary seed prime congruent to four modulo five would supply a second
copy of five, which already occurs in the binary seed itself. -/
theorem bad_seed_mod5_impossible {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
    (hq5 : q % 5 = 4) (hd : q ∣ 2 ^ m + 1) : False := by
  have hqP := seed_prime_mem hP E hq hq2 hq41 hd
  have h5seed : 5 ∣ 2 ^ m + 1 := by
    simpa using odd_half_divisor hm (one_dvd (m / 2))
  have h5prod : 5 ∣ ∏ p ∈ P, (p + 1) :=
    (show 5 ∣ q + 1 by omega).trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) hqP)
  have h25 : 25 ∣ ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) * (41 ^ e + 1) :=
    dvd_mul_of_dvd_left (mul_dvd_mul h5seed h5prod) _
  have heq : ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) * (41 ^ e + 1) =
      (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) := by ac_rfl
  rw [heq, E] at h25
  exact simple_square_not_dvd_rhs hP (by norm_num : Nat.Prime 5) h5
    (by decide) (by decide) h25

theorem forced_factor_mod5 : 62261185647949 ∣ (4 : ℕ) ^ 107249977 + 1 := by
  have hmod : (4 : ℕ) ^ 107249977 % 62261185647949 = 62261185647948 := by
    rw [← powMod_eq 62261185647949 4 4 107249977 (by decide)]
    decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hmod]

theorem exclude_107249977 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (41 ^ e + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) : ¬ 107249977 ∣ m / 2 := by
  intro hd
  exact bad_seed_mod5_impossible hP h5 E hm prime_cert_62261185647949
    (by decide) (by decide) (by decide)
    (forced_factor_mod5.trans (odd_half_divisor hm hd))


end OMA.SourceIndex
