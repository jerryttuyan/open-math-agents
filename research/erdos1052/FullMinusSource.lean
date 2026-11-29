import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace OMA.CunninghamObstruction

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def chain (h i : ℕ) : ℕ := 2 ^ i * (2 ^ h - 2) + 1

private theorem two_le_pow {h : ℕ} (hh : 1 ≤ h) : 2 ≤ 2 ^ h := by
  have H := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  simpa using H

private theorem chain_lower {h i : ℕ} (hh : 1 ≤ h) : 2 ^ h - 1 ≤ chain h i := by
  have H := two_le_pow hh
  have I : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
  dsimp [chain]
  have mul := Nat.mul_le_mul_right (2 ^ h - 2) I
  simp only [one_mul] at mul
  omega

private theorem ten_residue_forced {h : ℕ} (hh : 11 ≤ h)
    (hp : ∀ i < h, (chain h i).Prime) : h % 10 = 1 := by
  by_contra hn
  have cert : ∀ r : Fin 10, r.val ≠ 1 → ∃ i : Fin 10,
      (2 : ZMod 11) ^ i.val * ((2 : ZMod 11) ^ r.val - 2) + 1 = 0 := by
    decide +kernel
  obtain ⟨i, hi⟩ := cert ⟨h % 10, Nat.mod_lt _ (by decide)⟩ hn
  have hcast : ((chain h i.val : ℕ) : ZMod 11) = 0 := by
    simp only [chain, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (two_le_pow (h := h) (by omega)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [pow_eq_pow_mod h (by decide : (2 : ZMod 11) ^ 10 = 1)]
    exact hi
  have hd := (ZMod.natCast_eq_zero_iff (chain h i.val) 11).mp hcast
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11)
    (hp i.val (by have := i.isLt; omega))).mp hd
  have lower := chain_lower (i := i.val) (by omega : 1 ≤ h)
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  norm_num at big
  omega

private theorem penultimate_cast {h : ℕ} (hh : 2 ≤ h) :
    (chain h (h - 2) : ℤ) = ((2 : ℤ) ^ (h - 1)) ^ 2 - (2 : ℤ) ^ (h - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
  have H : 2 ≤ 2 ^ (m + 2) := two_le_pow (by omega)
  simp only [chain, Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub H, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simp only [show m + 2 - 1 = m + 1 by omega, pow_succ]
  ring

private theorem cyclotomic_factor (x : ℤ) :
    x ^ 10 - x ^ 5 + 1 =
      (x ^ 2 - x + 1) * (x ^ 8 + x ^ 7 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1) := by
  ring

private theorem penultimate_composite {h : ℕ} (hh : 11 ≤ h) (hr : h % 10 = 1) :
    ¬ (chain h (h - 2)).Prime := by
  intro hp
  have H := Nat.mod_add_div h 10
  have he : h = 10 * (h / 10) + 1 := by omega
  let k := 2 * (h / 10)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hfive : h - 1 = 5 * k := by dsimp [k]; omega
  let x : ℕ := 2 ^ k
  let d : ℕ := x ^ 2 - x + 1
  have hx : 2 ≤ x := two_le_pow (by omega)
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hd : 1 < d := by dsimp [d]; nlinarith [Nat.sub_add_cancel hxx]
  have hcastd : (d : ℤ) = (x : ℤ) ^ 2 - x + 1 := by
    simp only [d, Nat.cast_add, Nat.cast_sub hxx, Nat.cast_pow, Nat.cast_one]
  have hcastp : (chain h (h - 2) : ℤ) = (x : ℤ) ^ 10 - (x : ℤ) ^ 5 + 1 := by
    rw [penultimate_cast (by omega), hfive]
    simp only [pow_mul', x, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have div : d ∣ chain h (h - 2) := by
    apply Int.natCast_dvd_natCast.mp
    rw [hcastd, hcastp, cyclotomic_factor]
    exact dvd_mul_right _ _
  have hx2 : x ^ 2 = 2 ^ (2 * k) := by dsimp [x]; rw [pow_mul']; ring
  have hdk : d ≤ 2 ^ (2 * k) := by rw [← hx2]; dsimp [d]; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 * k + 1 ≤ h by omega)
  rw [pow_succ] at hpow
  have positive : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  have lower := chain_lower (i := h - 2) (by omega : 1 ≤ h)
  rcases hp.eq_one_or_self_of_dvd d div with h1 | hself
  · omega
  · omega

theorem chain_has_composite {h : ℕ} (hh : 3 ≤ h) :
    ∃ i < h, ¬ (chain h i).Prime := by
  by_contra! hp
  by_cases hlarge : 11 ≤ h
  · exact penultimate_composite hlarge (ten_residue_forced hlarge hp)
      (hp (h - 2) (by omega))
  · have hb : h ≤ 10 := by omega
    interval_cases h
    · exact (by decide : ¬ (chain 3 2).Prime) (hp 2 (by decide))
    · exact (by decide : ¬ (chain 4 0).Prime) (hp 0 (by decide))
    · exact (by decide : ¬ (chain 5 2).Prime) (hp 2 (by decide))
    · exact (by decide : ¬ (chain 6 0).Prime) (hp 0 (by decide))
    · exact (by decide : ¬ (chain 7 1).Prime) (hp 1 (by decide))
    · exact (by decide : ¬ (chain 8 0).Prime) (hp 0 (by decide))
    · exact (by decide : ¬ (chain 9 0).Prime) (hp 0 (by decide))
    · exact (by decide : ¬ (chain 10 0).Prime) (hp 0 (by decide))

end OMA.CunninghamObstruction

namespace OMA.MinusComponent
open scoped BigOperators
open Finset
open OMA.CunninghamObstruction

theorem prime_dvd_prod {q : ℕ} (hq : q.Prime) : ∀ P : Finset ℕ,
    q ∣ ∏ p ∈ P, p → ∃ p ∈ P, q ∣ p := by
  classical
  intro P
  induction P using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; intro h; exact (hq.not_dvd_one h).elim
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp]
    intro h
    rcases hq.dvd_mul.mp h with hq | hP
    · exact ⟨p, Finset.mem_insert_self _ _, hq⟩
    · obtain ⟨r,hr,hd⟩ := ih hP
      exact ⟨r,Finset.mem_insert_of_mem hr,hd⟩

/-- The following support and square-exclusion arguments generalize the public
Graham1052.S_mem and Graham1052.S_sq helpers to an arbitrary odd source. -/
theorem source_mem {S U : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : S * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ S * ∏ p ∈ P, (p+1)) : q ∈ P := by
  rw [E] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow h)) hq2
  · obtain ⟨p,hp,hqp⟩ := prime_dvd_prod hq P h
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]

theorem source_squarefree {S U : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : S * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ¬ q*q ∣ S := by
  intro hd
  have hd' : q*q ∣ S * ∏ p ∈ P, (p+1) := hd.mul_right _
  have hqP : q ∈ P := source_mem hP E hq hq2 ((dvd_mul_right q q).trans hd')
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hqP, mul_left_comm] at hd'
  have h1 : q ∣ 2^U * ∏ p ∈ P.erase q, p := Nat.dvd_of_mul_dvd_mul_left hq.pos hd'
  rcases hq.dvd_mul.mp h1 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow h)) hq2
  · obtain ⟨p,hp,hqp⟩ := prime_dvd_prod hq (P.erase q) h
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hP p (Finset.mem_of_mem_erase hp)).1).mp hqp
    exact Finset.ne_of_mem_erase hp eq.symm

theorem subset_balance_le {S U : ℕ} {P A : Finset ℕ}
    (positive : ∀ p ∈ P, 0 < p)
    (E : S * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p) (hA : A ⊆ P) :
    S * ∏ p ∈ A, (p+1) ≤ 2^U * ∏ p ∈ A, p := by
  have restpos : 0 < ∏ p ∈ P \ A, p :=
    Finset.prod_pos (fun p hp => positive p (Finset.mem_sdiff.mp hp).1)
  have restle : ∏ p ∈ P \ A, p ≤ ∏ p ∈ P \ A, (p+1) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  rw [← Finset.prod_sdiff hA, ← Finset.prod_sdiff hA (f := fun p => p)] at E
  apply Nat.le_of_mul_le_mul_right (c := ∏ p ∈ P \ A, p) ?_ restpos
  calc (S * ∏ p ∈ A, (p+1)) * (∏ p ∈ P \ A, p)
      ≤ (S * ∏ p ∈ A, (p+1)) * (∏ p ∈ P \ A, (p+1)) := Nat.mul_le_mul_left _ restle
    _ = (2^U * ∏ p ∈ A, p) * (∏ p ∈ P \ A, p) := by nlinarith [E]

theorem small_deficit_source_prime {S U R : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : S * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p)
    (hS : 1 < S) (oddS : Odd S) (large : ∀ p ∈ P, R < p)
    (deficit : 2^U ≤ S + 2*R) : S.Prime := by
  by_contra hn
  have qprime : S.minFac.Prime := Nat.minFac_prime (by omega)
  have qdiv : S.minFac ∣ S := Nat.minFac_dvd S
  have qne : S.minFac ≠ S := by intro he; exact hn (he ▸ qprime)
  let q := S.minFac
  have q2 : q ≠ 2 := by
    intro he
    have hd : 2 ∣ S := he ▸ qdiv
    exact (Nat.not_even_iff_odd.mpr oddS) (even_iff_two_dvd.mpr hd)
  have qP : q ∈ P := source_mem hP E qprime q2 (qdiv.mul_right _)
  obtain ⟨t, ht⟩ := qdiv
  have ht2 : 1 < t := by
    have qp := qprime.pos
    have he : S = q * t := ht
    by_contra H
    have cases : t = 0 ∨ t = 1 := by omega
    rcases cases with rfl | rfl
    · simp at he; omega
    · simp at he; exact qne he.symm
  obtain ⟨r, rprime, rdiv⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have rS : r ∣ S := rdiv.trans (by rw [ht]; exact dvd_mul_left t q)
  have r2 : r ≠ 2 := by
    intro he
    have hd : 2 ∣ S := he ▸ rS
    exact (Nat.not_even_iff_odd.mpr oddS) (even_iff_two_dvd.mpr hd)
  have rP : r ∈ P := source_mem hP E rprime r2 (rS.mul_right _)
  have ne : q ≠ r := by
    intro he
    apply source_squarefree (q := q) hP E qprime q2
    have hqt : q ∣ t := he.symm ▸ rdiv
    have hdq : q*q ∣ q*t := Nat.mul_dvd_mul_left q hqt
    exact Eq.mpr (congrArg (fun n => q*q ∣ n) (show S = q*t from ht)) hdq
  obtain ⟨T, hT⟩ := rdiv
  have TS : S = q*r*T := by rw [ht,hT]; ring
  have Tpos : 0 < T := by
    have := rprime.pos
    by_contra H
    have : T=0 := by omega
    simp [this] at hT
    omega
  have bound := subset_balance_le (fun p hp => (hP p hp).1.pos) E
    (show ({q,r}:Finset ℕ) ⊆ P by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption)
  simp only [Finset.prod_pair ne] at bound
  have cancel : T*(q+1)*(r+1) ≤ 2^U := by
    apply Nat.le_of_mul_le_mul_left (c := q*r) ?_ (Nat.mul_pos qprime.pos rprime.pos)
    rw [TS] at bound
    nlinarith [bound]
  have inc : q+r+1 ≤ T*(q+r+1) := by
    simpa using Nat.mul_le_mul_right (q+r+1) (show 1≤T by omega)
  have qlarge := large q qP
  have rlarge := large r rP
  nlinarith [TS]

theorem chain_odd {h i : ℕ} (hh : 1 ≤ h) : Odd (chain h i) := by
  have he : Even (2 ^ h) := (by decide : Even (2:ℕ)).pow_of_ne_zero (by omega)
  have hd : Even (2 ^ h - 2) := by
    apply even_iff_two_dvd.mpr
    exact Nat.dvd_sub (even_iff_two_dvd.mp he) (by decide)
  have hm := hd.mul_left (2 ^ i)
  simpa only [chain] using hm.add_odd (by decide : Odd (1:ℕ))

theorem chain_step (h i : ℕ) : chain h (i+1) + 1 = 2 * chain h i := by
  simp only [chain,pow_succ]
  ring

theorem chain_deficit {h : ℕ} (hh : 1 ≤ h) (i : ℕ) :
    chain h i + 2^(i+1) = 2^(h+i)+1 := by
  have H : 2 ≤ 2^h := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hh
  dsimp [chain]
  simp only [pow_add,pow_one]
  have J := congrArg (fun n : ℕ => 2^i*n) (Nat.sub_add_cancel H)
  nlinarith [J]

theorem chain_big {h i : ℕ} (hh : 3 ≤ h) : 1 < chain h i := by
  have H : 8 ≤ 2^h := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hh
  have I : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
  have low : 6 ≤ 2^h-2 := by omega
  dsimp [chain]
  nlinarith [Nat.mul_le_mul_right (2^h-2) I]

theorem balanced_chain_primes {h : ℕ} (hh : 3 ≤ h) :
    ∀ i, i < h → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → (∀ p ∈ P, 2^(h-1) < p) →
    chain h i * ∏ p ∈ P, (p+1) = 2^(h+i) * ∏ p ∈ P, p →
    ∀ j ≤ i, (chain h j).Prime := by
  intro i
  induction i with
  | zero =>
    intro hi P hP large E j hj
    have je : j=0 := by omega
    subst j
    apply small_deficit_source_prime hP E (chain_big hh) (chain_odd (by omega)) large
    have D := chain_deficit (by omega : 1≤h) 0
    have HR : 2^h = 2*2^(h-1) := by
      calc 2^h = 2^((h-1)+1) := by congr 1; omega
           _ = 2*2^(h-1) := by rw [pow_succ]; omega
    have two : 2 ≤ 2^h := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h by omega)
    norm_num at D
    simpa only [Nat.add_zero] using (show 2^h ≤ chain h 0 + 2*2^(h-1) by omega)
  | succ i ih =>
    intro hi P hP large E j hj
    have D := chain_deficit (by omega : 1≤h) (i+1)
    have HR : 2^h = 2*2^(h-1) := by
      calc 2^h = 2^((h-1)+1) := by congr 1; omega
           _ = 2*2^(h-1) := by rw [pow_succ]; omega
    have pl : 2^(i+1+1) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    have pr : (chain h (i+1)).Prime :=
      small_deficit_source_prime hP E (chain_big hh) (chain_odd (by omega)) large (by omega)
    by_cases je : j=i+1
    · simpa only [je] using pr
    · have ji : j ≤ i := by omega
      have rootodd := chain_odd (i := i+1) (by omega : 1≤h)
      have rootne : chain h (i+1) ≠ 2 := by
        intro eq
        rw [eq] at rootodd
        exact (by decide : ¬Odd (2:ℕ)) rootodd
      have rootmem : chain h (i+1) ∈ P :=
        source_mem hP E pr rootne (dvd_mul_right _ _)
      have reduced : chain h i * ∏ p ∈ P.erase (chain h (i+1)), (p+1) =
          2^(h+i) * ∏ p ∈ P.erase (chain h (i+1)), p := by
        rw [← Finset.mul_prod_erase P (fun p => p+1) rootmem,
          ← Finset.mul_prod_erase P (fun p => p) rootmem] at E
        have cancel : (chain h (i+1)+1) * ∏ p ∈ P.erase (chain h (i+1)), (p+1) =
            2^(h+(i+1)) * ∏ p ∈ P.erase (chain h (i+1)), p := by
          apply Nat.eq_of_mul_eq_mul_left pr.pos
          nlinarith [E]
        rw [chain_step, show h+(i+1)=h+i+1 by omega,pow_succ] at cancel
        nlinarith [cancel]
      exact ih (by omega) (P.erase (chain h (i+1)))
        (fun p hp => hP p (Finset.mem_of_mem_erase hp))
        (fun p hp => large p (Finset.mem_of_mem_erase hp)) reduced j ji


theorem no_minus_component_nat {h U : ℕ} (hh : 3 ≤ h) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (weight : (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p)
    (E : chain h (h-1) * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p) : False := by
  let R := 2^(h-1)
  let S := chain h (h-1)
  let n := h+(h-1)
  have R4 : 4 ≤ R := by
    simpa only [R] using Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ h-1 by omega)
  have HR : 2^h = 2*R := by
    calc 2^h = 2^((h-1)+1) := by congr 1; omega
         _ = 2*R := by rw [pow_succ]; dsimp [R]; omega
  have HN : 2^n = 2*R^2 := by
    dsimp [n]
    rw [pow_add,HR]
    change (2*R)*R = 2*R^2
    ring
  have HS : S+2*R = 2*R^2+1 := by
    have H := chain_deficit (by omega : 1≤h) (h-1)
    rw [show h-1+1=h by omega, HR] at H
    change S+2*R = 2^n+1 at H
    rwa [HN] at H
  have Spos : 0<S := by have := chain_big (i := h-1) hh; change 1<S at this; omega
  have Slow : R^2<S := by nlinarith
  have Shigh : S<2*R^2 := by nlinarith
  have pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have mono : (∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  change S * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p at E
  have low : S ≤ 2^U := by
    apply Nat.le_of_mul_le_mul_right (c := ∏ p ∈ P, p) ?_ pos
    calc S * ∏ p ∈ P, p ≤ S * ∏ p ∈ P, (p+1) := Nat.mul_le_mul_left _ mono
         _ = 2^U * ∏ p ∈ P, p := E
  have high : 2^U < 2*S := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ P, p)
    calc 2^U * ∏ p ∈ P, p = S * ∏ p ∈ P, (p+1) := E.symm
         _ < S * (2 * ∏ p ∈ P, p) := Nat.mul_lt_mul_of_pos_left weight Spos
         _ = (2*S) * ∏ p ∈ P, p := by ring
  have Un : U=n := by
    apply le_antisymm
    · by_contra! greater
      have H := Nat.pow_le_pow_right (by decide : 0<2) (show n+1 ≤ U by omega)
      rw [pow_succ,HN] at H
      nlinarith
    · by_contra! smaller
      have H := Nat.pow_le_pow_right (by decide : 0<2) (show U ≤ n-1 by omega)
      have eq : 2^(n-1)=R^2 := by
        have ex : n-1=(h-1)+(h-1) := by dsimp [n]; omega
        rw [ex,pow_add,pow_two]
      rw [eq] at H
      nlinarith
  rw [Un] at E
  have large : ∀ p ∈ P, R<p := by
    intro p hp
    have bound := subset_balance_le (fun q hq => (hP q hq).1.pos) E
      (show ({p}:Finset ℕ) ⊆ P from Finset.singleton_subset_iff.mpr hp)
    simp only [Finset.prod_singleton] at bound
    rw [HN] at bound
    have Rp : R ≤ p := by
      by_contra! small
      have MP := Nat.mul_le_mul_left (2*R) (show p+1 ≤ R by omega)
      have SP := congrArg (fun x : ℕ => x*p) HS
      nlinarith [MP,SP]
    have oddp := (hP p hp).1.odd_of_ne_two (hP p hp).2
    have evenR : Even R := (by decide : Even (2:ℕ)).pow_of_ne_zero (by omega)
    have ne : p≠R := by
      intro eq
      rw [eq] at oddp
      exact (Nat.not_even_iff_odd.mpr oddp) evenR
    omega
  obtain ⟨j,jh,bad⟩ := OMA.CunninghamObstruction.chain_has_composite hh
  exact bad (balanced_chain_primes hh (h-1) (by omega) P hP large E j (by omega))


/-- A finite set of distinct odd primes of weight below two cannot close the
minus Aurifeuillean source using powers of two alone. No graph hypotheses are
assumed: support, square exclusion and the forced chain follow from balance. -/
theorem no_minus_component {u U : ℕ} (hu : Odd u) (hu5 : 5 ≤ u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (weight : (∏ p ∈ P, (1 + 1/(p:ℚ))) < 2)
    (E : (2^u - 2^((u+1)/2) + 1) * ∏ p ∈ P, (p+1) = 2^U * ∏ p ∈ P, p) : False := by
  have pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have ratpos : (0:ℚ) < (∏ p ∈ P, p : ℕ) := by exact_mod_cast pos
  have prod_eq : (∏ p ∈ P, (1 + 1/(p:ℚ))) =
      ((∏ p ∈ P, (p+1) : ℕ):ℚ) / ((∏ p ∈ P, p : ℕ):ℚ) := by
    rw [Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
    push_cast
    field_simp
  rw [prod_eq] at weight
  have bound : (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p := by
    exact_mod_cast (div_lt_iff₀ ratpos).mp weight
  let h := (u+1)/2
  have hh : 3 ≤ h := by dsimp [h]; omega
  have ue : u=h+(h-1) := by obtain ⟨k,hk⟩ := hu; dsimp [h]; omega
  have seed : chain h (h-1) = 2^u - 2^h + 1 := by
    have D := chain_deficit (by omega : 1≤h) (h-1)
    rw [show h-1+1=h by omega,←ue] at D
    have pl : 2^h ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply no_minus_component_nat hh P hP bound
  rw [seed]
  exact E

/-- In a closed minus source component, some odd-core charge is compulsory. -/
theorem minus_component_charge {u U z b : ℕ} (hu : Odd u) (hu5 : 5 ≤ u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (weight : (∏ p ∈ P, (1 + 1/(p:ℚ))) < 2)
    (E : (2^u - 2^((u+1)/2) + 1) * ∏ p ∈ P, (p+1) =
      2^U * z^b * ∏ p ∈ P, p) : 0 < b := by
  by_contra! hb
  have be : b=0 := by omega
  rw [be,pow_zero,mul_one] at E
  exact no_minus_component hu hu5 P hP weight E


end OMA.MinusComponent
#print axioms OMA.MinusComponent.no_minus_component
#print axioms OMA.MinusComponent.minus_component_charge

/-! Source extraction adapts the public NineteenSupplier.binary_component
argument by Rexarrior, using its finite descendant relation with an arbitrary
binary-source divisor. The repeated-prime support arguments follow the public
Graham balance helpers. -/
namespace OMA.MinusSource
open scoped BigOperators
open Finset
open OMA.MinusComponent

def Reach (P : Finset ℕ) (S p : ℕ) : Prop :=
  ∃ r ∈ P, r ∣ S ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r p

noncomputable def descendants (P : Finset ℕ) (S : ℕ) : Finset ℕ := by
  classical
  exact P.filter (Reach P S)

theorem mem_descendants {P : Finset ℕ} {S p : ℕ} :
    p ∈ descendants P S ↔ p ∈ P ∧ Reach P S p := by
  classical
  simp [descendants]

theorem reach_parent {P : Finset ℕ} {S p : ℕ} (h : Reach P S p) :
    p ∣ S ∨ ∃ q ∈ P, Reach P S q ∧ p ∣ q+1 := by
  obtain ⟨r,hr,hd,path⟩ := h
  cases path with
  | refl => exact Or.inl hd
  | tail pre edge =>
    rename_i q
    have hq : q ∈ P := by
      cases pre with
      | refl => exact hr
      | tail _ edge' => exact edge'.1
    exact Or.inr ⟨q,hq,⟨r,hr,hd,pre⟩,edge.2⟩

theorem reach_next {P : Finset ℕ} {S p q : ℕ} (h : Reach P S p)
    (hq : q ∈ P) (hd : q ∣ p+1) : Reach P S q := by
  obtain ⟨r,hr,hd',path⟩ := h
  exact ⟨r,hr,hd',path.tail ⟨hq,hd⟩⟩

theorem prime_dvd_prod_map {q : ℕ} (hq : q.Prime) (f : ℕ → ℕ) : ∀ P : Finset ℕ,
    q ∣ ∏ p ∈ P, f p → ∃ p ∈ P, q ∣ f p := by
  classical
  intro P
  induction P using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; intro h; exact (hq.not_dvd_one h).elim
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp]
    intro h
    rcases hq.dvd_mul.mp h with hq | hP
    · exact ⟨p,Finset.mem_insert_self _ _,hq⟩
    · obtain ⟨r,hr,hd⟩ := ih hP
      exact ⟨r,Finset.mem_insert_of_mem hr,hd⟩

theorem not_dvd_core {q a e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :
    ¬ q ∣ 2^a * 41^e := by
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  · exact hq41 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 41)).mp
      (hq.dvd_of_dvd_pow h))

theorem full_support {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
    (hd : q ∣ (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1))) : q ∈ P := by
  rw [E] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (not_dvd_core hq hq2 hq41 h).elim
  · obtain ⟨p,hp,hqp⟩ := prime_dvd_prod hq P h
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]

theorem full_squarefree {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :
    ¬ q*q ∣ (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) := by
  intro hd
  have hqP := full_support hP E hq hq2 hq41 ((dvd_mul_right q q).trans hd)
  rw [E,←Finset.mul_prod_erase P (fun p => p) hqP,mul_left_comm] at hd
  have H : q ∣ (2^(a+1)*41^e)*(∏ p ∈ P.erase q, p) :=
    Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  rcases hq.dvd_mul.mp H with h | h
  · exact not_dvd_core hq hq2 hq41 h
  · obtain ⟨p,hp,hqp⟩ := prime_dvd_prod hq (P.erase q) h
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hP p (Finset.mem_of_mem_erase hp)).1).mp hqp
    exact Finset.ne_of_mem_erase hp eq.symm

theorem factorization_simple_prod {A : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (q : ℕ) :
    (∏ p ∈ A, p).factorization q = if q ∈ A then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hA p hp).ne_zero)]
  calc ∑ p ∈ A, p.factorization q = ∑ p ∈ A, if p=q then 1 else 0 := by
         apply Finset.sum_congr rfl
         intro p hp
         by_cases H : p=q
         · subst q; simp [(hA p hp).factorization_self]
         · have hz : p.factorization q=0 := by
             by_contra hn
             exact H ((hA p hp).eq_of_factorization_pos hn)
           simp [H,hz]
       _ = _ := by simp

theorem zero_charge_component {a e S : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h41P : 41 ∉ P)
    (E : (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p))
    (hS : 0<S) (hSd : S ∣ 2^a+1) (hS41 : ¬41 ∣ S)
    (free : ∀ p ∈ descendants P S, ¬41 ∣ p+1) :
    ∃ U, S*(∏ p ∈ descendants P S, (p+1)) = 2^U*(∏ p ∈ descendants P S, p) := by
  classical
  let A := descendants P S
  let X := S * ∏ p ∈ A, (p+1)
  have sub : A ⊆ P := fun p hp => (mem_descendants.mp hp).1
  have hA : ∀ p ∈ A, p.Prime := fun p hp => (hP p (sub hp)).1
  have Xpos : 0<X := Nat.mul_pos hS (Finset.prod_pos (fun p _ => Nat.succ_pos p))
  have Appos : 0 < ∏ p ∈ A, p := Finset.prod_pos (fun p hp => (hA p hp).pos)
  have Xdiv : X ∣ (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) :=
    mul_dvd_mul (hSd.trans (dvd_mul_right _ _))
      (Finset.prod_dvd_prod_of_subset A P (fun p => p+1) sub)
  have no41 : ¬41 ∣ X := by
    intro hd
    rcases (show Nat.Prime 41 by decide).dvd_mul.mp hd with h | h
    · exact hS41 h
    · obtain ⟨p,hp,hd⟩ := prime_dvd_prod_map (by decide : Nat.Prime 41) (fun p => p+1) A h
      exact free p hp hd
  have memb (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :
      q ∣ X ↔ q ∈ A := by
    constructor
    · intro hd
      have qP := full_support hP E hq hq2 hq41 (hd.trans Xdiv)
      apply mem_descendants.mpr
      refine ⟨qP,?_⟩
      rcases hq.dvd_mul.mp hd with hs | hp
      · exact ⟨q,qP,hs,Relation.ReflTransGen.refl⟩
      · obtain ⟨p,hp,hd⟩ := prime_dvd_prod_map hq (fun p => p+1) A hp
        exact reach_next (mem_descendants.mp hp).2 qP hd
    · intro hqA
      rcases reach_parent (mem_descendants.mp hqA).2 with hs | ⟨p,hp,reach,hd⟩
      · exact hs.mul_right _
      · have hpA : p ∈ A := mem_descendants.mpr ⟨hp,reach⟩
        exact (hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hpA)).mul_left _
  have powq (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
      X.factorization q = if q ∈ A then 1 else 0 := by
    by_cases hq41 : q=41
    · subst q
      have hn : 41 ∉ A := fun hm => h41P (sub hm)
      simp [Nat.factorization_eq_zero_of_not_dvd no41,hn]
    by_cases hm : q ∈ A
    · have h1 : 1 ≤ X.factorization q := by
        apply (hq.pow_dvd_iff_le_factorization Xpos.ne').mp
        simpa using (memb q hq hq2 hq41).mpr hm
      have h2 : ¬2 ≤ X.factorization q := by
        intro ht
        apply full_squarefree hP E hq hq2 hq41
        rw [←pow_two]
        exact ((hq.pow_dvd_iff_le_factorization Xpos.ne').mpr ht).trans Xdiv
      simp [hm]
      omega
    · simp [hm,Nat.factorization_eq_zero_of_not_dvd (fun hd => hm ((memb q hq hq2 hq41).mp hd))]
  refine ⟨X.factorization 2,?_⟩
  change X = _
  apply Nat.eq_of_factorization_eq Xpos.ne' (by positivity)
  intro q
  rw [Nat.factorization_mul (a := 2^X.factorization 2) (by positivity) Appos.ne',
    Finsupp.add_apply,Nat.prime_two.factorization_pow,factorization_simple_prod hA]
  by_cases hq2 : q=2
  · subst q
    have hn : 2 ∉ A := fun hm => (hP 2 (sub hm)).2 rfl
    simp [hn]
  have hz : (Finsupp.single 2 (X.factorization 2)) q=0 := by simp [Ne.symm hq2]
  rw [hz,zero_add]
  by_cases hq : q.Prime
  · exact powq q hq hq2
  have hn : q ∉ A := fun hm => hq (hA q hm)
  simp [Nat.factorization_eq_zero_of_not_prime _ hq,hn]

theorem full_weight_nat {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p)) :
    (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p := by
  have Ap : 0 < ∏ p ∈ P, (p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have core : 2^a*41^e < (2^a+1)*(41^e+1) := by
    have ha : 0 < 2^a := by positivity
    have he : 0 < 41^e := by positivity
    nlinarith
  have H := Nat.mul_lt_mul_of_pos_right core Ap
  rw [E,pow_succ] at H
  apply Nat.lt_of_mul_lt_mul_left (a := 2^a*41^e)
  convert H using 1
  ring

theorem subset_weight_nat {P A : Finset ℕ}
    (_positive : ∀ p ∈ P, 0<p) (sub : A ⊆ P)
    (weight : (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p) :
    (∏ p ∈ A, (p+1)) < 2 * ∏ p ∈ A, p := by
  have restle : (∏ p ∈ P \ A, p) ≤ ∏ p ∈ P \ A, (p+1) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ P \ A, p)
  calc (∏ p ∈ A, (p+1)) * (∏ p ∈ P \ A, p)
      ≤ (∏ p ∈ A, (p+1)) * (∏ p ∈ P \ A, (p+1)) := Nat.mul_le_mul_left _ restle
    _ = ∏ p ∈ P, (p+1) := by rw [mul_comm]; exact Finset.prod_sdiff sub
    _ < 2 * ∏ p ∈ P, p := weight
    _ = (2 * ∏ p ∈ A, p) * (∏ p ∈ P \ A, p) := by rw [←Finset.prod_sdiff sub]; ring

theorem rat_weight_of_nat {P : Finset ℕ} (positive : ∀ p ∈ P, 0<p)
    (weight : (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p) :
    (∏ p ∈ P, (1+1/(p:ℚ))) < 2 := by
  have pos : 0 < ∏ p ∈ P, p := Finset.prod_pos positive
  have rp : (0:ℚ) < (∏ p ∈ P, p : ℕ) := by exact_mod_cast pos
  have eq : (∏ p ∈ P, (1+1/(p:ℚ))) =
      ((∏ p ∈ P, (p+1) : ℕ):ℚ) / ((∏ p ∈ P, p : ℕ):ℚ) := by
    rw [Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p:ℚ) ≠ 0 := by exact_mod_cast (positive p hp).ne'
    push_cast
    field_simp
  rw [eq]
  apply (div_lt_iff₀ rp).mpr
  exact_mod_cast weight

theorem minus_source_divides {u : ℕ} (hu : Odd u) (hu1 : 1≤u) :
    2^u - 2^((u+1)/2) + 1 ∣ 2^(2*u)+1 := by
  let h := (u+1)/2
  have he : h*2=u+1 := by obtain ⟨k,hk⟩ := hu; dsimp [h]; omega
  have hl : h≤u := by dsimp [h]; omega
  have pl : 2^h ≤ 2^u := Nat.pow_le_pow_right (by decide) hl
  have Z : (((2^u-2^h+1):ℕ):ℤ) * (((2^u+2^h+1):ℕ):ℤ) = (2:ℤ)^(2*u)+1 := by
    simp only [Nat.cast_add,Nat.cast_sub pl,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have sq : ((2:ℤ)^h)^2 = 2*(2:ℤ)^u := by
      rw [←pow_mul,he,pow_succ]
      ring
    have su : (2:ℤ)^(2*u)=((2:ℤ)^u)^2 := by rw [mul_comm 2 u,pow_mul]
    rw [su]
    nlinarith [sq]
  refine ⟨2^u+2^h+1,?_⟩
  exact_mod_cast Z.symm

theorem forced_minus_donor {u e : ℕ} (hu : Odd u) (hu5 : 5≤u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h41P : 41 ∉ P)
    (no41 : ¬41 ∣ 2^(2*u)+1)
    (E : (2^(2*u)+1)*(41^e+1)*(∏ p ∈ P, (p+1)) =
      2^(2*u+1)*41^e*(∏ p ∈ P, p)) :
    ∃ p ∈ descendants P (2^u - 2^((u+1)/2) + 1), 41 ∣ p+1 := by
  classical
  by_contra! free
  let S := 2^u - 2^((u+1)/2) + 1
  have Sd : S ∣ 2^(2*u)+1 := minus_source_divides hu (by omega)
  have Spos : 0<S := by dsimp [S]; omega
  have S41 : ¬41 ∣ S := fun hd => no41 (hd.trans Sd)
  obtain ⟨U,comp⟩ := zero_charge_component hP h41P E Spos Sd S41 free
  have sub : descendants P S ⊆ P := fun p hp => (mem_descendants.mp hp).1
  have small := subset_weight_nat (fun p hp => (hP p hp).1.pos) sub (full_weight_nat hP E)
  have rat := rat_weight_of_nat (fun p hp => (hP p (sub hp)).1.pos) small
  exact no_minus_component hu hu5 (descendants P S)
    (fun p hp => hP p (sub hp)) rat comp

theorem no41_binary {a : ℕ} (ha : a%20≠10) : ¬41 ∣ 2^a+1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) 41).mpr hd
  push_cast at hz
  rw [pow_eq_pow_mod a (by decide : (2:ZMod 41)^20=1)] at hz
  have cert : ∀ r : Fin 20, (2:ZMod 41)^r.val+1=0 → r.val=10 := by decide +kernel
  exact ha (cert ⟨a%20,Nat.mod_lt _ (by decide)⟩ hz)

/-- A restriction directly on the repeated-41 balance. The displayed ordinary
prime is reachable from an actual divisor of the minus source and contributes
at least one factor of41 through its successor. -/
theorem full41_minus_donor {a e : ℕ} (ha : a%4=2) (ha10 : 10≤a) (ha20 : a%20≠10)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h41P : 41 ∉ P)
    (E : (2^a+1)*(41^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p)) :
    ∃ p ∈ descendants P (2^(a/2) - 2^((a/2+1)/2) + 1), 41 ∣ p+1 := by
  have hu : Odd (a/2) := ⟨a/4,by omega⟩
  have ae : a=2*(a/2) := by omega
  apply forced_minus_donor hu (by omega) P hP h41P
  · have no := no41_binary ha20
    simpa only [←ae] using no
  · simpa only [←ae] using E


end OMA.MinusSource
#print axioms OMA.MinusSource.full41_minus_donor
