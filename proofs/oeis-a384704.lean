import OMAStatements.S_oeis_a384704

/- Counterexample discovered by the earlier Astra run for @CubeJerry.
   Row 119, column 33. The review proof evaluates the canonical width profile
   by its sorted nonzero events and eliminates all admissible odd inputs. -/

namespace OMA.S_oeis_a384704


theorem rowLen_spec (n j : ℕ) : j ≤ rowLen n ↔ j*(j+1) ≤ 2*n := by
  unfold rowLen
  have hs := Nat.sqrt_le' (n := 8*n+1)
  have ht := Nat.lt_succ_sqrt' (n := 8*n+1)
  constructor
  · intro h
    have h' : 2*j+1 ≤ Nat.sqrt (8*n+1) := by
      have h1 : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by simp)
      omega
    nlinarith [Nat.mul_self_le_mul_self h']
  · intro h
    by_contra! hf
    have h' : Nat.sqrt (8*n+1)+1 ≤ 2*j+1 := by omega
    nlinarith [Nat.mul_self_le_mul_self h']

theorem even_event (n t : ℕ) (ht : 0 < t) (hin : t ≤ n) :
    2*t ∣ n-t ↔ ∃ d, d%2=1 ∧ n=t*d := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨2*a+1, by omega, ?_⟩
    have := Nat.sub_add_cancel hin
    nlinarith
  · rintro ⟨d,hd,rfl⟩
    refine ⟨d/2, ?_⟩
    have h : d=2*(d/2)+1 := by omega
    rw [h] at hin ⊢
    simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
    omega

def boundN : ℕ := 2*131^6*5^16

theorem pair_bounds (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (h : p^6*q^16 ≤ boundN) : p ≤ 574 ∧ q ≤ 21 := by
  constructor
  · by_contra! hh
    have := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 575 ≤ p) 6)
      (Nat.pow_le_pow_left hq 16)
    norm_num [boundN] at *
    omega
  · by_contra! hh
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hp 6)
      (Nat.pow_le_pow_left (by omega : 22 ≤ q) 16)
    norm_num [boundN] at *
    omega

theorem least_even
    (hw : oddDiv boundN = 119 ∧ parts boundN = 33)
    (exclude : ∀ k ≤ boundN, oddDiv k = 119 → parts k = 33 → k % 2 = 0) :
    ¬ Odd (T 119 33) := by
  classical
  have ex : ∃ k, 1 ≤ k ∧ oddDiv k = 119 ∧ parts k = 33 :=
    ⟨boundN, by decide, hw⟩
  rw [T, dif_pos ex]
  have hm := Nat.find_min' ex (show 1 ≤ boundN ∧ _ from ⟨by decide,hw⟩)
  have hs := Nat.find_spec ex
  have he := exclude _ hm hs.2.1 hs.2.2
  rintro ⟨a,ha⟩
  omega

end OMA.S_oeis_a384704


namespace A384704Review

theorem odd_shape (n : ℕ) (hn : n % 2 = 1) (hc : n.divisors.card = 119) :
    (∃ p ∈ n.primeFactors, n = p^118) ∨
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ n = p^6*q^16 := by
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0] at hc
  let f := fun p => n.factorization p + 1
  let s := n.primeFactors
  change s.prod f = 119 at hc
  have large (p) (hp : p ∈ s) : 1 < f p := by
    have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    dsimp [f]
    omega
  have split (a b : ℕ) (hh : a*b = 119) (ha : 1 < a) :
      (a=119 ∧ b=1) ∨ (a=7 ∧ b=17) ∨ (a=17 ∧ b=7) := by
    have hd : a ∈ (119 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨b,hh.symm⟩,by decide⟩
    rw [show (119 : ℕ).divisors = {1,7,17,119} by decide] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨p,hp⟩ : s.Nonempty := by
    by_contra! h
    simp [h] at hc
  have rem := Finset.mul_prod_erase s f hp
  rw [hc] at rem
  have hpow := (Nat.prod_primeFactors_pow_factorization hn0).symm
  change s.prod (fun p => p ^ n.factorization p) = n at hpow
  have empty_of_one (t : Finset ℕ) (hsub : t ⊆ s) (h : t.prod f = 1) : t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he : f x = 1 := Finset.prod_eq_one_iff.mp h x hx
    have := large x (hsub hx)
    omega
  rcases split _ _ rem (large p hp) with h|h
  · have ht := empty_of_one _ (Finset.erase_subset _ _) h.2
    have hs := Finset.insert_erase hp
    rw [ht] at hs
    have hfp : n.factorization p = 118 := by have := h.1; dsimp [f] at this; omega
    exact Or.inl ⟨p,hp,by simpa [← hs,hfp] using hpow.symm⟩
  · let t := s.erase p
    obtain ⟨q,hq⟩ : t.Nonempty := by
      by_contra! ht
      change _ ∨ _ at h
      have hx : t.prod f = 1 := by simp [ht]
      rcases h with h|h
      · exact (by decide : (1:ℕ) ≠ 17) (hx.symm.trans h.2)
      · exact (by decide : (1:ℕ) ≠ 7) (hx.symm.trans h.2)
    have hq' := Finset.mem_erase.mp hq
    have rq := Finset.mul_prod_erase t f hq
    have ⟨qe,rest⟩ : f q = t.prod f ∧ (t.erase q).prod f = 1 := by
      have hprime : (t.prod f).Prime := by
        rcases h with h|h <;> rw [show t.prod f = _ from h.2] <;> decide
      have fac := (Nat.dvd_prime hprime).mp (show f q ∣ t.prod f from ⟨_,rq.symm⟩)
      have big := large q hq'.2
      have eq : f q = t.prod f := fac.resolve_left (by omega)
      exact ⟨eq,by nlinarith⟩
    have ht := empty_of_one _ ((Finset.erase_subset q t).trans (Finset.erase_subset p s)) rest
    have ht' := Finset.insert_erase hq
    rw [ht] at ht'
    have hs := Finset.insert_erase hp
    change insert p t = s at hs
    rw [← ht'] at hs
    simp [← hs,Ne.symm hq'.1] at hpow
    right
    rcases h with h|h
    · refine ⟨p,hp,q,hq'.2,Ne.symm hq'.1,?_⟩
      have h1 := h.1
      have h2 := qe.trans h.2
      dsimp [f] at h1 h2
      simpa [show n.factorization p = 6 by omega,show n.factorization q = 16 by omega] using hpow.symm
    · refine ⟨q,hq'.2,p,hp,hq'.1,?_⟩
      have h1 := h.1
      have h2 := qe.trans h.2
      dsimp [f] at h1 h2
      simpa [show n.factorization p = 16 by omega,show n.factorization q = 6 by omega,Nat.mul_comm] using hpow.symm

end A384704Review


namespace OMA.S_oeis_a384704

def starts (prev : ℤ) : List ℤ → ℕ
  | [] => 0
  | x::xs => (if prev=0 ∧ x≠0 then 1 else 0) + starts x xs

def changes (prev : ℤ) : List ℤ → ℕ
  | [] => 0
  | x::xs => (if (prev=0 ↔ x=0) then 0 else 1) + changes x xs

theorem indexed_starts (prev : ℤ) (xs : List ℤ) :
    ((List.range xs.length).filter fun i => xs.getD i 0 ≠ 0 ∧
      (if i=0 then prev else xs.getD (i-1) 0) = 0).length = starts prev xs := by
  induction xs generalizing prev with
  | nil => simp [starts]
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    simp only [starts, List.getD_cons_zero, ↓reduceIte]
    have he : (fun a : ℕ => decide ((x::xs).getD (a+1) 0 ≠ 0 ∧
        (if a+1=0 then prev else (x::xs).getD (a+1-1) 0)=0)) =
        (fun i => decide (xs.getD i 0 ≠ 0 ∧ (if i=0 then x else xs.getD (i-1) 0)=0)) := by
      funext i
      cases i <;> simp [List.getD]
    simp_all [Function.comp_def, and_comm]
    split <;> simp_all [Nat.add_comm]

theorem starts_append_one (x y : ℤ) (xs : List ℤ) :
    starts x (xs ++ [y]) = starts x xs +
      (if xs.getLastD x = 0 ∧ y ≠ 0 then 1 else 0) := by
  induction xs generalizing x with
  | nil => simp [starts]
  | cons a xs ih => simp only [List.cons_append,starts,ih,List.getLastD_cons,Nat.add_assoc]

theorem mirror_starts (prev : ℤ) (xs : List ℤ) :
    starts prev (xs ++ xs.reverse ++ [prev]) = changes prev xs := by
  induction xs generalizing prev with
  | nil => simp [starts,changes]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.cons_append, starts, changes]
    rw [← List.append_assoc xs xs.reverse [x]]
    rw [starts_append_one,ih]
    simp only [List.getLastD_concat]
    by_cases a : prev=0 <;> by_cases b : x=0 <;> simp [a,b,Nat.add_comm]

theorem parts_as_changes (n : ℕ) : parts n =
    changes 0 ((List.range (rowLen n)).map fun i => W n (i+1)) := by
  have hh := indexed_starts 0 (profile n)
  unfold parts
  convert hh.trans ?_ using 1
  · congr 2
    funext i
    by_cases h : i=0 <;> simp [h]
  · have h := mirror_starts 0 ((List.range (rowLen n)).map fun i => W n (i+1))
    rw [starts_append_one] at h
    simpa [profile] using h

end OMA.S_oeis_a384704


namespace OMA.S_oeis_a384704

def sign (j : ℕ) : ℤ := if j % 2 = 1 then 1 else -1

def sweep (height : ℤ) : List ℕ → ℕ
  | [] => 0
  | j::js =>
    let h := height + sign j
    (if (height=0 ↔ h=0) then 0 else 1) + sweep h js

theorem increment (n k : ℕ) : W n (k+1) =
    W n k + if A237048 n (k+1) ≠ 0 then sign (k+1) else 0 := by
  rw [W, Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]
  unfold W sign A237048
  congr 1
  by_cases h : (k+1)%2=1
  · have he : Even (k+1+1) := ⟨(k+1+1)/2,by omega⟩
    simp [h,he.neg_one_pow]
  · have ho : Odd (k+1+1) := ⟨(k+1+1)/2,by omega⟩
    simp [h,ho.neg_one_pow]

theorem sparse_widths (n k l : ℕ) :
    changes (W n k) ((List.range' (k+1) l).map (W n)) =
    sweep (W n k) ((List.range' (k+1) l).filter fun j => A237048 n j ≠ 0) := by
  induction l generalizing k with
  | zero => simp [changes,sweep]
  | succ l ih =>
    rw [List.range'_succ,List.map_cons,changes,ih]
    by_cases h : A237048 n (k+1)=0
    · simp [h,increment n k]
    · simp [h,sweep,increment n k]

theorem parts_sparse (n : ℕ) : parts n =
    sweep 0 ((List.range' 1 (rowLen n)).filter fun j => A237048 n j ≠ 0) := by
  rw [parts_as_changes]
  have h := sparse_widths n 0 (rowLen n)
  have hz : W n 0 = 0 := by simp [W]
  simpa [hz,List.range_eq_range',List.range'_succ_left,List.map_map,Function.comp_def] using h

theorem event_iff (n j : ℕ) (hj : 1 ≤ j) (hlim : j ≤ rowLen n) :
    A237048 n j ≠ 0 ↔ (j%2=1 ∧ j ∣ n) ∨ ∃ d, d%2=1 ∧ d ∣ n ∧ j=2*n/d := by
  have hlim' := (rowLen_spec n j).mp hlim
  by_cases h : j%2=1
  · simp only [A237048,h,↓reduceIte]
    constructor
    · intro hh
      exact Or.inl (by split at hh <;> simp_all)
    · rintro (hh|⟨d,hd,⟨s,hs⟩,he⟩)
      · simp [hh]
      · have hd0 : 0 < d := by omega
        have hx : 2*n / d = 2*s := by rw [hs,show 2*(d*s) = (2*s)*d by ring,Nat.mul_div_cancel _ hd0]
        omega
  · have hj2 : j = 2*(j/2) := by omega
    have hin : j/2 ≤ n := by nlinarith [Nat.div_mul_le_self j 2]
    simp only [A237048,h,↓reduceIte,false_and,false_or]
    have eq : (if j ∣ n - j / 2 then (1:ℤ) else 0) ≠ 0 ↔ j ∣ n - j/2 := by split <;> rename_i hh <;> simp [hh]
    rw [eq]
    nth_rw 1 [hj2]
    rw [even_event n (j/2) (by omega) hin]
    constructor
    · rintro ⟨d,hd,he⟩
      have hd0 : 0 < d := by omega
      refine ⟨d,hd,⟨j/2,by simpa [Nat.mul_comm] using he⟩,?_⟩
      rw [he,← Nat.mul_assoc,Nat.mul_div_cancel _ hd0]
      exact hj2
    · rintro ⟨d,hd,⟨s,hs⟩,he⟩
      have hd0 : 0 < d := by omega
      have hx : 2*n/d = 2*s := by
        rw [hs,show 2*(d*s) = (2*s)*d by ring,Nat.mul_div_cancel _ hd0]
      exact ⟨d,hd,by rw [show j/2=s by omega,hs,Nat.mul_comm]⟩

end OMA.S_oeis_a384704


namespace OMA.S_oeis_a384704

def powers (p q : ℕ) : List ℕ :=
  (List.range 7).flatMap fun a => (List.range 17).map fun b => p^a*q^b

theorem powers_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d : ℕ) :
    d ∈ powers p q ↔ d ∣ p^6*q^16 := by
  simp only [powers,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q (by omega))
  · intro hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨a,ha,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    exact ⟨a,by omega,b,by omega,he.symm⟩

def points (n : ℕ) (ds : List ℕ) : List ℕ :=
  (((ds ++ ds.map (fun d => 2*n/d)).filter fun j => 1 ≤ j ∧ j*(j+1) ≤ 2*n).dedup).insertionSort (· ≤ ·)

theorem by_points (n : ℕ) (ds : List ℕ)
    (hds : ∀ d, d ∈ ds ↔ d%2=1 ∧ d ∣ n) :
    parts n = sweep 0 (points n ds) := by
  rw [parts_sparse]
  congr 1
  let xs := (List.range' 1 (rowLen n)).filter fun j => A237048 n j ≠ 0
  change xs = _
  have hlt : xs.Pairwise (· < ·) := (List.pairwise_lt_range' (s := 1) (n := rowLen n) 1).filter _
  have hnd : (points n ds).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hlt.imp Nat.le_of_lt) (List.pairwise_insertionSort _ _)
  apply (List.perm_ext_iff_of_nodup (hlt.imp Nat.ne_of_lt) hnd).mpr
  intro j
  simp only [xs,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,points,List.mem_insertionSort,
    List.mem_dedup,List.mem_append,List.mem_map,hds]
  by_cases lo : 1 ≤ j <;> by_cases hi : j ≤ rowLen n
  · have := event_iff n j lo hi
    have := (rowLen_spec n j).mp hi
    simp_all only [true_and,and_true]
    grind
  all_goals have := rowLen_spec n j; grind

theorem odd_grid_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : Odd (p^6*q^16)) (d : ℕ) :
    d ∈ powers p q ↔ d%2=1 ∧ d ∣ p^6*q^16 := by
  rw [powers_spec hp hq]
  exact ⟨fun h => ⟨Nat.odd_iff.mp (hm.of_dvd_nat h),h⟩,And.right⟩

theorem twice_odd_spec (m d : ℕ) (hm : Odd m) :
    d ∣ m ↔ d%2=1 ∧ d ∣ 2*m := by
  constructor
  · intro h
    exact ⟨Nat.odd_iff.mp (hm.of_dvd_nat h),h.trans (dvd_mul_left m 2)⟩
  · rintro ⟨hd,h⟩
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)).dvd_of_dvd_mul_left h

end OMA.S_oeis_a384704


namespace OMA.S_oeis_a384704


def gridParts (n p q : ℕ) := sweep 0 (points n (powers p q))

def scanCell (q : ℕ) (p : Fin 575) : Bool :=
  if p.val.Prime && p.val%2 == 1 && p.val != q && p.val^6*q^16 ≤ boundN then
    gridParts (p.val^6*q^16) p.val q != 33
  else true

private theorem witnessOddDivisors (d : ℕ) :
    d ∈ powers 131 5 ↔ d%2=1 ∧ d ∣ boundN := by
  have h : Odd (131^6*5^16 : ℕ) := Nat.odd_iff.mpr (by decide)
  have e := (powers_spec (p:=131) (q:=5) (by decide) (by decide) d).trans
    (twice_odd_spec _ d h)
  exact e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem witnessParts : parts boundN = 33 :=
  (by_points boundN (powers 131 5) witnessOddDivisors).trans
    (show sweep 0 (points boundN (powers 131 5)) = 33 by decide +kernel)

theorem witnessDiv : oddDiv boundN = 119 := by
  have eq : (Nat.divisors boundN).filter (fun d => d%2=1) = (powers 131 5).toFinset := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors,List.mem_toFinset,witnessOddDivisors]
    have : boundN ≠ 0 := by decide
    tauto
  exact (congrArg Finset.card eq).trans (show (powers 131 5).toFinset.card = 119 by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test3 : ∀ p, scanCell 3 p = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test5 : ∀ p, scanCell 5 p = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test7 : ∀ p, scanCell 7 p = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test11 : ∀ p, scanCell 11 p = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test13 : ∀ p, scanCell 13 p = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test17 : ∀ p, scanCell 17 p = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test19 : ∀ p, scanCell 19 p = true := by decide +kernel

theorem excludeOdd (k : ℕ) (hk : k ≤ boundN) (hc : oddDiv k = 119) (hs : parts k = 33) :
    k % 2 = 0 := by
  by_contra hn
  have ho : k%2=1 := by omega
  have heq : k.divisors.filter (fun d => d%2=1) = k.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    exact Nat.odd_iff.mp ((Nat.odd_iff.mpr ho).of_dvd_nat (Nat.mem_divisors.mp hd).1)
  rw [oddDiv,heq] at hc
  have primeOdd {p : ℕ} (h : p ∈ k.primeFactors) : p.Prime ∧ p%2=1 ∧ 3 ≤ p := by
    have hpr := Nat.prime_of_mem_primeFactors h
    have hodd := Nat.odd_iff.mp ((Nat.odd_iff.mpr ho).of_dvd_nat (Nat.dvd_of_mem_primeFactors h))
    exact ⟨hpr,hodd,by have := hpr.two_le; omega⟩
  rcases A384704Review.odd_shape k ho hc with ⟨p,hp,he⟩|⟨p,hp,q,hq,hpq,he⟩
  · have hbig := Nat.pow_le_pow_left (primeOdd hp).2.2 118
    rw [he] at hk
    have := (show boundN < 3^118 by decide)
    omega
  · have pp := primeOdd hp
    have qq := primeOdd hq
    rw [he] at hk hs ho
    have ⟨pb,qb⟩ := pair_bounds _ _ pp.2.2 qq.2.2 hk
    let i : Fin 575 := ⟨p,by omega⟩
    have prime_cases : ∀ j : Fin 22, j.val.Prime → 3 ≤ j.val →
        j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 ∨ j.val=17 ∨ j.val=19 := by decide
    have t : scanCell q i = true := by
      rcases prime_cases ⟨q,by omega⟩ qq.1 qq.2.2 with h|h|h|h|h|h|h <;>
        change q = _ at h <;> subst q
      exacts [test3 i,test5 i,test7 i,test11 i,test13 i,test17 i,test19 i]
    have e := by_points _ (powers p q) (odd_grid_spec pp.1 qq.1 (Nat.odd_iff.mpr ho))
    change parts (p^6*q^16) = gridParts _ _ _ at e
    simp [scanCell,i,pp.1,pp.2.1,hpq,hk,← e,hs] at t

theorem counterexample : ¬ Odd (T 119 33) :=
  least_even ⟨witnessDiv,witnessParts⟩ excludeOdd

end OMA.S_oeis_a384704


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384704.main) := by
  intro h
  exact OMA.S_oeis_a384704.counterexample (h.1 119 33 (by decide) (by decide))
