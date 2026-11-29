import OMAReductions.R_OeisA92243_conjecture3_R1
/-! Prime-gap upper-bound certificate. The state induction adapts hafidh561’s merged PR #43428 (Apache-2.0). The modified sieve and its soundness lemmas adapt Dolcruz’s merged A262403 proof, which adapts Neal Patel’s A262995 refutation. -/
/-
Modified bitmask sieve; original Lean sieve by Neal Patel, as adapted by @Dolcruz.
  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.) The packed sieve and its correctness argument were adapted from
proofs/OeisA262403.conjecture_1.R1.H1.lean (Dolcruz), itself adapted
from the A262446 and A262999 certificates credited there.
This version changes the sieve range and uses it to enumerate consecutive
primes and check the A092243 score, rather than to answer prime-count queries.
-/
namespace A262403Certificate
/- ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/- ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega
def smallSieve : ℕ := sieveW 0 4000 (List.range' 2 62)

theorem testBit_smallSieve {i : ℕ} (hi : i < 4000) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 62, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 4000 → p ∈ List.range' 2 62 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 62, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 4000) _ hall h2, zero_add]


/-- The primes below `4000`. -/
def ds : List ℕ := (List.range 4000).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 4000).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 4000 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `4000 ^ 2`. -/
def NMax : ℕ := 4000 * 4000

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]




private def primes4000 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989]
private theorem primes4000_eq : primes4000 = ds := by decide +kernel

end A262403Certificate

open OeisA92243

namespace OMA.PrimeGapUpper

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.score + ((gap : ℤ) - s.gap).sign⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = s.score

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index+1) = b - s.last := by simp [OeisA92243.primeGap, hn, hl]
  exact ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, by simp [next, score_succ hi, hgap, hg, ha]⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩




def Safe (b : ℕ) (s : State) : Prop :=
  Valid b s ∧ ∀ i ≤ s.index, a i ≤ 877

def scanBound (mask lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → Option State
  | 0, _, i, last, gap, score => some ⟨i, last, gap, score⟩
  | k+1, b, i, last, gap, score =>
    if mask.testBit (b-lo) then
      let g := b-last
      let t := score + ((g : ℤ) - (gap : ℤ)).sign
      if t ≤ 877 then scanBound mask lo k (b+2) (i+1) b g t else none
    else scanBound mask lo k (b+2) i last gap score

lemma safe_valid (k b : ℕ) (s t : State) (hs : Safe b s) (hodd : Odd b)
    (hlo : 5 ≤ b) (hbound : b+2*k ≤ 15500001)
    (mask lo : ℕ) (hbase : lo ≤ b)
    (hP : ∀ i, lo ≤ i → i < b+2*k → (mask.testBit (i-lo) = true ↔ i.Prime))
    (hscan : scanBound mask lo k b s.index s.last s.gap s.score = some t) :
    Safe (b+2*k) t := by
  induction k generalizing b s with
  | zero =>
    have h : s = t := Option.some.inj hscan
    simpa [← h] using hs
  | succ k ih =>
    obtain ⟨j, hj⟩ := hodd
    have heven : ¬ (b+1).Prime := by
      intro hp
      obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hn : Odd (b+2) := ⟨j+1, by omega⟩
    have he : b+2*(k+1) = b+2+2*k := by omega
    have hlt : b < 15500000 := by omega
    rw [he]
    by_cases hp : b.Prime
    · have hv := valid_next hs.1 hp
      simp only [scanBound, (hP b hbase (by omega)).mpr hp, if_true] at hscan
      split at hscan
      next hgood =>
        have hsafe : Safe (b+2) (next s b) := by
          refine ⟨valid_skip hv heven, ?_⟩
          intro i hi
          by_cases hle : i ≤ s.index
          · exact hs.2 i hle
          · have heq : i = (next s b).index := by
              simp only [next] at hi ⊢
              omega
            rw [heq, hv.2.2.2.2]
            exact hgood
        exact ih (b+2) (next s b) hsafe hn (by omega) (by omega) (by omega) (fun i h1 h2 => hP i h1 (by omega)) hscan
      next => contradiction
    · have hno : mask.testBit (b-lo) = false := Bool.eq_false_iff.mpr (mt (hP b hbase (by omega)).mp hp)
      simp only [scanBound, hno, Bool.false_eq_true, if_false] at hscan
      exact ih (b+2) s ⟨valid_skip (valid_skip hs.1 hp) heven, hs.2⟩ hn
        (by omega) (by omega) (by omega) (fun i h1 h2 => hP i h1 (by omega)) hscan


lemma packed_advance {b k : ℕ} {s t : State} (hs : Safe b s) (ho : Odd b)
    (hl : 5 ≤ b) (hb : b+2*k ≤ 15500001)
    (hscan : scanBound (A262403Certificate.sieveW b (2*k) A262403Certificate.primes4000)
      b k b s.index s.last s.gap s.score = some t) : Safe (b+2*k) t := by
  apply safe_valid k b s t hs ho hl hb _ b (by omega) ?_ hscan
  intro i h₁ h₂
  rw [A262403Certificate.primes4000_eq]
  have h := A262403Certificate.testBit_sieveW_ds
    (lo := b) (S := 2*k) (by unfold A262403Certificate.NMax; omega) (i-b) (by omega)
  simpa [Nat.add_sub_of_le h₁] using h

lemma initial : Safe 7 ⟨2,5,2,1⟩ := by
  have h : Valid 6 ⟨2,5,2,1⟩ := by
    refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2⟩
    simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  refine ⟨valid_skip h (by decide), ?_⟩
  intro i hi
  change i ≤ 2 at hi
  interval_cases i <;> simp [OeisA92243.a_0, OeisA92243.a_1, OeisA92243.a_2]

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 10000000 in
section

private theorem block1 : Safe 16391 ⟨1899, 16381, 12, 35⟩ := by
  refine packed_advance (k := 8192) initial ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block2 : Safe 32775 ⟨3512, 32771, 22, 37⟩ := by
  refine packed_advance (k := 8192) block1 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block3 : Safe 49159 ⟨5051, 49157, 18, 32⟩ := by
  refine packed_advance (k := 8192) block2 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block4 : Safe 65543 ⟨6543, 65539, 2, 38⟩ := by
  refine packed_advance (k := 8192) block3 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block5 : Safe 81927 ⟨8008, 81919, 18, 53⟩ := by
  refine packed_advance (k := 8192) block4 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block6 : Safe 98311 ⟨9438, 98299, 2, 66⟩ := by
  refine packed_advance (k := 8192) block5 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block7 : Safe 114695 ⟨10847, 114691, 2, 51⟩ := by
  refine packed_advance (k := 8192) block6 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block8 : Safe 131079 ⟨12250, 131071, 8, 68⟩ := by
  refine packed_advance (k := 8192) block7 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block9 : Safe 147463 ⟨13631, 147457, 6, 69⟩ := by
  refine packed_advance (k := 8192) block8 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block10 : Safe 163847 ⟨14999, 163841, 22, 83⟩ := by
  refine packed_advance (k := 8192) block9 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block11 : Safe 180231 ⟨16356, 180221, 10, 54⟩ := by
  refine packed_advance (k := 8192) block10 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block12 : Safe 196615 ⟨17704, 196613, 16, 61⟩ := by
  refine packed_advance (k := 8192) block11 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block13 : Safe 212999 ⟨19044, 212987, 6, 47⟩ := by
  refine packed_advance (k := 8192) block12 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block14 : Safe 229383 ⟨20378, 229373, 22, 49⟩ := by
  refine packed_advance (k := 8192) block13 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block15 : Safe 245767 ⟨21694, 245759, 6, 39⟩ := by
  refine packed_advance (k := 8192) block14 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block16 : Safe 262151 ⟨23000, 262147, 8, 54⟩ := by
  refine packed_advance (k := 8192) block15 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block17 : Safe 278535 ⟨24317, 278503, 2, 13⟩ := by
  refine packed_advance (k := 8192) block16 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block18 : Safe 294919 ⟨25606, 294911, 18, 37⟩ := by
  refine packed_advance (k := 8192) block17 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block19 : Safe 311303 ⟨26899, 311299, 6, 39⟩ := by
  refine packed_advance (k := 8192) block18 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block20 : Safe 327687 ⟨28222, 327673, 6, 42⟩ := by
  refine packed_advance (k := 8192) block19 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block21 : Safe 344071 ⟨29503, 344053, 14, 33⟩ := by
  refine packed_advance (k := 8192) block20 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block22 : Safe 360455 ⟨30788, 360439, 18, 27⟩ := by
  refine packed_advance (k := 8192) block21 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block23 : Safe 376839 ⟨32055, 376837, 14, 57⟩ := by
  refine packed_advance (k := 8192) block22 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block24 : Safe 393223 ⟨33334, 393209, 6, 26⟩ := by
  refine packed_advance (k := 8192) block23 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block25 : Safe 409607 ⟨34578, 409597, 8, 28⟩ := by
  refine packed_advance (k := 8192) block24 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block26 : Safe 425991 ⟨35852, 425989, 2, 25⟩ := by
  refine packed_advance (k := 8192) block25 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block27 : Safe 442375 ⟨37125, 442367, 4, 29⟩ := by
  refine packed_advance (k := 8192) block26 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block28 : Safe 458759 ⟨38367, 458747, 18, 33⟩ := by
  refine packed_advance (k := 8192) block27 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block29 : Safe 475143 ⟨39627, 475141, 32, 18⟩ := by
  refine packed_advance (k := 8192) block28 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block30 : Safe 491527 ⟨40882, 491503, 2, 17⟩ := by
  refine packed_advance (k := 8192) block29 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block31 : Safe 507911 ⟨42132, 507907, 6, -1⟩ := by
  refine packed_advance (k := 8192) block30 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block32 : Safe 524295 ⟨43389, 524287, 18, 5⟩ := by
  refine packed_advance (k := 8192) block31 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block33 : Safe 540679 ⟨44622, 540677, 48, 21⟩ := by
  refine packed_advance (k := 8192) block32 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block34 : Safe 557063 ⟨45859, 557059, 2, 33⟩ := by
  refine packed_advance (k := 8192) block33 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block35 : Safe 573447 ⟨47087, 573437, 28, 29⟩ := by
  refine packed_advance (k := 8192) block34 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block36 : Safe 589831 ⟨48340, 589829, 18, 58⟩ := by
  refine packed_advance (k := 8192) block35 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block37 : Safe 606215 ⟨49568, 606181, 8, 51⟩ := by
  refine packed_advance (k := 8192) block36 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block38 : Safe 622599 ⟨50804, 622577, 6, 71⟩ := by
  refine packed_advance (k := 8192) block37 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block39 : Safe 638983 ⟨51999, 638977, 6, 40⟩ := by
  refine packed_advance (k := 8192) block38 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block40 : Safe 655367 ⟨53227, 655357, 6, 38⟩ := by
  refine packed_advance (k := 8192) block39 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block41 : Safe 671751 ⟨54438, 671743, 14, 49⟩ := by
  refine packed_advance (k := 8192) block40 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block42 : Safe 688135 ⟨55672, 688133, 22, 41⟩ := by
  refine packed_advance (k := 8192) block41 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block43 : Safe 704519 ⟨56883, 704507, 30, 58⟩ := by
  refine packed_advance (k := 8192) block42 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block44 : Safe 720903 ⟨58097, 720901, 2, 66⟩ := by
  refine packed_advance (k := 8192) block43 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block45 : Safe 737287 ⟨59323, 737281, 2, 53⟩ := by
  refine packed_advance (k := 8192) block44 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block46 : Safe 753671 ⟨60508, 753659, 12, 12⟩ := by
  refine packed_advance (k := 8192) block45 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block47 : Safe 770055 ⟨61737, 770053, 6, 20⟩ := by
  refine packed_advance (k := 8192) block46 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block48 : Safe 786439 ⟨62946, 786433, 2, 42⟩ := by
  refine packed_advance (k := 8192) block47 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block49 : Safe 802823 ⟨64161, 802811, 12, 60⟩ := by
  refine packed_advance (k := 8192) block48 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block50 : Safe 819207 ⟨65347, 819187, 14, 53⟩ := by
  refine packed_advance (k := 8192) block49 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block51 : Safe 835591 ⟨66569, 835559, 6, 44⟩ := by
  refine packed_advance (k := 8192) block50 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block52 : Safe 851975 ⟨67763, 851971, 14, 46⟩ := by
  refine packed_advance (k := 8192) block51 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block53 : Safe 868359 ⟨68969, 868349, 12, 66⟩ := by
  refine packed_advance (k := 8192) block52 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block54 : Safe 884743 ⟨70168, 884717, 18, 71⟩ := by
  refine packed_advance (k := 8192) block53 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block55 : Safe 901127 ⟨71356, 901111, 14, 82⟩ := by
  refine packed_advance (k := 8192) block54 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block56 : Safe 917511 ⟨72546, 917503, 32, 86⟩ := by
  refine packed_advance (k := 8192) block55 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block57 : Safe 933895 ⟨73747, 933893, 10, 64⟩ := by
  refine packed_advance (k := 8192) block56 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block58 : Safe 950279 ⟨74927, 950269, 18, 66⟩ := by
  refine packed_advance (k := 8192) block57 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block59 : Safe 966663 ⟨76115, 966661, 2, 47⟩ := by
  refine packed_advance (k := 8192) block58 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block60 : Safe 983047 ⟨77278, 982981, 8, 73⟩ := by
  refine packed_advance (k := 8192) block59 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block61 : Safe 999431 ⟨78459, 999389, 12, 55⟩ := by
  refine packed_advance (k := 8192) block60 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block62 : Safe 1015815 ⟨79667, 1015813, 44, 69⟩ := by
  refine packed_advance (k := 8192) block61 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block63 : Safe 1032199 ⟨80844, 1032193, 2, 87⟩ := by
  refine packed_advance (k := 8192) block62 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block64 : Safe 1048583 ⟨82024, 1048573, 2, 92⟩ := by
  refine packed_advance (k := 8192) block63 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block65 : Safe 1064967 ⟨83183, 1064957, 4, 81⟩ := by
  refine packed_advance (k := 8192) block64 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block66 : Safe 1081351 ⟨84378, 1081337, 6, 118⟩ := by
  refine packed_advance (k := 8192) block65 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block67 : Safe 1097735 ⟨85557, 1097729, 12, 122⟩ := by
  refine packed_advance (k := 8192) block66 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block68 : Safe 1114119 ⟨86756, 1114117, 6, 165⟩ := by
  refine packed_advance (k := 8192) block67 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block69 : Safe 1130503 ⟨87918, 1130501, 4, 144⟩ := by
  refine packed_advance (k := 8192) block68 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block70 : Safe 1146887 ⟨89082, 1146881, 4, 145⟩ := by
  refine packed_advance (k := 8192) block69 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block71 : Safe 1163271 ⟨90287, 1163263, 6, 134⟩ := by
  refine packed_advance (k := 8192) block70 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block72 : Safe 1179655 ⟨91465, 1179649, 8, 152⟩ := by
  refine packed_advance (k := 8192) block71 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block73 : Safe 1196039 ⟨92654, 1196033, 4, 118⟩ := by
  refine packed_advance (k := 8192) block72 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block74 : Safe 1212423 ⟨93793, 1212401, 4, 101⟩ := by
  refine packed_advance (k := 8192) block73 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block75 : Safe 1228807 ⟨94963, 1228789, 6, 103⟩ := by
  refine packed_advance (k := 8192) block74 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block76 : Safe 1245191 ⟨96113, 1245187, 18, 126⟩ := by
  refine packed_advance (k := 8192) block75 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block77 : Safe 1261575 ⟨97291, 1261571, 4, 152⟩ := by
  refine packed_advance (k := 8192) block76 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block78 : Safe 1277959 ⟨98460, 1277957, 46, 126⟩ := by
  refine packed_advance (k := 8192) block77 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block79 : Safe 1294343 ⟨99627, 1294339, 30, 137⟩ := by
  refine packed_advance (k := 8192) block78 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block80 : Safe 1310727 ⟨100786, 1310723, 4, 134⟩ := by
  refine packed_advance (k := 8192) block79 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block81 : Safe 1327111 ⟨101952, 1327099, 8, 146⟩ := by
  refine packed_advance (k := 8192) block80 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block82 : Safe 1343495 ⟨103109, 1343491, 12, 99⟩ := by
  refine packed_advance (k := 8192) block81 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block83 : Safe 1359879 ⟨104247, 1359871, 12, 130⟩ := by
  refine packed_advance (k := 8192) block82 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block84 : Safe 1376263 ⟨105407, 1376257, 20, 115⟩ := by
  refine packed_advance (k := 8192) block83 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block85 : Safe 1392647 ⟨106564, 1392631, 12, 117⟩ := by
  refine packed_advance (k := 8192) block84 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block86 : Safe 1409031 ⟨107738, 1409027, 10, 128⟩ := by
  refine packed_advance (k := 8192) block85 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block87 : Safe 1425415 ⟨108869, 1425371, 4, 121⟩ := by
  refine packed_advance (k := 8192) block86 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block88 : Safe 1441799 ⟨110055, 1441771, 14, 127⟩ := by
  refine packed_advance (k := 8192) block87 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block89 : Safe 1458183 ⟨111213, 1458179, 10, 123⟩ := by
  refine packed_advance (k := 8192) block88 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block90 : Safe 1474567 ⟨112362, 1474559, 10, 118⟩ := by
  refine packed_advance (k := 8192) block89 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block91 : Safe 1490951 ⟨113527, 1490941, 8, 107⟩ := by
  refine packed_advance (k := 8192) block90 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block92 : Safe 1507335 ⟨114699, 1507321, 20, 96⟩ := by
  refine packed_advance (k := 8192) block91 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block93 : Safe 1523719 ⟨115841, 1523707, 6, 82⟩ := by
  refine packed_advance (k := 8192) block92 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block94 : Safe 1540103 ⟨116972, 1540087, 8, 76⟩ := by
  refine packed_advance (k := 8192) block93 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block95 : Safe 1556487 ⟨118119, 1556473, 20, 65⟩ := by
  refine packed_advance (k := 8192) block94 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block96 : Safe 1572871 ⟨119268, 1572869, 16, 58⟩ := by
  refine packed_advance (k := 8192) block95 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block97 : Safe 1589255 ⟨120391, 1589251, 2, 35⟩ := by
  refine packed_advance (k := 8192) block96 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block98 : Safe 1605639 ⟨121549, 1605631, 2, -7⟩ := by
  refine packed_advance (k := 8192) block97 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block99 : Safe 1622023 ⟨122681, 1622009, 16, -18⟩ := by
  refine packed_advance (k := 8192) block98 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block100 : Safe 1638407 ⟨123840, 1638353, 4, -20⟩ := by
  refine packed_advance (k := 8192) block99 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block101 : Safe 1654791 ⟨124973, 1654789, 2, -14⟩ := by
  refine packed_advance (k := 8192) block100 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block102 : Safe 1671175 ⟨126128, 1671161, 22, -14⟩ := by
  refine packed_advance (k := 8192) block101 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block103 : Safe 1687559 ⟨127264, 1687549, 18, -1⟩ := by
  refine packed_advance (k := 8192) block102 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block104 : Safe 1703943 ⟨128413, 1703941, 38, 2⟩ := by
  refine packed_advance (k := 8192) block103 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block105 : Safe 1720327 ⟨129549, 1720321, 14, -31⟩ := by
  refine packed_advance (k := 8192) block104 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block106 : Safe 1736711 ⟨130665, 1736701, 12, -32⟩ := by
  refine packed_advance (k := 8192) block105 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block107 : Safe 1753095 ⟨131836, 1753093, 24, -33⟩ := by
  refine packed_advance (k := 8192) block106 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block108 : Safe 1769479 ⟨132937, 1769473, 32, -61⟩ := by
  refine packed_advance (k := 8192) block107 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block109 : Safe 1785863 ⟨134085, 1785857, 4, -47⟩ := by
  refine packed_advance (k := 8192) block108 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block110 : Safe 1802247 ⟨135226, 1802239, 8, -67⟩ := by
  refine packed_advance (k := 8192) block109 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block111 : Safe 1818631 ⟨136360, 1818617, 6, -71⟩ := by
  refine packed_advance (k := 8192) block110 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block112 : Safe 1835015 ⟨137523, 1835003, 4, -62⟩ := by
  refine packed_advance (k := 8192) block111 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block113 : Safe 1851399 ⟨138629, 1851391, 18, -72⟩ := by
  refine packed_advance (k := 8192) block112 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block114 : Safe 1867783 ⟨139801, 1867771, 2, -93⟩ := by
  refine packed_advance (k := 8192) block113 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block115 : Safe 1884167 ⟨140929, 1884133, 12, -91⟩ := by
  refine packed_advance (k := 8192) block114 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block116 : Safe 1900551 ⟨142070, 1900543, 2, -57⟩ := by
  refine packed_advance (k := 8192) block115 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block117 : Safe 1916935 ⟨143209, 1916921, 4, -59⟩ := by
  refine packed_advance (k := 8192) block116 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block118 : Safe 1933319 ⟨144347, 1933301, 12, -64⟩ := by
  refine packed_advance (k := 8192) block117 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block119 : Safe 1949703 ⟨145480, 1949657, 18, -104⟩ := by
  refine packed_advance (k := 8192) block118 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block120 : Safe 1966087 ⟨146604, 1966079, 30, -92⟩ := by
  refine packed_advance (k := 8192) block119 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block121 : Safe 1982471 ⟨147705, 1982467, 20, -66⟩ := by
  refine packed_advance (k := 8192) block120 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block122 : Safe 1998855 ⟨148857, 1998839, 12, -80⟩ := by
  refine packed_advance (k := 8192) block121 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block123 : Safe 2015239 ⟨150004, 2015213, 10, -81⟩ := by
  refine packed_advance (k := 8192) block122 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block124 : Safe 2031623 ⟨151127, 2031611, 12, -78⟩ := by
  refine packed_advance (k := 8192) block123 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block125 : Safe 2048007 ⟨152252, 2048003, 10, -105⟩ := by
  refine packed_advance (k := 8192) block124 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block126 : Safe 2064391 ⟨153384, 2064389, 10, -113⟩ := by
  refine packed_advance (k := 8192) block125 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block127 : Safe 2080775 ⟨154498, 2080763, 4, -90⟩ := by
  refine packed_advance (k := 8192) block126 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block128 : Safe 2097159 ⟨155610, 2097143, 10, -121⟩ := by
  refine packed_advance (k := 8192) block127 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block129 : Safe 2113543 ⟨156741, 2113523, 10, -140⟩ := by
  refine packed_advance (k := 8192) block128 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block130 : Safe 2129927 ⟨157879, 2129903, 12, -132⟩ := by
  refine packed_advance (k := 8192) block129 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block131 : Safe 2146311 ⟨159005, 2146307, 4, -111⟩ := by
  refine packed_advance (k := 8192) block130 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block132 : Safe 2162695 ⟨160143, 2162681, 18, -143⟩ := by
  refine packed_advance (k := 8192) block131 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block133 : Safe 2179079 ⟨161260, 2179063, 14, -141⟩ := by
  refine packed_advance (k := 8192) block132 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block134 : Safe 2195463 ⟨162373, 2195461, 18, -117⟩ := by
  refine packed_advance (k := 8192) block133 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block135 : Safe 2211847 ⟨163487, 2211821, 4, -102⟩ := by
  refine packed_advance (k := 8192) block134 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block136 : Safe 2228231 ⟨164597, 2228221, 12, -121⟩ := by
  refine packed_advance (k := 8192) block135 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block137 : Safe 2244615 ⟨165704, 2244611, 22, -141⟩ := by
  refine packed_advance (k := 8192) block136 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block138 : Safe 2260999 ⟨166848, 2260967, 6, -155⟩ := by
  refine packed_advance (k := 8192) block137 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block139 : Safe 2277383 ⟨167986, 2277377, 10, -171⟩ := by
  refine packed_advance (k := 8192) block138 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block140 : Safe 2293767 ⟨169083, 2293757, 6, -169⟩ := by
  refine packed_advance (k := 8192) block139 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block141 : Safe 2310151 ⟨170207, 2310137, 30, -164⟩ := by
  refine packed_advance (k := 8192) block140 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block142 : Safe 2326535 ⟨171291, 2326517, 10, -133⟩ := by
  refine packed_advance (k := 8192) block141 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block143 : Safe 2342919 ⟨172409, 2342869, 30, -113⟩ := by
  refine packed_advance (k := 8192) block142 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block144 : Safe 2359303 ⟨173513, 2359267, 6, -143⟩ := by
  refine packed_advance (k := 8192) block143 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block145 : Safe 2375687 ⟨174620, 2375671, 30, -145⟩ := by
  refine packed_advance (k := 8192) block144 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block146 : Safe 2392071 ⟨175761, 2392067, 10, -134⟩ := by
  refine packed_advance (k := 8192) block145 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block147 : Safe 2408455 ⟨176860, 2408437, 6, -137⟩ := by
  refine packed_advance (k := 8192) block146 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block148 : Safe 2424839 ⟨177974, 2424833, 6, -129⟩ := by
  refine packed_advance (k := 8192) block147 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block149 : Safe 2441223 ⟨179082, 2441221, 12, -150⟩ := by
  refine packed_advance (k := 8192) block148 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block150 : Safe 2457607 ⟨180196, 2457569, 6, -137⟩ := by
  refine packed_advance (k := 8192) block149 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block151 : Safe 2473991 ⟨181310, 2473979, 12, -157⟩ := by
  refine packed_advance (k := 8192) block150 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block152 : Safe 2490375 ⟨182419, 2490337, 8, -191⟩ := by
  refine packed_advance (k := 8192) block151 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block153 : Safe 2506759 ⟨183535, 2506729, 6, -232⟩ := by
  refine packed_advance (k := 8192) block152 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block154 : Safe 2523143 ⟨184634, 2523139, 6, -239⟩ := by
  refine packed_advance (k := 8192) block153 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block155 : Safe 2539527 ⟨185765, 2539519, 6, -242⟩ := by
  refine packed_advance (k := 8192) block154 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block156 : Safe 2555911 ⟨186865, 2555897, 4, -212⟩ := by
  refine packed_advance (k := 8192) block155 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block157 : Safe 2572295 ⟨187974, 2572289, 10, -242⟩ := by
  refine packed_advance (k := 8192) block156 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block158 : Safe 2588679 ⟨189110, 2588671, 2, -253⟩ := by
  refine packed_advance (k := 8192) block157 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block159 : Safe 2605063 ⟨190209, 2605039, 18, -243⟩ := by
  refine packed_advance (k := 8192) block158 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block160 : Safe 2621447 ⟨191307, 2621431, 44, -277⟩ := by
  refine packed_advance (k := 8192) block159 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block161 : Safe 2637831 ⟨192425, 2637799, 2, -295⟩ := by
  refine packed_advance (k := 8192) block160 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block162 : Safe 2654215 ⟨193541, 2654213, 4, -291⟩ := by
  refine packed_advance (k := 8192) block161 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block163 : Safe 2670599 ⟨194641, 2670589, 18, -274⟩ := by
  refine packed_advance (k := 8192) block162 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block164 : Safe 2686983 ⟨195746, 2686979, 6, -245⟩ := by
  refine packed_advance (k := 8192) block163 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block165 : Safe 2703367 ⟨196860, 2703347, 6, -231⟩ := by
  refine packed_advance (k := 8192) block164 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block166 : Safe 2719751 ⟨198007, 2719747, 6, -235⟩ := by
  refine packed_advance (k := 8192) block165 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block167 : Safe 2736135 ⟨199062, 2736131, 42, -211⟩ := by
  refine packed_advance (k := 8192) block166 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block168 : Safe 2752519 ⟨200168, 2752517, 4, -235⟩ := by
  refine packed_advance (k := 8192) block167 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block169 : Safe 2768903 ⟨201277, 2768897, 4, -252⟩ := by
  refine packed_advance (k := 8192) block168 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block170 : Safe 2785287 ⟨202375, 2785273, 12, -244⟩ := by
  refine packed_advance (k := 8192) block169 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block171 : Safe 2801671 ⟨203469, 2801641, 20, -208⟩ := by
  refine packed_advance (k := 8192) block170 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block172 : Safe 2818055 ⟨204612, 2818043, 10, -217⟩ := by
  refine packed_advance (k := 8192) block171 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block173 : Safe 2834439 ⟨205730, 2834417, 4, -228⟩ := by
  refine packed_advance (k := 8192) block172 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block174 : Safe 2850823 ⟨206842, 2850811, 14, -232⟩ := by
  refine packed_advance (k := 8192) block173 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block175 : Safe 2867207 ⟨207936, 2867107, 8, -253⟩ := by
  refine packed_advance (k := 8192) block174 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block176 : Safe 2883591 ⟨209013, 2883577, 14, -250⟩ := by
  refine packed_advance (k := 8192) block175 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block177 : Safe 2899975 ⟨210105, 2899943, 12, -238⟩ := by
  refine packed_advance (k := 8192) block176 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block178 : Safe 2916359 ⟨211204, 2916343, 6, -249⟩ := by
  refine packed_advance (k := 8192) block177 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block179 : Safe 2932743 ⟨212304, 2932711, 8, -234⟩ := by
  refine packed_advance (k := 8192) block178 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block180 : Safe 2949127 ⟨213389, 2949119, 6, -232⟩ := by
  refine packed_advance (k := 8192) block179 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block181 : Safe 2965511 ⟨214491, 2965499, 16, -237⟩ := by
  refine packed_advance (k := 8192) block180 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block182 : Safe 2981895 ⟨215593, 2981887, 14, -237⟩ := by
  refine packed_advance (k := 8192) block181 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block183 : Safe 2998279 ⟨216702, 2998253, 10, -222⟩ := by
  refine packed_advance (k := 8192) block182 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block184 : Safe 3014663 ⟨217807, 3014659, 6, -220⟩ := by
  refine packed_advance (k := 8192) block183 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block185 : Safe 3031047 ⟨218882, 3031043, 12, -218⟩ := by
  refine packed_advance (k := 8192) block184 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block186 : Safe 3047431 ⟨219972, 3047423, 4, -196⟩ := by
  refine packed_advance (k := 8192) block185 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block187 : Safe 3063815 ⟨221050, 3063803, 4, -185⟩ := by
  refine packed_advance (k := 8192) block186 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block188 : Safe 3080199 ⟨222164, 3080167, 8, -180⟩ := by
  refine packed_advance (k := 8192) block187 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block189 : Safe 3096583 ⟨223283, 3096571, 18, -205⟩ := by
  refine packed_advance (k := 8192) block188 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block190 : Safe 3112967 ⟨224357, 3112943, 10, -200⟩ := by
  refine packed_advance (k := 8192) block189 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block191 : Safe 3129351 ⟨225463, 3129323, 34, -188⟩ := by
  refine packed_advance (k := 8192) block190 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block192 : Safe 3145735 ⟨226548, 3145721, 10, -194⟩ := by
  refine packed_advance (k := 8192) block191 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block193 : Safe 3162119 ⟨227640, 3162101, 34, -189⟩ := by
  refine packed_advance (k := 8192) block192 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block194 : Safe 3178503 ⟨228754, 3178499, 10, -164⟩ := by
  refine packed_advance (k := 8192) block193 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block195 : Safe 3194887 ⟨229861, 3194881, 2, -165⟩ := by
  refine packed_advance (k := 8192) block194 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block196 : Safe 3211271 ⟨230983, 3211213, 6, -144⟩ := by
  refine packed_advance (k := 8192) block195 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block197 : Safe 3227655 ⟨232076, 3227641, 2, -166⟩ := by
  refine packed_advance (k := 8192) block196 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block198 : Safe 3244039 ⟨233181, 3244013, 4, -198⟩ := by
  refine packed_advance (k := 8192) block197 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block199 : Safe 3260423 ⟨234274, 3260417, 10, -196⟩ := by
  refine packed_advance (k := 8192) block198 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block200 : Safe 3276807 ⟨235370, 3276803, 4, -203⟩ := by
  refine packed_advance (k := 8192) block199 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block201 : Safe 3293191 ⟨236465, 3293183, 6, -180⟩ := by
  refine packed_advance (k := 8192) block200 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block202 : Safe 3309575 ⟨237544, 3309571, 8, -168⟩ := by
  refine packed_advance (k := 8192) block201 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block203 : Safe 3325959 ⟨238636, 3325957, 14, -182⟩ := by
  refine packed_advance (k := 8192) block202 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block204 : Safe 3342343 ⟨239725, 3342341, 10, -150⟩ := by
  refine packed_advance (k := 8192) block203 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block205 : Safe 3358727 ⟨240777, 3358723, 20, -157⟩ := by
  refine packed_advance (k := 8192) block204 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block206 : Safe 3375111 ⟨241873, 3375109, 26, -141⟩ := by
  refine packed_advance (k := 8192) block205 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block207 : Safe 3391495 ⟨242977, 3391489, 12, -177⟩ := by
  refine packed_advance (k := 8192) block206 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block208 : Safe 3407879 ⟨244068, 3407857, 6, -186⟩ := by
  refine packed_advance (k := 8192) block207 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block209 : Safe 3424263 ⟨245167, 3424261, 12, -185⟩ := by
  refine packed_advance (k := 8192) block208 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block210 : Safe 3440647 ⟨246281, 3440627, 6, -165⟩ := by
  refine packed_advance (k := 8192) block209 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block211 : Safe 3457031 ⟨247364, 3457019, 12, -141⟩ := by
  refine packed_advance (k := 8192) block210 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block212 : Safe 3473415 ⟨248428, 3473399, 16, -144⟩ := by
  refine packed_advance (k := 8192) block211 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block213 : Safe 3489799 ⟨249467, 3489793, 12, -132⟩ := by
  refine packed_advance (k := 8192) block212 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block214 : Safe 3506183 ⟨250562, 3506179, 8, -132⟩ := by
  refine packed_advance (k := 8192) block213 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block215 : Safe 3522567 ⟨251627, 3522559, 8, -147⟩ := by
  refine packed_advance (k := 8192) block214 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block216 : Safe 3538951 ⟨252687, 3538949, 16, -125⟩ := by
  refine packed_advance (k := 8192) block215 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block217 : Safe 3555335 ⟨253763, 3555311, 42, -113⟩ := by
  refine packed_advance (k := 8192) block216 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block218 : Safe 3571719 ⟨254866, 3571699, 18, -94⟩ := by
  refine packed_advance (k := 8192) block217 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block219 : Safe 3588103 ⟨255943, 3588097, 20, -70⟩ := by
  refine packed_advance (k := 8192) block218 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block220 : Safe 3604487 ⟨257024, 3604481, 30, -25⟩ := by
  refine packed_advance (k := 8192) block219 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block221 : Safe 3620871 ⟨258141, 3620843, 4, -14⟩ := by
  refine packed_advance (k := 8192) block220 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block222 : Safe 3637255 ⟨259243, 3637223, 6, -10⟩ := by
  refine packed_advance (k := 8192) block221 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block223 : Safe 3653639 ⟨260284, 3653603, 4, -24⟩ := by
  refine packed_advance (k := 8192) block222 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block224 : Safe 3670023 ⟨261377, 3670013, 12, -3⟩ := by
  refine packed_advance (k := 8192) block223 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block225 : Safe 3686407 ⟨262479, 3686401, 14, -13⟩ := by
  refine packed_advance (k := 8192) block224 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block226 : Safe 3702791 ⟨263581, 3702757, 60, 2⟩ := by
  refine packed_advance (k := 8192) block225 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block227 : Safe 3719175 ⟨264660, 3719167, 6, -20⟩ := by
  refine packed_advance (k := 8192) block226 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block228 : Safe 3735559 ⟨265772, 3735553, 6, -17⟩ := by
  refine packed_advance (k := 8192) block227 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block229 : Safe 3751943 ⟨266855, 3751919, 12, -13⟩ := by
  refine packed_advance (k := 8192) block228 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block230 : Safe 3768327 ⟨267907, 3768311, 4, -22⟩ := by
  refine packed_advance (k := 8192) block229 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block231 : Safe 3784711 ⟨268983, 3784691, 4, 4⟩ := by
  refine packed_advance (k := 8192) block230 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block232 : Safe 3801095 ⟨270054, 3801073, 6, 48⟩ := by
  refine packed_advance (k := 8192) block231 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block233 : Safe 3817479 ⟨271157, 3817447, 50, 38⟩ := by
  refine packed_advance (k := 8192) block232 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block234 : Safe 3833863 ⟨272243, 3833833, 56, 53⟩ := by
  refine packed_advance (k := 8192) block233 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block235 : Safe 3850247 ⟨273336, 3850241, 4, 61⟩ := by
  refine packed_advance (k := 8192) block234 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block236 : Safe 3866631 ⟨274394, 3866627, 4, 44⟩ := by
  refine packed_advance (k := 8192) block235 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block237 : Safe 3883015 ⟨275466, 3883001, 42, 34⟩ := by
  refine packed_advance (k := 8192) block236 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block238 : Safe 3899399 ⟨276569, 3899383, 2, 27⟩ := by
  refine packed_advance (k := 8192) block237 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block239 : Safe 3915783 ⟨277639, 3915781, 20, 42⟩ := by
  refine packed_advance (k := 8192) block238 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block240 : Safe 3932167 ⟨278736, 3932153, 6, 18⟩ := by
  refine packed_advance (k := 8192) block239 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block241 : Safe 3948551 ⟨279821, 3948547, 6, 23⟩ := by
  refine packed_advance (k := 8192) block240 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block242 : Safe 3964935 ⟨280881, 3964913, 6, 36⟩ := by
  refine packed_advance (k := 8192) block241 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block243 : Safe 3981319 ⟨281954, 3981301, 48, 59⟩ := by
  refine packed_advance (k := 8192) block242 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block244 : Safe 3997703 ⟨282991, 3997673, 24, 57⟩ := by
  refine packed_advance (k := 8192) block243 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block245 : Safe 4014087 ⟨284072, 4014071, 18, 59⟩ := by
  refine packed_advance (k := 8192) block244 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block246 : Safe 4030471 ⟨285162, 4030469, 6, 65⟩ := by
  refine packed_advance (k := 8192) block245 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block247 : Safe 4046855 ⟨286284, 4046851, 2, 77⟩ := by
  refine packed_advance (k := 8192) block246 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block248 : Safe 4063239 ⟨287346, 4063237, 20, 127⟩ := by
  refine packed_advance (k := 8192) block247 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block249 : Safe 4079623 ⟨288429, 4079617, 44, 139⟩ := by
  refine packed_advance (k := 8192) block248 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block250 : Safe 4096007 ⟨289510, 4095991, 12, 134⟩ := by
  refine packed_advance (k := 8192) block249 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block251 : Safe 4112391 ⟨290593, 4112371, 8, 130⟩ := by
  refine packed_advance (k := 8192) block250 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block252 : Safe 4128775 ⟨291639, 4128767, 4, 93⟩ := by
  refine packed_advance (k := 8192) block251 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block253 : Safe 4145159 ⟨292689, 4145117, 6, 93⟩ := by
  refine packed_advance (k := 8192) block252 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block254 : Safe 4161543 ⟨293777, 4161539, 12, 103⟩ := by
  refine packed_advance (k := 8192) block253 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block255 : Safe 4177927 ⟨294846, 4177913, 4, 122⟩ := by
  refine packed_advance (k := 8192) block254 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block256 : Safe 4194311 ⟨295946, 4194301, 14, 122⟩ := by
  refine packed_advance (k := 8192) block255 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block257 : Safe 4210695 ⟨297032, 4210693, 26, 130⟩ := by
  refine packed_advance (k := 8192) block256 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block258 : Safe 4227079 ⟨298101, 4227077, 16, 103⟩ := by
  refine packed_advance (k := 8192) block257 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block259 : Safe 4243463 ⟨299160, 4243453, 14, 131⟩ := by
  refine packed_advance (k := 8192) block258 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block260 : Safe 4259847 ⟨300235, 4259837, 4, 138⟩ := by
  refine packed_advance (k := 8192) block259 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block261 : Safe 4276231 ⟨301297, 4276213, 2, 160⟩ := by
  refine packed_advance (k := 8192) block260 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block262 : Safe 4292615 ⟨302351, 4292611, 14, 174⟩ := by
  refine packed_advance (k := 8192) block261 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block263 : Safe 4308999 ⟨303420, 4308989, 28, 160⟩ := by
  refine packed_advance (k := 8192) block262 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block264 : Safe 4325383 ⟨304472, 4325359, 8, 167⟩ := by
  refine packed_advance (k := 8192) block263 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block265 : Safe 4341767 ⟨305562, 4341763, 66, 176⟩ := by
  refine packed_advance (k := 8192) block264 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block266 : Safe 4358151 ⟨306606, 4358143, 2, 199⟩ := by
  refine packed_advance (k := 8192) block265 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block267 : Safe 4374535 ⟨307696, 4374527, 6, 196⟩ := by
  refine packed_advance (k := 8192) block266 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block268 : Safe 4390919 ⟨308757, 4390909, 20, 184⟩ := by
  refine packed_advance (k := 8192) block267 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block269 : Safe 4407303 ⟨309806, 4407289, 2, 186⟩ := by
  refine packed_advance (k := 8192) block268 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block270 : Safe 4423687 ⟨310902, 4423681, 8, 211⟩ := by
  refine packed_advance (k := 8192) block269 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block271 : Safe 4440071 ⟨312001, 4440067, 18, 180⟩ := by
  refine packed_advance (k := 8192) block270 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block272 : Safe 4456455 ⟨313086, 4456453, 2, 211⟩ := by
  refine packed_advance (k := 8192) block271 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block273 : Safe 4472839 ⟨314160, 4472827, 6, 231⟩ := by
  refine packed_advance (k := 8192) block272 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block274 : Safe 4489223 ⟨315259, 4489193, 4, 247⟩ := by
  refine packed_advance (k := 8192) block273 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block275 : Safe 4505607 ⟨316323, 4505597, 4, 269⟩ := by
  refine packed_advance (k := 8192) block274 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block276 : Safe 4521991 ⟨317367, 4521977, 4, 254⟩ := by
  refine packed_advance (k := 8192) block275 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block277 : Safe 4538375 ⟨318407, 4538333, 4, 234⟩ := by
  refine packed_advance (k := 8192) block276 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block278 : Safe 4554759 ⟨319492, 4554751, 2, 239⟩ := by
  refine packed_advance (k := 8192) block277 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block279 : Safe 4571143 ⟨320568, 4571107, 6, 218⟩ := by
  refine packed_advance (k := 8192) block278 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block280 : Safe 4587527 ⟨321633, 4587503, 6, 242⟩ := by
  refine packed_advance (k := 8192) block279 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block281 : Safe 4603911 ⟨322698, 4603901, 4, 246⟩ := by
  refine packed_advance (k := 8192) block280 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block282 : Safe 4620295 ⟨323777, 4620289, 6, 230⟩ := by
  refine packed_advance (k := 8192) block281 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block283 : Safe 4636679 ⟨324835, 4636669, 6, 266⟩ := by
  refine packed_advance (k := 8192) block282 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block284 : Safe 4653063 ⟨325892, 4653059, 18, 272⟩ := by
  refine packed_advance (k := 8192) block283 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block285 : Safe 4669447 ⟨326951, 4669429, 18, 308⟩ := by
  refine packed_advance (k := 8192) block284 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block286 : Safe 4685831 ⟨328041, 4685827, 18, 315⟩ := by
  refine packed_advance (k := 8192) block285 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block287 : Safe 4702215 ⟨329116, 4702211, 4, 263⟩ := by
  refine packed_advance (k := 8192) block286 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block288 : Safe 4718599 ⟨330176, 4718579, 10, 273⟩ := by
  refine packed_advance (k := 8192) block287 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block289 : Safe 4734983 ⟨331257, 4734979, 30, 269⟩ := by
  refine packed_advance (k := 8192) block288 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block290 : Safe 4751367 ⟨332308, 4751359, 26, 276⟩ := by
  refine packed_advance (k := 8192) block289 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block291 : Safe 4767751 ⟨333367, 4767673, 12, 286⟩ := by
  refine packed_advance (k := 8192) block290 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block292 : Safe 4784135 ⟨334420, 4784107, 14, 271⟩ := by
  refine packed_advance (k := 8192) block291 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block293 : Safe 4800519 ⟨335470, 4800487, 36, 249⟩ := by
  refine packed_advance (k := 8192) block292 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block294 : Safe 4816903 ⟨336537, 4816901, 4, 252⟩ := by
  refine packed_advance (k := 8192) block293 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block295 : Safe 4833287 ⟨337599, 4833271, 24, 267⟩ := by
  refine packed_advance (k := 8192) block294 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block296 : Safe 4849671 ⟨338676, 4849651, 12, 237⟩ := by
  refine packed_advance (k := 8192) block295 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block297 : Safe 4866055 ⟨339741, 4866049, 2, 235⟩ := by
  refine packed_advance (k := 8192) block296 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block298 : Safe 4882439 ⟨340814, 4882433, 4, 206⟩ := by
  refine packed_advance (k := 8192) block297 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block299 : Safe 4898823 ⟨341912, 4898821, 2, 180⟩ := by
  refine packed_advance (k := 8192) block298 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block300 : Safe 4915207 ⟨342977, 4915171, 18, 177⟩ := by
  refine packed_advance (k := 8192) block299 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block301 : Safe 4931591 ⟨344032, 4931587, 26, 161⟩ := by
  refine packed_advance (k := 8192) block300 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block302 : Safe 4947975 ⟨345105, 4947959, 10, 133⟩ := by
  refine packed_advance (k := 8192) block301 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block303 : Safe 4964359 ⟨346173, 4964341, 24, 117⟩ := by
  refine packed_advance (k := 8192) block302 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block304 : Safe 4980743 ⟨347258, 4980727, 36, 83⟩ := by
  refine packed_advance (k := 8192) block303 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block305 : Safe 4997127 ⟨348325, 4997119, 18, 75⟩ := by
  refine packed_advance (k := 8192) block304 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block306 : Safe 5013511 ⟨349372, 5013479, 22, 102⟩ := by
  refine packed_advance (k := 8192) block305 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block307 : Safe 5029895 ⟨350443, 5029837, 6, 108⟩ := by
  refine packed_advance (k := 8192) block306 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block308 : Safe 5046279 ⟨351487, 5046277, 18, 108⟩ := by
  refine packed_advance (k := 8192) block307 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block309 : Safe 5062663 ⟨352552, 5062661, 12, 101⟩ := by
  refine packed_advance (k := 8192) block308 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block310 : Safe 5079047 ⟨353609, 5079037, 44, 94⟩ := by
  refine packed_advance (k := 8192) block309 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block311 : Safe 5095431 ⟨354678, 5095429, 26, 110⟩ := by
  refine packed_advance (k := 8192) block310 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block312 : Safe 5111815 ⟨355719, 5111791, 30, 139⟩ := by
  refine packed_advance (k := 8192) block311 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block313 : Safe 5128199 ⟨356780, 5128153, 90, 177⟩ := by
  refine packed_advance (k := 8192) block312 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block314 : Safe 5144583 ⟨357853, 5144569, 2, 173⟩ := by
  refine packed_advance (k := 8192) block313 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block315 : Safe 5160967 ⟨358906, 5160959, 18, 165⟩ := by
  refine packed_advance (k := 8192) block314 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block316 : Safe 5177351 ⟨359951, 5177339, 12, 180⟩ := by
  refine packed_advance (k := 8192) block315 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block317 : Safe 5193735 ⟨360995, 5193733, 14, 182⟩ := by
  refine packed_advance (k := 8192) block316 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block318 : Safe 5210119 ⟨362074, 5210099, 12, 194⟩ := by
  refine packed_advance (k := 8192) block317 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block319 : Safe 5226503 ⟨363139, 5226491, 12, 189⟩ := by
  refine packed_advance (k := 8192) block318 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block320 : Safe 5242887 ⟨364195, 5242883, 6, 182⟩ := by
  refine packed_advance (k := 8192) block319 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block321 : Safe 5259271 ⟨365268, 5259269, 6, 167⟩ := by
  refine packed_advance (k := 8192) block320 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block322 : Safe 5275655 ⟨366337, 5275639, 56, 149⟩ := by
  refine packed_advance (k := 8192) block321 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block323 : Safe 5292039 ⟨367389, 5292031, 14, 159⟩ := by
  refine packed_advance (k := 8192) block322 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block324 : Safe 5308423 ⟨368456, 5308417, 38, 145⟩ := by
  refine packed_advance (k := 8192) block323 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block325 : Safe 5324807 ⟨369492, 5324801, 12, 144⟩ := by
  refine packed_advance (k := 8192) block324 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block326 : Safe 5341191 ⟨370564, 5341187, 10, 140⟩ := by
  refine packed_advance (k := 8192) block325 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block327 : Safe 5357575 ⟨371616, 5357557, 20, 176⟩ := by
  refine packed_advance (k := 8192) block326 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block328 : Safe 5373959 ⟨372662, 5373931, 8, 174⟩ := by
  refine packed_advance (k := 8192) block327 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block329 : Safe 5390343 ⟨373744, 5390327, 4, 156⟩ := by
  refine packed_advance (k := 8192) block328 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block330 : Safe 5406727 ⟨374777, 5406719, 12, 157⟩ := by
  refine packed_advance (k := 8192) block329 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block331 : Safe 5423111 ⟨375839, 5423071, 14, 127⟩ := by
  refine packed_advance (k := 8192) block330 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block332 : Safe 5439495 ⟨376902, 5439479, 16, 132⟩ := by
  refine packed_advance (k := 8192) block331 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block333 : Safe 5455879 ⟨377956, 5455867, 8, 151⟩ := by
  refine packed_advance (k := 8192) block332 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block334 : Safe 5472263 ⟨379013, 5472239, 12, 169⟩ := by
  refine packed_advance (k := 8192) block333 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block335 : Safe 5488647 ⟨380060, 5488607, 6, 173⟩ := by
  refine packed_advance (k := 8192) block334 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block336 : Safe 5505031 ⟨381112, 5505023, 22, 159⟩ := by
  refine packed_advance (k := 8192) block335 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block337 : Safe 5521415 ⟨382157, 5521393, 2, 149⟩ := by
  refine packed_advance (k := 8192) block336 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block338 : Safe 5537799 ⟨383217, 5537789, 6, 134⟩ := by
  refine packed_advance (k := 8192) block337 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block339 : Safe 5554183 ⟨384249, 5554169, 6, 165⟩ := by
  refine packed_advance (k := 8192) block338 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block340 : Safe 5570567 ⟨385310, 5570533, 14, 173⟩ := by
  refine packed_advance (k := 8192) block339 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block341 : Safe 5586951 ⟨386359, 5586943, 60, 167⟩ := by
  refine packed_advance (k := 8192) block340 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block342 : Safe 5603335 ⟨387407, 5603291, 24, 197⟩ := by
  refine packed_advance (k := 8192) block341 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block343 : Safe 5619719 ⟨388459, 5619709, 6, 172⟩ := by
  refine packed_advance (k := 8192) block342 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block344 : Safe 5636103 ⟨389512, 5636077, 8, 183⟩ := by
  refine packed_advance (k := 8192) block343 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block345 : Safe 5652487 ⟨390543, 5652469, 38, 161⟩ := by
  refine packed_advance (k := 8192) block344 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block346 : Safe 5668871 ⟨391581, 5668867, 38, 153⟩ := by
  refine packed_advance (k := 8192) block345 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block347 : Safe 5685255 ⟨392625, 5685241, 14, 131⟩ := by
  refine packed_advance (k := 8192) block346 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block348 : Safe 5701639 ⟨393710, 5701637, 10, 183⟩ := by
  refine packed_advance (k := 8192) block347 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block349 : Safe 5718023 ⟨394771, 5717977, 14, 178⟩ := by
  refine packed_advance (k := 8192) block348 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block350 : Safe 5734407 ⟨395816, 5734357, 14, 210⟩ := by
  refine packed_advance (k := 8192) block349 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block351 : Safe 5750791 ⟨396867, 5750747, 10, 190⟩ := by
  refine packed_advance (k := 8192) block350 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block352 : Safe 5767175 ⟨397907, 5767171, 2, 189⟩ := by
  refine packed_advance (k := 8192) block351 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block353 : Safe 5783559 ⟨398948, 5783551, 2, 214⟩ := by
  refine packed_advance (k := 8192) block352 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block354 : Safe 5799943 ⟨399987, 5799931, 2, 200⟩ := by
  refine packed_advance (k := 8192) block353 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block355 : Safe 5816327 ⟨401051, 5816303, 36, 192⟩ := by
  refine packed_advance (k := 8192) block354 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block356 : Safe 5832711 ⟨402094, 5832709, 30, 197⟩ := by
  refine packed_advance (k := 8192) block355 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block357 : Safe 5849095 ⟨403146, 5849089, 2, 201⟩ := by
  refine packed_advance (k := 8192) block356 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block358 : Safe 5865479 ⟨404178, 5865473, 6, 192⟩ := by
  refine packed_advance (k := 8192) block357 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block359 : Safe 5881863 ⟨405237, 5881831, 8, 222⟩ := by
  refine packed_advance (k := 8192) block358 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block360 : Safe 5898247 ⟨406314, 5898209, 10, 228⟩ := by
  refine packed_advance (k := 8192) block359 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block361 : Safe 5914631 ⟨407392, 5914627, 18, 199⟩ := by
  refine packed_advance (k := 8192) block360 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block362 : Safe 5931015 ⟨408458, 5930963, 6, 165⟩ := by
  refine packed_advance (k := 8192) block361 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block363 : Safe 5947399 ⟨409507, 5947397, 6, 164⟩ := by
  refine packed_advance (k := 8192) block362 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block364 : Safe 5963783 ⟨410553, 5963773, 12, 154⟩ := by
  refine packed_advance (k := 8192) block363 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block365 : Safe 5980167 ⟨411588, 5980151, 22, 153⟩ := by
  refine packed_advance (k := 8192) block364 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block366 : Safe 5996551 ⟨412628, 5996539, 12, 135⟩ := by
  refine packed_advance (k := 8192) block365 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block367 : Safe 6012935 ⟨413694, 6012899, 6, 171⟩ := by
  refine packed_advance (k := 8192) block366 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block368 : Safe 6029319 ⟨414770, 6029299, 18, 203⟩ := by
  refine packed_advance (k := 8192) block367 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block369 : Safe 6045703 ⟨415781, 6045701, 22, 190⟩ := by
  refine packed_advance (k := 8192) block368 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block370 : Safe 6062087 ⟨416824, 6062053, 14, 227⟩ := by
  refine packed_advance (k := 8192) block369 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block371 : Safe 6078471 ⟨417872, 6078451, 12, 248⟩ := by
  refine packed_advance (k := 8192) block370 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block372 : Safe 6094855 ⟨418898, 6094807, 20, 273⟩ := by
  refine packed_advance (k := 8192) block371 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block373 : Safe 6111239 ⟨419976, 6111233, 4, 278⟩ := by
  refine packed_advance (k := 8192) block372 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block374 : Safe 6127623 ⟨421015, 6127609, 6, 311⟩ := by
  refine packed_advance (k := 8192) block373 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block375 : Safe 6144007 ⟨422062, 6144001, 2, 328⟩ := by
  refine packed_advance (k := 8192) block374 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block376 : Safe 6160391 ⟨423118, 6160381, 2, 339⟩ := by
  refine packed_advance (k := 8192) block375 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block377 : Safe 6176775 ⟨424171, 6176747, 6, 341⟩ := by
  refine packed_advance (k := 8192) block376 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block378 : Safe 6193159 ⟨425185, 6193157, 24, 371⟩ := by
  refine packed_advance (k := 8192) block377 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block379 : Safe 6209543 ⟨426258, 6209537, 10, 357⟩ := by
  refine packed_advance (k := 8192) block378 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block380 : Safe 6225927 ⟨427275, 6225917, 18, 361⟩ := by
  refine packed_advance (k := 8192) block379 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block381 : Safe 6242311 ⟨428334, 6242263, 2, 378⟩ := by
  refine packed_advance (k := 8192) block380 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block382 : Safe 6258695 ⟨429386, 6258689, 12, 379⟩ := by
  refine packed_advance (k := 8192) block381 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block383 : Safe 6275079 ⟨430437, 6275077, 24, 343⟩ := by
  refine packed_advance (k := 8192) block382 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block384 : Safe 6291463 ⟨431501, 6291449, 12, 332⟩ := by
  refine packed_advance (k := 8192) block383 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block385 : Safe 6307847 ⟨432589, 6307841, 10, 308⟩ := by
  refine packed_advance (k := 8192) block384 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block386 : Safe 6324231 ⟨433627, 6324223, 20, 334⟩ := by
  refine packed_advance (k := 8192) block385 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block387 : Safe 6340615 ⟨434668, 6340597, 24, 335⟩ := by
  refine packed_advance (k := 8192) block386 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block388 : Safe 6356999 ⟨435710, 6356983, 2, 346⟩ := by
  refine packed_advance (k := 8192) block387 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block389 : Safe 6373383 ⟨436729, 6373363, 26, 329⟩ := by
  refine packed_advance (k := 8192) block388 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block390 : Safe 6389767 ⟨437743, 6389749, 8, 298⟩ := by
  refine packed_advance (k := 8192) block389 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block391 : Safe 6406151 ⟨438799, 6406123, 12, 308⟩ := by
  refine packed_advance (k := 8192) block390 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block392 : Safe 6422535 ⟨439839, 6422531, 12, 309⟩ := by
  refine packed_advance (k := 8192) block391 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block393 : Safe 6438919 ⟨440861, 6438911, 18, 350⟩ := by
  refine packed_advance (k := 8192) block392 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block394 : Safe 6455303 ⟨441921, 6455297, 34, 358⟩ := by
  refine packed_advance (k := 8192) block393 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block395 : Safe 6471687 ⟨442962, 6471677, 10, 369⟩ := by
  refine packed_advance (k := 8192) block394 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block396 : Safe 6488071 ⟨443986, 6488023, 20, 354⟩ := by
  refine packed_advance (k := 8192) block395 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block397 : Safe 6504455 ⟨445060, 6504419, 18, 374⟩ := by
  refine packed_advance (k := 8192) block396 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block398 : Safe 6520839 ⟨446095, 6520837, 6, 335⟩ := by
  refine packed_advance (k := 8192) block397 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block399 : Safe 6537223 ⟨447139, 6537217, 6, 340⟩ := by
  refine packed_advance (k := 8192) block398 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block400 : Safe 6553607 ⟨448181, 6553577, 6, 317⟩ := by
  refine packed_advance (k := 8192) block399 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block401 : Safe 6569991 ⟨449226, 6569987, 16, 312⟩ := by
  refine packed_advance (k := 8192) block400 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block402 : Safe 6586375 ⟨450297, 6586373, 16, 307⟩ := by
  refine packed_advance (k := 8192) block401 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block403 : Safe 6602759 ⟨451338, 6602753, 16, 312⟩ := by
  refine packed_advance (k := 8192) block402 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block404 : Safe 6619143 ⟨452413, 6619141, 2, 326⟩ := by
  refine packed_advance (k := 8192) block403 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block405 : Safe 6635527 ⟨453415, 6635521, 8, 357⟩ := by
  refine packed_advance (k := 8192) block404 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block406 : Safe 6651911 ⟨454451, 6651907, 50, 387⟩ := by
  refine packed_advance (k := 8192) block405 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block407 : Safe 6668295 ⟨455485, 6668273, 4, 401⟩ := by
  refine packed_advance (k := 8192) block406 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block408 : Safe 6684679 ⟨456518, 6684677, 4, 389⟩ := by
  refine packed_advance (k := 8192) block407 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block409 : Safe 6701063 ⟨457563, 6701039, 10, 390⟩ := by
  refine packed_advance (k := 8192) block408 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block410 : Safe 6717447 ⟨458635, 6717433, 6, 370⟩ := by
  refine packed_advance (k := 8192) block409 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block411 : Safe 6733831 ⟨459678, 6733823, 6, 363⟩ := by
  refine packed_advance (k := 8192) block410 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block412 : Safe 6750215 ⟨460717, 6750209, 6, 348⟩ := by
  refine packed_advance (k := 8192) block411 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block413 : Safe 6766599 ⟨461773, 6766583, 4, 350⟩ := by
  refine packed_advance (k := 8192) block412 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block414 : Safe 6782983 ⟨462805, 6782977, 8, 370⟩ := by
  refine packed_advance (k := 8192) block413 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block415 : Safe 6799367 ⟨463830, 6799363, 20, 381⟩ := by
  refine packed_advance (k := 8192) block414 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block416 : Safe 6815751 ⟨464881, 6815749, 8, 396⟩ := by
  refine packed_advance (k := 8192) block415 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block417 : Safe 6832135 ⟨465924, 6832103, 4, 379⟩ := by
  refine packed_advance (k := 8192) block416 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block418 : Safe 6848519 ⟨466968, 6848509, 26, 391⟩ := by
  refine packed_advance (k := 8192) block417 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block419 : Safe 6864903 ⟨468043, 6864881, 28, 389⟩ := by
  refine packed_advance (k := 8192) block418 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block420 : Safe 6881287 ⟨469088, 6881269, 6, 370⟩ := by
  refine packed_advance (k := 8192) block419 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block421 : Safe 6897671 ⟨470141, 6897659, 16, 392⟩ := by
  refine packed_advance (k := 8192) block420 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block422 : Safe 6914055 ⟨471171, 6914021, 18, 409⟩ := by
  refine packed_advance (k := 8192) block421 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block423 : Safe 6930439 ⟨472202, 6930431, 22, 395⟩ := by
  refine packed_advance (k := 8192) block422 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block424 : Safe 6946823 ⟨473247, 6946817, 4, 390⟩ := by
  refine packed_advance (k := 8192) block423 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block425 : Safe 6963207 ⟨474315, 6963199, 20, 365⟩ := by
  refine packed_advance (k := 8192) block424 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block426 : Safe 6979591 ⟨475355, 6979579, 6, 345⟩ := by
  refine packed_advance (k := 8192) block425 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block427 : Safe 6995975 ⟨476387, 6995957, 6, 368⟩ := by
  refine packed_advance (k := 8192) block426 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block428 : Safe 7012359 ⟨477414, 7012337, 4, 351⟩ := by
  refine packed_advance (k := 8192) block427 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block429 : Safe 7028743 ⟨478480, 7028741, 22, 371⟩ := by
  refine packed_advance (k := 8192) block428 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block430 : Safe 7045127 ⟨479542, 7045111, 2, 364⟩ := by
  refine packed_advance (k := 8192) block429 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block431 : Safe 7061511 ⟨480584, 7061501, 12, 350⟩ := by
  refine packed_advance (k := 8192) block430 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block432 : Safe 7077895 ⟨481615, 7077893, 10, 382⟩ := by
  refine packed_advance (k := 8192) block431 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block433 : Safe 7094279 ⟨482658, 7094251, 18, 394⟩ := by
  refine packed_advance (k := 8192) block432 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block434 : Safe 7110663 ⟨483716, 7110661, 2, 404⟩ := by
  refine packed_advance (k := 8192) block433 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block435 : Safe 7127047 ⟨484730, 7127039, 12, 411⟩ := by
  refine packed_advance (k := 8192) block434 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block436 : Safe 7143431 ⟨485754, 7143421, 2, 444⟩ := by
  refine packed_advance (k := 8192) block435 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block437 : Safe 7159815 ⟨486795, 7159813, 2, 462⟩ := by
  refine packed_advance (k := 8192) block436 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block438 : Safe 7176199 ⟨487819, 7176181, 2, 468⟩ := by
  refine packed_advance (k := 8192) block437 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block439 : Safe 7192583 ⟨488857, 7192579, 6, 491⟩ := by
  refine packed_advance (k := 8192) block438 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block440 : Safe 7208967 ⟨489886, 7208951, 10, 519⟩ := by
  refine packed_advance (k := 8192) block439 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block441 : Safe 7225351 ⟨490926, 7225349, 22, 509⟩ := by
  refine packed_advance (k := 8192) block440 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block442 : Safe 7241735 ⟨491959, 7241723, 22, 502⟩ := by
  refine packed_advance (k := 8192) block441 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block443 : Safe 7258119 ⟨493001, 7258109, 16, 514⟩ := by
  refine packed_advance (k := 8192) block442 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block444 : Safe 7274503 ⟨494050, 7274489, 10, 529⟩ := by
  refine packed_advance (k := 8192) block443 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block445 : Safe 7290887 ⟨495089, 7290883, 20, 535⟩ := by
  refine packed_advance (k := 8192) block444 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block446 : Safe 7307271 ⟨496117, 7307239, 20, 521⟩ := by
  refine packed_advance (k := 8192) block445 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block447 : Safe 7323655 ⟨497155, 7323647, 24, 499⟩ := by
  refine packed_advance (k := 8192) block446 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block448 : Safe 7340039 ⟨498177, 7340033, 24, 479⟩ := by
  refine packed_advance (k := 8192) block447 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block449 : Safe 7356423 ⟨499213, 7356421, 12, 520⟩ := by
  refine packed_advance (k := 8192) block448 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block450 : Safe 7372807 ⟨500241, 7372753, 32, 523⟩ := by
  refine packed_advance (k := 8192) block449 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block451 : Safe 7389191 ⟨501293, 7389181, 32, 496⟩ := by
  refine packed_advance (k := 8192) block450 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block452 : Safe 7405575 ⟨502304, 7405571, 24, 499⟩ := by
  refine packed_advance (k := 8192) block451 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block453 : Safe 7421959 ⟨503345, 7421923, 32, 497⟩ := by
  refine packed_advance (k := 8192) block452 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block454 : Safe 7438343 ⟨504379, 7438339, 2, 475⟩ := by
  refine packed_advance (k := 8192) block453 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block455 : Safe 7454727 ⟨505432, 7454701, 50, 510⟩ := by
  refine packed_advance (k := 8192) block454 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block456 : Safe 7471111 ⟨506438, 7471099, 18, 506⟩ := by
  refine packed_advance (k := 8192) block455 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block457 : Safe 7487495 ⟨507492, 7487453, 4, 497⟩ := by
  refine packed_advance (k := 8192) block456 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block458 : Safe 7503879 ⟨508496, 7503877, 8, 511⟩ := by
  refine packed_advance (k := 8192) block457 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block459 : Safe 7520263 ⟨509526, 7520221, 12, 497⟩ := by
  refine packed_advance (k := 8192) block458 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block460 : Safe 7536647 ⟨510552, 7536637, 48, 519⟩ := by
  refine packed_advance (k := 8192) block459 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block461 : Safe 7553031 ⟨511619, 7553027, 10, 533⟩ := by
  refine packed_advance (k := 8192) block460 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block462 : Safe 7569415 ⟨512631, 7569409, 20, 526⟩ := by
  refine packed_advance (k := 8192) block461 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block463 : Safe 7585799 ⟨513644, 7585789, 18, 541⟩ := by
  refine packed_advance (k := 8192) block462 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block464 : Safe 7602183 ⟨514704, 7602151, 8, 548⟩ := by
  refine packed_advance (k := 8192) block463 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block465 : Safe 7618567 ⟨515748, 7618549, 2, 509⟩ := by
  refine packed_advance (k := 8192) block464 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block466 : Safe 7634951 ⟨516786, 7634933, 4, 518⟩ := by
  refine packed_advance (k := 8192) block465 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block467 : Safe 7651335 ⟨517817, 7651289, 12, 520⟩ := by
  refine packed_advance (k := 8192) block466 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block468 : Safe 7667719 ⟨518854, 7667713, 2, 545⟩ := by
  refine packed_advance (k := 8192) block467 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block469 : Safe 7684103 ⟨519883, 7684091, 4, 575⟩ := by
  refine packed_advance (k := 8192) block468 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block470 : Safe 7700487 ⟨520938, 7700479, 8, 589⟩ := by
  refine packed_advance (k := 8192) block469 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block471 : Safe 7716871 ⟨521963, 7716847, 14, 589⟩ := by
  refine packed_advance (k := 8192) block470 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block472 : Safe 7733255 ⟨522988, 7733251, 18, 572⟩ := by
  refine packed_advance (k := 8192) block471 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block473 : Safe 7749639 ⟨524006, 7749611, 18, 584⟩ := by
  refine packed_advance (k := 8192) block472 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block474 : Safe 7766023 ⟨525034, 7766021, 12, 569⟩ := by
  refine packed_advance (k := 8192) block473 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block475 : Safe 7782407 ⟨526068, 7782403, 26, 587⟩ := by
  refine packed_advance (k := 8192) block474 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block476 : Safe 7798791 ⟨527071, 7798783, 30, 596⟩ := by
  refine packed_advance (k := 8192) block475 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block477 : Safe 7815175 ⟨528136, 7815169, 6, 611⟩ := by
  refine packed_advance (k := 8192) block476 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block478 : Safe 7831559 ⟨529147, 7831517, 6, 637⟩ := by
  refine packed_advance (k := 8192) block477 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block479 : Safe 7847943 ⟨530217, 7847941, 14, 677⟩ := by
  refine packed_advance (k := 8192) block478 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block480 : Safe 7864327 ⟨531251, 7864301, 10, 696⟩ := by
  refine packed_advance (k := 8192) block479 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block481 : Safe 7880711 ⟨532285, 7880693, 22, 720⟩ := by
  refine packed_advance (k := 8192) block480 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block482 : Safe 7897095 ⟨533327, 7897063, 14, 712⟩ := by
  refine packed_advance (k := 8192) block481 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block483 : Safe 7913479 ⟨534348, 7913473, 6, 699⟩ := by
  refine packed_advance (k := 8192) block482 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block484 : Safe 7929863 ⟨535374, 7929833, 4, 694⟩ := by
  refine packed_advance (k := 8192) block483 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block485 : Safe 7946247 ⟨536416, 7946233, 44, 724⟩ := by
  refine packed_advance (k := 8192) block484 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block486 : Safe 7962631 ⟨537430, 7962607, 14, 721⟩ := by
  refine packed_advance (k := 8192) block485 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block487 : Safe 7979015 ⟨538473, 7979009, 28, 704⟩ := by
  refine packed_advance (k := 8192) block486 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block488 : Safe 7995399 ⟨539493, 7995397, 6, 688⟩ := by
  refine packed_advance (k := 8192) block487 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block489 : Safe 8011783 ⟨540516, 8011781, 18, 687⟩ := by
  refine packed_advance (k := 8192) block488 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block490 : Safe 8028167 ⟨541541, 8028151, 30, 670⟩ := by
  refine packed_advance (k := 8192) block489 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block491 : Safe 8044551 ⟨542557, 8044529, 22, 650⟩ := by
  refine packed_advance (k := 8192) block490 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block492 : Safe 8060935 ⟨543604, 8060891, 10, 661⟩ := by
  refine packed_advance (k := 8192) block491 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block493 : Safe 8077319 ⟨544629, 8077271, 12, 672⟩ := by
  refine packed_advance (k := 8192) block492 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block494 : Safe 8093703 ⟨545637, 8093699, 10, 667⟩ := by
  refine packed_advance (k := 8192) block493 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block495 : Safe 8110087 ⟨546645, 8110043, 10, 670⟩ := by
  refine packed_advance (k := 8192) block494 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block496 : Safe 8126471 ⟨547711, 8126453, 4, 666⟩ := by
  refine packed_advance (k := 8192) block495 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block497 : Safe 8142855 ⟨548711, 8142853, 14, 700⟩ := by
  refine packed_advance (k := 8192) block496 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block498 : Safe 8159239 ⟨549752, 8159233, 14, 694⟩ := by
  refine packed_advance (k := 8192) block497 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block499 : Safe 8175623 ⟨550772, 8175619, 42, 670⟩ := by
  refine packed_advance (k := 8192) block498 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block500 : Safe 8192007 ⟨551814, 8192003, 12, 698⟩ := by
  refine packed_advance (k := 8192) block499 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block501 : Safe 8208391 ⟨552857, 8208383, 6, 715⟩ := by
  refine packed_advance (k := 8192) block500 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block502 : Safe 8224775 ⟨553882, 8224763, 12, 739⟩ := by
  refine packed_advance (k := 8192) block501 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block503 : Safe 8241159 ⟨554924, 8241143, 4, 730⟩ := by
  refine packed_advance (k := 8192) block502 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block504 : Safe 8257543 ⟨555941, 8257537, 6, 716⟩ := by
  refine packed_advance (k := 8192) block503 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block505 : Safe 8273927 ⟨556957, 8273921, 22, 704⟩ := by
  refine packed_advance (k := 8192) block504 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block506 : Safe 8290311 ⟨557991, 8290309, 12, 715⟩ := by
  refine packed_advance (k := 8192) block505 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block507 : Safe 8306695 ⟨559034, 8306687, 6, 724⟩ := by
  refine packed_advance (k := 8192) block506 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block508 : Safe 8323079 ⟨560058, 8323069, 26, 725⟩ := by
  refine packed_advance (k := 8192) block507 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block509 : Safe 8339463 ⟨561069, 8339453, 4, 733⟩ := by
  refine packed_advance (k := 8192) block508 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block510 : Safe 8355847 ⟨562128, 8355827, 10, 723⟩ := by
  refine packed_advance (k := 8192) block509 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block511 : Safe 8372231 ⟨563125, 8372227, 8, 726⟩ := by
  refine packed_advance (k := 8192) block510 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block512 : Safe 8388615 ⟨564162, 8388593, 6, 744⟩ := by
  refine packed_advance (k := 8192) block511 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block513 : Safe 8404999 ⟨565184, 8404997, 4, 745⟩ := by
  refine packed_advance (k := 8192) block512 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block514 : Safe 8421383 ⟨566213, 8421251, 10, 725⟩ := by
  refine packed_advance (k := 8192) block513 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block515 : Safe 8437767 ⟨567227, 8437733, 6, 736⟩ := by
  refine packed_advance (k := 8192) block514 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block516 : Safe 8454151 ⟨568233, 8454143, 4, 772⟩ := by
  refine packed_advance (k := 8192) block515 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block517 : Safe 8470535 ⟨569251, 8470531, 24, 773⟩ := by
  refine packed_advance (k := 8192) block516 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block518 : Safe 8486919 ⟨570304, 8486917, 14, 766⟩ := by
  refine packed_advance (k := 8192) block517 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block519 : Safe 8503303 ⟨571333, 8503289, 6, 750⟩ := by
  refine packed_advance (k := 8192) block518 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block520 : Safe 8519687 ⟨572365, 8519681, 34, 774⟩ := by
  refine packed_advance (k := 8192) block519 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block521 : Safe 8536071 ⟨573414, 8536069, 26, 790⟩ := by
  refine packed_advance (k := 8192) block520 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block522 : Safe 8552455 ⟨574441, 8552443, 6, 787⟩ := by
  refine packed_advance (k := 8192) block521 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block523 : Safe 8568839 ⟨575459, 8568823, 36, 792⟩ := by
  refine packed_advance (k := 8192) block522 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block524 : Safe 8585223 ⟨576519, 8585209, 18, 827⟩ := by
  refine packed_advance (k := 8192) block523 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block525 : Safe 8601607 ⟨577540, 8601587, 6, 847⟩ := by
  refine packed_advance (k := 8192) block524 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block526 : Safe 8617991 ⟨578579, 8617949, 6, 870⟩ := by
  refine packed_advance (k := 8192) block525 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block527 : Safe 8634375 ⟨579591, 8634371, 12, 845⟩ := by
  refine packed_advance (k := 8192) block526 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block528 : Safe 8650759 ⟨580619, 8650753, 26, 814⟩ := by
  refine packed_advance (k := 8192) block527 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block529 : Safe 8667143 ⟨581656, 8667137, 16, 812⟩ := by
  refine packed_advance (k := 8192) block528 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block530 : Safe 8683527 ⟨582667, 8683523, 6, 801⟩ := by
  refine packed_advance (k := 8192) block529 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block531 : Safe 8699911 ⟨583705, 8699893, 14, 812⟩ := by
  refine packed_advance (k := 8192) block530 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block532 : Safe 8716295 ⟨584751, 8716289, 6, 819⟩ := by
  refine packed_advance (k := 8192) block531 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block533 : Safe 8732679 ⟨585791, 8732677, 24, 803⟩ := by
  refine packed_advance (k := 8192) block532 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block534 : Safe 8749063 ⟨586798, 8749049, 30, 775⟩ := by
  refine packed_advance (k := 8192) block533 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block535 : Safe 8765447 ⟨587844, 8765437, 8, 745⟩ := by
  refine packed_advance (k := 8192) block534 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block536 : Safe 8781831 ⟨588866, 8781797, 4, 739⟩ := by
  refine packed_advance (k := 8192) block535 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block537 : Safe 8798215 ⟨589895, 8798201, 28, 766⟩ := by
  refine packed_advance (k := 8192) block536 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block538 : Safe 8814599 ⟨590909, 8814593, 16, 773⟩ := by
  refine packed_advance (k := 8192) block537 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block539 : Safe 8830983 ⟨591932, 8830961, 4, 779⟩ := by
  refine packed_advance (k := 8192) block538 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block540 : Safe 8847367 ⟨592936, 8847359, 6, 780⟩ := by
  refine packed_advance (k := 8192) block539 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block541 : Safe 8863751 ⟨593957, 8863703, 6, 756⟩ := by
  refine packed_advance (k := 8192) block540 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block542 : Safe 8880135 ⟨594979, 8880107, 6, 748⟩ := by
  refine packed_advance (k := 8192) block541 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block543 : Safe 8896519 ⟨596001, 8896507, 20, 771⟩ := by
  refine packed_advance (k := 8192) block542 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block544 : Safe 8912903 ⟨597015, 8912887, 24, 766⟩ := by
  refine packed_advance (k := 8192) block543 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block545 : Safe 8929287 ⟨598070, 8929253, 22, 728⟩ := by
  refine packed_advance (k := 8192) block544 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block546 : Safe 8945671 ⟨599086, 8945669, 6, 734⟩ := by
  refine packed_advance (k := 8192) block545 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block547 : Safe 8962055 ⟨600099, 8962039, 12, 726⟩ := by
  refine packed_advance (k := 8192) block546 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block548 : Safe 8978439 ⟨601107, 8978381, 4, 701⟩ := by
  refine packed_advance (k := 8192) block547 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block549 : Safe 8994823 ⟨602154, 8994781, 2, 673⟩ := by
  refine packed_advance (k := 8192) block548 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block550 : Safe 9011207 ⟨603142, 9011201, 18, 665⟩ := by
  refine packed_advance (k := 8192) block549 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block551 : Safe 9027591 ⟨604155, 9027587, 28, 665⟩ := by
  refine packed_advance (k := 8192) block550 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block552 : Safe 9043975 ⟨605169, 9043967, 4, 658⟩ := by
  refine packed_advance (k := 8192) block551 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block553 : Safe 9060359 ⟨606181, 9060349, 26, 659⟩ := by
  refine packed_advance (k := 8192) block552 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block554 : Safe 9076743 ⟨607197, 9076733, 10, 654⟩ := by
  refine packed_advance (k := 8192) block553 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block555 : Safe 9093127 ⟨608243, 9093121, 12, 651⟩ := by
  refine packed_advance (k := 8192) block554 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block556 : Safe 9109511 ⟨609267, 9109483, 14, 652⟩ := by
  refine packed_advance (k := 8192) block555 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block557 : Safe 9125895 ⟨610262, 9125891, 4, 645⟩ := by
  refine packed_advance (k := 8192) block556 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block558 : Safe 9142279 ⟨611305, 9142229, 22, 648⟩ := by
  refine packed_advance (k := 8192) block557 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block559 : Safe 9158663 ⟨612311, 9158651, 52, 680⟩ := by
  refine packed_advance (k := 8192) block558 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block560 : Safe 9175047 ⟨613333, 9175037, 24, 687⟩ := by
  refine packed_advance (k := 8192) block559 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block561 : Safe 9191431 ⟨614373, 9191423, 6, 655⟩ := by
  refine packed_advance (k := 8192) block560 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block562 : Safe 9207815 ⟨615392, 9207787, 14, 655⟩ := by
  refine packed_advance (k := 8192) block561 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block563 : Safe 9224199 ⟨616438, 9224197, 6, 646⟩ := by
  refine packed_advance (k := 8192) block562 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block564 : Safe 9240583 ⟨617463, 9240523, 14, 609⟩ := by
  refine packed_advance (k := 8192) block563 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block565 : Safe 9256967 ⟨618492, 9256963, 6, 618⟩ := by
  refine packed_advance (k := 8192) block564 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block566 : Safe 9273351 ⟨619510, 9273323, 6, 606⟩ := by
  refine packed_advance (k := 8192) block565 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block567 : Safe 9289735 ⟨620525, 9289733, 70, 630⟩ := by
  refine packed_advance (k := 8192) block566 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block568 : Safe 9306119 ⟨621558, 9306097, 18, 630⟩ := by
  refine packed_advance (k := 8192) block567 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block569 : Safe 9322503 ⟨622560, 9322501, 8, 620⟩ := by
  refine packed_advance (k := 8192) block568 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block570 : Safe 9338887 ⟨623600, 9338881, 18, 651⟩ := by
  refine packed_advance (k := 8192) block569 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block571 : Safe 9355271 ⟨624624, 9355267, 18, 661⟩ := by
  refine packed_advance (k := 8192) block570 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block572 : Safe 9371655 ⟨625656, 9371651, 22, 644⟩ := by
  refine packed_advance (k := 8192) block571 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block573 : Safe 9388039 ⟨626658, 9388031, 24, 665⟩ := by
  refine packed_advance (k := 8192) block572 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block574 : Safe 9404423 ⟨627669, 9404399, 6, 713⟩ := by
  refine packed_advance (k := 8192) block573 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block575 : Safe 9420807 ⟨628687, 9420793, 36, 735⟩ := by
  refine packed_advance (k := 8192) block574 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block576 : Safe 9437191 ⟨629686, 9437189, 10, 726⟩ := by
  refine packed_advance (k := 8192) block575 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block577 : Safe 9453575 ⟨630704, 9453569, 10, 736⟩ := by
  refine packed_advance (k := 8192) block576 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block578 : Safe 9469959 ⟨631719, 9469939, 2, 714⟩ := by
  refine packed_advance (k := 8192) block577 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block579 : Safe 9486343 ⟨632731, 9486331, 14, 726⟩ := by
  refine packed_advance (k := 8192) block578 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block580 : Safe 9502727 ⟨633755, 9502723, 2, 721⟩ := by
  refine packed_advance (k := 8192) block579 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block581 : Safe 9519111 ⟨634771, 9519109, 36, 726⟩ := by
  refine packed_advance (k := 8192) block580 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block582 : Safe 9535495 ⟨635803, 9535469, 18, 748⟩ := by
  refine packed_advance (k := 8192) block581 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block583 : Safe 9551879 ⟨636803, 9551837, 4, 726⟩ := by
  refine packed_advance (k := 8192) block582 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block584 : Safe 9568263 ⟨637820, 9568259, 40, 741⟩ := by
  refine packed_advance (k := 8192) block583 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block585 : Safe 9584647 ⟨638885, 9584639, 6, 715⟩ := by
  refine packed_advance (k := 8192) block584 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block586 : Safe 9601031 ⟨639915, 9601027, 14, 692⟩ := by
  refine packed_advance (k := 8192) block585 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block587 : Safe 9617415 ⟨640926, 9617371, 2, 681⟩ := by
  refine packed_advance (k := 8192) block586 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block588 : Safe 9633799 ⟨641939, 9633797, 10, 702⟩ := by
  refine packed_advance (k := 8192) block587 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block589 : Safe 9650183 ⟨642972, 9650171, 4, 695⟩ := by
  refine packed_advance (k := 8192) block588 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block590 : Safe 9666567 ⟨643991, 9666563, 12, 695⟩ := by
  refine packed_advance (k := 8192) block589 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block591 : Safe 9682951 ⟨645019, 9682919, 18, 693⟩ := by
  refine packed_advance (k := 8192) block590 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block592 : Safe 9699335 ⟨646005, 9699331, 8, 712⟩ := by
  refine packed_advance (k := 8192) block591 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block593 : Safe 9715719 ⟨647024, 9715709, 12, 708⟩ := by
  refine packed_advance (k := 8192) block592 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block594 : Safe 9732103 ⟨648052, 9732097, 6, 720⟩ := by
  refine packed_advance (k := 8192) block593 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block595 : Safe 9748487 ⟨649083, 9748469, 12, 735⟩ := by
  refine packed_advance (k := 8192) block594 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block596 : Safe 9764871 ⟨650081, 9764863, 14, 738⟩ := by
  refine packed_advance (k := 8192) block595 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block597 : Safe 9781255 ⟨651087, 9781249, 12, 738⟩ := by
  refine packed_advance (k := 8192) block596 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block598 : Safe 9797639 ⟨652113, 9797603, 52, 735⟩ := by
  refine packed_advance (k := 8192) block597 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block599 : Safe 9814023 ⟨653128, 9813997, 26, 723⟩ := by
  refine packed_advance (k := 8192) block598 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block600 : Safe 9830407 ⟨654169, 9830393, 16, 729⟩ := by
  refine packed_advance (k := 8192) block599 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block601 : Safe 9846791 ⟨655159, 9846779, 36, 749⟩ := by
  refine packed_advance (k := 8192) block600 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block602 : Safe 9863175 ⟨656180, 9863171, 22, 763⟩ := by
  refine packed_advance (k := 8192) block601 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block603 : Safe 9879559 ⟨657175, 9879557, 36, 753⟩ := by
  refine packed_advance (k := 8192) block602 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block604 : Safe 9895943 ⟨658197, 9895939, 50, 749⟩ := by
  refine packed_advance (k := 8192) block603 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block605 : Safe 9912327 ⟨659196, 9912313, 2, 763⟩ := by
  refine packed_advance (k := 8192) block604 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block606 : Safe 9928711 ⟨660195, 9928693, 14, 763⟩ := by
  refine packed_advance (k := 8192) block605 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block607 : Safe 9945095 ⟨661226, 9945077, 6, 749⟩ := by
  refine packed_advance (k := 8192) block606 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block608 : Safe 9961479 ⟨662225, 9961463, 4, 745⟩ := by
  refine packed_advance (k := 8192) block607 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block609 : Safe 9977863 ⟨663238, 9977839, 20, 742⟩ := by
  refine packed_advance (k := 8192) block608 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block610 : Safe 9994247 ⟨664227, 9994223, 4, 736⟩ := by
  refine packed_advance (k := 8192) block609 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block611 : Safe 10010631 ⟨665236, 10010629, 36, 757⟩ := by
  refine packed_advance (k := 8192) block610 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block612 : Safe 10027015 ⟨666269, 10027009, 30, 723⟩ := by
  refine packed_advance (k := 8192) block611 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block613 : Safe 10043399 ⟨667291, 10043351, 4, 686⟩ := by
  refine packed_advance (k := 8192) block612 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block614 : Safe 10059783 ⟨668322, 10059761, 4, 705⟩ := by
  refine packed_advance (k := 8192) block613 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block615 : Safe 10076167 ⟨669331, 10076161, 2, 698⟩ := by
  refine packed_advance (k := 8192) block614 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block616 : Safe 10092551 ⟨670352, 10092547, 8, 686⟩ := by
  refine packed_advance (k := 8192) block615 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block617 : Safe 10108935 ⟨671367, 10108933, 6, 682⟩ := by
  refine packed_advance (k := 8192) block616 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block618 : Safe 10125319 ⟨672389, 10125317, 10, 682⟩ := by
  refine packed_advance (k := 8192) block617 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block619 : Safe 10141703 ⟨673401, 10141667, 36, 665⟩ := by
  refine packed_advance (k := 8192) block618 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block620 : Safe 10158087 ⟨674424, 10158079, 2, 669⟩ := by
  refine packed_advance (k := 8192) block619 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block621 : Safe 10174471 ⟨675423, 10174457, 4, 660⟩ := by
  refine packed_advance (k := 8192) block620 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block622 : Safe 10190855 ⟨676426, 10190827, 8, 664⟩ := by
  refine packed_advance (k := 8192) block621 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block623 : Safe 10207239 ⟨677425, 10207229, 28, 648⟩ := by
  refine packed_advance (k := 8192) block622 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block624 : Safe 10223623 ⟨678427, 10223621, 4, 681⟩ := by
  refine packed_advance (k := 8192) block623 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block625 : Safe 10240007 ⟨679460, 10239989, 16, 680⟩ := by
  refine packed_advance (k := 8192) block624 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block626 : Safe 10256391 ⟨680469, 10256369, 16, 701⟩ := by
  refine packed_advance (k := 8192) block625 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block627 : Safe 10272775 ⟨681497, 10272767, 4, 690⟩ := by
  refine packed_advance (k := 8192) block626 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block628 : Safe 10289159 ⟨682512, 10289141, 12, 724⟩ := by
  refine packed_advance (k := 8192) block627 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block629 : Safe 10305543 ⟨683511, 10305539, 18, 716⟩ := by
  refine packed_advance (k := 8192) block628 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block630 : Safe 10321927 ⟨684517, 10321919, 18, 709⟩ := by
  refine packed_advance (k := 8192) block629 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block631 : Safe 10338311 ⟨685552, 10338287, 18, 708⟩ := by
  refine packed_advance (k := 8192) block630 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block632 : Safe 10354695 ⟨686546, 10354667, 10, 694⟩ := by
  refine packed_advance (k := 8192) block631 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block633 : Safe 10371079 ⟨687583, 10371077, 18, 680⟩ := by
  refine packed_advance (k := 8192) block632 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block634 : Safe 10387463 ⟨688587, 10387427, 30, 688⟩ := by
  refine packed_advance (k := 8192) block633 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block635 : Safe 10403847 ⟨689631, 10403839, 8, 698⟩ := by
  refine packed_advance (k := 8192) block634 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block636 : Safe 10420231 ⟨690645, 10420217, 34, 716⟩ := by
  refine packed_advance (k := 8192) block635 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block637 : Safe 10436615 ⟨691663, 10436609, 6, 700⟩ := by
  refine packed_advance (k := 8192) block636 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block638 : Safe 10452999 ⟨692668, 10452997, 24, 729⟩ := by
  refine packed_advance (k := 8192) block637 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block639 : Safe 10469383 ⟨693706, 10469363, 42, 733⟩ := by
  refine packed_advance (k := 8192) block638 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block640 : Safe 10485767 ⟨694715, 10485751, 20, 725⟩ := by
  refine packed_advance (k := 8192) block639 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block641 : Safe 10502151 ⟨695741, 10502143, 12, 757⟩ := by
  refine packed_advance (k := 8192) block640 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block642 : Safe 10518535 ⟨696755, 10518527, 4, 764⟩ := by
  refine packed_advance (k := 8192) block641 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block643 : Safe 10534919 ⟨697748, 10534913, 10, 782⟩ := by
  refine packed_advance (k := 8192) block642 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block644 : Safe 10551303 ⟨698782, 10551301, 38, 780⟩ := by
  refine packed_advance (k := 8192) block643 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block645 : Safe 10567687 ⟨699809, 10567679, 6, 769⟩ := by
  refine packed_advance (k := 8192) block644 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block646 : Safe 10584071 ⟨700801, 10584061, 32, 774⟩ := by
  refine packed_advance (k := 8192) block645 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block647 : Safe 10600455 ⟨701814, 10600439, 28, 758⟩ := by
  refine packed_advance (k := 8192) block646 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block648 : Safe 10616839 ⟨702825, 10616831, 40, 763⟩ := by
  refine packed_advance (k := 8192) block647 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block649 : Safe 10633223 ⟨703836, 10633219, 26, 750⟩ := by
  refine packed_advance (k := 8192) block648 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block650 : Safe 10649607 ⟨704868, 10649593, 12, 764⟩ := by
  refine packed_advance (k := 8192) block649 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block651 : Safe 10665991 ⟨705867, 10665983, 4, 760⟩ := by
  refine packed_advance (k := 8192) block650 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block652 : Safe 10682375 ⟨706918, 10682339, 22, 745⟩ := by
  refine packed_advance (k := 8192) block651 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block653 : Safe 10698759 ⟨707937, 10698757, 26, 748⟩ := by
  refine packed_advance (k := 8192) block652 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block654 : Safe 10715143 ⟨708965, 10715141, 4, 746⟩ := by
  refine packed_advance (k := 8192) block653 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block655 : Safe 10731527 ⟨709966, 10731509, 10, 748⟩ := by
  refine packed_advance (k := 8192) block654 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block656 : Safe 10747911 ⟨710975, 10747903, 14, 734⟩ := by
  refine packed_advance (k := 8192) block655 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block657 : Safe 10764295 ⟨711975, 10764293, 82, 713⟩ := by
  refine packed_advance (k := 8192) block656 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block658 : Safe 10780679 ⟨712974, 10780673, 12, 716⟩ := by
  refine packed_advance (k := 8192) block657 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block659 : Safe 10797063 ⟨713970, 10797053, 10, 714⟩ := by
  refine packed_advance (k := 8192) block658 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block660 : Safe 10813447 ⟨714997, 10813423, 20, 693⟩ := by
  refine packed_advance (k := 8192) block659 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block661 : Safe 10829831 ⟨715980, 10829801, 30, 696⟩ := by
  refine packed_advance (k := 8192) block660 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block662 : Safe 10846215 ⟨717018, 10846193, 34, 706⟩ := by
  refine packed_advance (k := 8192) block661 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block663 : Safe 10862599 ⟨718038, 10862597, 6, 729⟩ := by
  refine packed_advance (k := 8192) block662 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block664 : Safe 10878983 ⟨719035, 10878979, 18, 722⟩ := by
  refine packed_advance (k := 8192) block663 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block665 : Safe 10895367 ⟨720039, 10895363, 4, 702⟩ := by
  refine packed_advance (k := 8192) block664 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block666 : Safe 10911751 ⟨721069, 10911731, 34, 703⟩ := by
  refine packed_advance (k := 8192) block665 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block667 : Safe 10928135 ⟨722087, 10928131, 30, 708⟩ := by
  refine packed_advance (k := 8192) block666 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block668 : Safe 10944519 ⟨723103, 10944511, 2, 700⟩ := by
  refine packed_advance (k := 8192) block667 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block669 : Safe 10960903 ⟨724116, 10960889, 18, 672⟩ := by
  refine packed_advance (k := 8192) block668 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block670 : Safe 10977287 ⟨725123, 10977259, 8, 700⟩ := by
  refine packed_advance (k := 8192) block669 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block671 : Safe 10993671 ⟨726127, 10993669, 32, 695⟩ := by
  refine packed_advance (k := 8192) block670 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block672 : Safe 11010055 ⟨727127, 11010037, 8, 666⟩ := by
  refine packed_advance (k := 8192) block671 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block673 : Safe 11026439 ⟨728125, 11026423, 26, 657⟩ := by
  refine packed_advance (k := 8192) block672 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block674 : Safe 11042823 ⟨729130, 11042813, 6, 689⟩ := by
  refine packed_advance (k := 8192) block673 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block675 : Safe 11059207 ⟨730170, 11059201, 14, 683⟩ := by
  refine packed_advance (k := 8192) block674 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block676 : Safe 11075591 ⟨731185, 11075573, 6, 694⟩ := by
  refine packed_advance (k := 8192) block675 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block677 : Safe 11091975 ⟨732204, 11091959, 12, 675⟩ := by
  refine packed_advance (k := 8192) block676 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block678 : Safe 11108359 ⟨733216, 11108347, 6, 677⟩ := by
  refine packed_advance (k := 8192) block677 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block679 : Safe 11124743 ⟨734213, 11124731, 4, 725⟩ := by
  refine packed_advance (k := 8192) block678 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block680 : Safe 11141127 ⟨735202, 11141113, 2, 747⟩ := by
  refine packed_advance (k := 8192) block679 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block681 : Safe 11157511 ⟨736234, 11157499, 6, 736⟩ := by
  refine packed_advance (k := 8192) block680 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block682 : Safe 11173895 ⟨737254, 11173873, 14, 726⟩ := by
  refine packed_advance (k := 8192) block681 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block683 : Safe 11190279 ⟨738274, 11190269, 18, 733⟩ := by
  refine packed_advance (k := 8192) block682 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block684 : Safe 11206663 ⟨739283, 11206649, 22, 734⟩ := by
  refine packed_advance (k := 8192) block683 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block685 : Safe 11223047 ⟨740276, 11223031, 24, 746⟩ := by
  refine packed_advance (k := 8192) block684 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block686 : Safe 11239431 ⟨741276, 11239429, 2, 722⟩ := by
  refine packed_advance (k := 8192) block685 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block687 : Safe 11255815 ⟨742309, 11255813, 22, 718⟩ := by
  refine packed_advance (k := 8192) block686 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block688 : Safe 11272199 ⟨743287, 11272193, 12, 748⟩ := by
  refine packed_advance (k := 8192) block687 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block689 : Safe 11288583 ⟨744299, 11288579, 12, 752⟩ := by
  refine packed_advance (k := 8192) block688 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block690 : Safe 11304967 ⟨745299, 11304961, 2, 742⟩ := by
  refine packed_advance (k := 8192) block689 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block691 : Safe 11321351 ⟨746316, 11321347, 18, 756⟩ := by
  refine packed_advance (k := 8192) block690 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block692 : Safe 11337735 ⟨747322, 11337727, 26, 780⟩ := by
  refine packed_advance (k := 8192) block691 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block693 : Safe 11354119 ⟨748328, 11354099, 18, 772⟩ := by
  refine packed_advance (k := 8192) block692 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block694 : Safe 11370503 ⟨749316, 11370497, 48, 792⟩ := by
  refine packed_advance (k := 8192) block693 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block695 : Safe 11386887 ⟨750331, 11386883, 6, 759⟩ := by
  refine packed_advance (k := 8192) block694 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block696 : Safe 11403271 ⟨751332, 11403247, 26, 757⟩ := by
  refine packed_advance (k := 8192) block695 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block697 : Safe 11419655 ⟨752342, 11419651, 18, 766⟩ := by
  refine packed_advance (k := 8192) block696 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block698 : Safe 11436039 ⟨753326, 11436023, 10, 760⟩ := by
  refine packed_advance (k := 8192) block697 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block699 : Safe 11452423 ⟨754334, 11452403, 16, 772⟩ := by
  refine packed_advance (k := 8192) block698 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block700 : Safe 11468807 ⟨755375, 11468801, 4, 769⟩ := by
  refine packed_advance (k := 8192) block699 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block701 : Safe 11485191 ⟨756374, 11485157, 6, 772⟩ := by
  refine packed_advance (k := 8192) block700 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block702 : Safe 11501575 ⟨757391, 11501569, 12, 780⟩ := by
  refine packed_advance (k := 8192) block701 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block703 : Safe 11517959 ⟨758371, 11517953, 4, 785⟩ := by
  refine packed_advance (k := 8192) block702 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block704 : Safe 11534343 ⟨759400, 11534329, 20, 798⟩ := by
  refine packed_advance (k := 8192) block703 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block705 : Safe 11550727 ⟨760434, 11550719, 6, 795⟩ := by
  refine packed_advance (k := 8192) block704 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block706 : Safe 11567111 ⟨761444, 11567099, 22, 797⟩ := by
  refine packed_advance (k := 8192) block705 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block707 : Safe 11583495 ⟨762447, 11583493, 30, 794⟩ := by
  refine packed_advance (k := 8192) block706 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block708 : Safe 11599879 ⟨763448, 11599873, 6, 787⟩ := by
  refine packed_advance (k := 8192) block707 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block709 : Safe 11616263 ⟨764502, 11616251, 4, 797⟩ := by
  refine packed_advance (k := 8192) block708 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block710 : Safe 11632647 ⟨765517, 11632637, 4, 770⟩ := by
  refine packed_advance (k := 8192) block709 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block711 : Safe 11649031 ⟨766490, 11649023, 10, 783⟩ := by
  refine packed_advance (k := 8192) block710 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block712 : Safe 11665415 ⟨767513, 11665403, 12, 765⟩ := by
  refine packed_advance (k := 8192) block711 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block713 : Safe 11681799 ⟨768488, 11681779, 2, 775⟩ := by
  refine packed_advance (k := 8192) block712 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block714 : Safe 11698183 ⟨769516, 11698171, 54, 785⟩ := by
  refine packed_advance (k := 8192) block713 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block715 : Safe 11714567 ⟨770518, 11714539, 8, 788⟩ := by
  refine packed_advance (k := 8192) block714 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block716 : Safe 11730951 ⟨771517, 11730949, 18, 775⟩ := by
  refine packed_advance (k := 8192) block715 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block717 : Safe 11747335 ⟨772529, 11747317, 20, 787⟩ := by
  refine packed_advance (k := 8192) block716 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block718 : Safe 11763719 ⟨773527, 11763707, 16, 791⟩ := by
  refine packed_advance (k := 8192) block717 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block719 : Safe 11780103 ⟨774522, 11780101, 20, 763⟩ := by
  refine packed_advance (k := 8192) block718 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block720 : Safe 11796487 ⟨775548, 11796469, 2, 765⟩ := by
  refine packed_advance (k := 8192) block719 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block721 : Safe 11812871 ⟨776558, 11812849, 30, 776⟩ := by
  refine packed_advance (k := 8192) block720 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block722 : Safe 11829255 ⟨777578, 11829253, 26, 792⟩ := by
  refine packed_advance (k := 8192) block721 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block723 : Safe 11845639 ⟨778538, 11845619, 10, 805⟩ := by
  refine packed_advance (k := 8192) block722 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block724 : Safe 11862023 ⟨779562, 11862013, 6, 808⟩ := by
  refine packed_advance (k := 8192) block723 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block725 : Safe 11878407 ⟨780581, 11878403, 16, 808⟩ := by
  refine packed_advance (k := 8192) block724 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block726 : Safe 11894791 ⟨781574, 11894767, 8, 803⟩ := by
  refine packed_advance (k := 8192) block725 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block727 : Safe 11911175 ⟨782591, 11911127, 6, 828⟩ := by
  refine packed_advance (k := 8192) block726 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block728 : Safe 11927559 ⟨783617, 11927551, 18, 812⟩ := by
  refine packed_advance (k := 8192) block727 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block729 : Safe 11943943 ⟨784612, 11943941, 12, 818⟩ := by
  refine packed_advance (k := 8192) block728 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block730 : Safe 11960327 ⟨785646, 11960309, 12, 802⟩ := by
  refine packed_advance (k := 8192) block729 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block731 : Safe 11976711 ⟨786639, 11976703, 6, 796⟩ := by
  refine packed_advance (k := 8192) block730 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block732 : Safe 11993095 ⟨787642, 11993083, 6, 822⟩ := by
  refine packed_advance (k := 8192) block731 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block733 : Safe 12009479 ⟨788621, 12009469, 26, 764⟩ := by
  refine packed_advance (k := 8192) block732 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block734 : Safe 12025863 ⟨789634, 12025823, 10, 760⟩ := by
  refine packed_advance (k := 8192) block733 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block735 : Safe 12042247 ⟨790634, 12042241, 44, 723⟩ := by
  refine packed_advance (k := 8192) block734 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block736 : Safe 12058631 ⟨791651, 12058621, 12, 713⟩ := by
  refine packed_advance (k := 8192) block735 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block737 : Safe 12075015 ⟨792660, 12075001, 12, 691⟩ := by
  refine packed_advance (k := 8192) block736 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block738 : Safe 12091399 ⟨793649, 12091381, 2, 713⟩ := by
  refine packed_advance (k := 8192) block737 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block739 : Safe 12107783 ⟨794639, 12107759, 10, 741⟩ := by
  refine packed_advance (k := 8192) block738 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block740 : Safe 12124167 ⟨795652, 12124163, 6, 761⟩ := by
  refine packed_advance (k := 8192) block739 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block741 : Safe 12140551 ⟨796654, 12140549, 6, 733⟩ := by
  refine packed_advance (k := 8192) block740 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block742 : Safe 12156935 ⟨797671, 12156899, 52, 726⟩ := by
  refine packed_advance (k := 8192) block741 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block743 : Safe 12173319 ⟨798663, 12173303, 4, 721⟩ := by
  refine packed_advance (k := 8192) block742 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block744 : Safe 12189703 ⟨799657, 12189677, 30, 744⟩ := by
  refine packed_advance (k := 8192) block743 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block745 : Safe 12206087 ⟨800645, 12206081, 24, 747⟩ := by
  refine packed_advance (k := 8192) block744 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block746 : Safe 12222471 ⟨801663, 12222461, 28, 726⟩ := by
  refine packed_advance (k := 8192) block745 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block747 : Safe 12238855 ⟨802684, 12238843, 44, 720⟩ := by
  refine packed_advance (k := 8192) block746 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block748 : Safe 12255239 ⟨803670, 12255227, 48, 711⟩ := by
  refine packed_advance (k := 8192) block747 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block749 : Safe 12271623 ⟨804683, 12271621, 8, 721⟩ := by
  refine packed_advance (k := 8192) block748 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block750 : Safe 12288007 ⟨805679, 12287999, 6, 726⟩ := by
  refine packed_advance (k := 8192) block749 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block751 : Safe 12304391 ⟨806701, 12304373, 10, 735⟩ := by
  refine packed_advance (k := 8192) block750 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block752 : Safe 12320775 ⟨807738, 12320773, 20, 706⟩ := by
  refine packed_advance (k := 8192) block751 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block753 : Safe 12337159 ⟨808715, 12337133, 24, 723⟩ := by
  refine packed_advance (k := 8192) block752 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block754 : Safe 12353543 ⟨809704, 12353533, 12, 707⟩ := by
  refine packed_advance (k := 8192) block753 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block755 : Safe 12369927 ⟨810772, 12369919, 32, 686⟩ := by
  refine packed_advance (k := 8192) block754 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block756 : Safe 12386311 ⟨811761, 12386299, 6, 666⟩ := by
  refine packed_advance (k := 8192) block755 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block757 : Safe 12402695 ⟨812762, 12402679, 12, 674⟩ := by
  refine packed_advance (k := 8192) block756 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block758 : Safe 12419079 ⟨813782, 12419063, 42, 711⟩ := by
  refine packed_advance (k := 8192) block757 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block759 : Safe 12435463 ⟨814785, 12435431, 10, 679⟩ := by
  refine packed_advance (k := 8192) block758 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block760 : Safe 12451847 ⟨815781, 12451843, 2, 680⟩ := by
  refine packed_advance (k := 8192) block759 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block761 : Safe 12468231 ⟨816778, 12468229, 2, 643⟩ := by
  refine packed_advance (k := 8192) block760 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block762 : Safe 12484615 ⟨817804, 12484609, 6, 636⟩ := by
  refine packed_advance (k := 8192) block761 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block763 : Safe 12500999 ⟨818755, 12500989, 12, 631⟩ := by
  refine packed_advance (k := 8192) block762 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block764 : Safe 12517383 ⟨819767, 12517339, 20, 661⟩ := by
  refine packed_advance (k := 8192) block763 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block765 : Safe 12533767 ⟨820782, 12533753, 16, 689⟩ := by
  refine packed_advance (k := 8192) block764 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block766 : Safe 12550151 ⟨821758, 12550147, 24, 703⟩ := by
  refine packed_advance (k := 8192) block765 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block767 : Safe 12566535 ⟨822737, 12566509, 36, 685⟩ := by
  refine packed_advance (k := 8192) block766 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block768 : Safe 12582919 ⟨823749, 12582917, 24, 685⟩ := by
  refine packed_advance (k := 8192) block767 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block769 : Safe 12599303 ⟨824752, 12599297, 66, 677⟩ := by
  refine packed_advance (k := 8192) block768 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block770 : Safe 12615687 ⟨825768, 12615653, 30, 689⟩ := by
  refine packed_advance (k := 8192) block769 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block771 : Safe 12632071 ⟨826787, 12632057, 6, 689⟩ := by
  refine packed_advance (k := 8192) block770 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block772 : Safe 12648455 ⟨827785, 12648451, 12, 682⟩ := by
  refine packed_advance (k := 8192) block771 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block773 : Safe 12664839 ⟨828769, 12664829, 22, 695⟩ := by
  refine packed_advance (k := 8192) block772 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block774 : Safe 12681223 ⟨829785, 12681217, 8, 693⟩ := by
  refine packed_advance (k := 8192) block773 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block775 : Safe 12697607 ⟨830773, 12697579, 36, 699⟩ := by
  refine packed_advance (k := 8192) block774 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block776 : Safe 12713991 ⟨831786, 12713989, 30, 686⟩ := by
  refine packed_advance (k := 8192) block775 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block777 : Safe 12730375 ⟨832798, 12730363, 14, 697⟩ := by
  refine packed_advance (k := 8192) block776 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block778 : Safe 12746759 ⟨833831, 12746737, 26, 646⟩ := by
  refine packed_advance (k := 8192) block777 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block779 : Safe 12763143 ⟨834839, 12763133, 10, 636⟩ := by
  refine packed_advance (k := 8192) block778 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block780 : Safe 12779527 ⟨835854, 12779483, 34, 616⟩ := by
  refine packed_advance (k := 8192) block779 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block781 : Safe 12795911 ⟨836832, 12795907, 30, 597⟩ := by
  refine packed_advance (k := 8192) block780 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block782 : Safe 12812295 ⟨837842, 12812291, 48, 575⟩ := by
  refine packed_advance (k := 8192) block781 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block783 : Safe 12828679 ⟨838844, 12828661, 12, 581⟩ := by
  refine packed_advance (k := 8192) block782 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block784 : Safe 12845063 ⟨839844, 12845033, 46, 592⟩ := by
  refine packed_advance (k := 8192) block783 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block785 : Safe 12861447 ⟨840866, 12861427, 6, 614⟩ := by
  refine packed_advance (k := 8192) block784 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block786 : Safe 12877831 ⟨841863, 12877807, 50, 624⟩ := by
  refine packed_advance (k := 8192) block785 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block787 : Safe 12894215 ⟨842860, 12894197, 10, 628⟩ := by
  refine packed_advance (k := 8192) block786 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block788 : Safe 12910599 ⟨843827, 12910591, 14, 634⟩ := by
  refine packed_advance (k := 8192) block787 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block789 : Safe 12926983 ⟨844809, 12926981, 24, 646⟩ := by
  refine packed_advance (k := 8192) block788 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block790 : Safe 12943367 ⟨845799, 12943327, 30, 671⟩ := by
  refine packed_advance (k := 8192) block789 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block791 : Safe 12959751 ⟨846797, 12959677, 8, 672⟩ := by
  refine packed_advance (k := 8192) block790 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block792 : Safe 12976135 ⟨847798, 12976121, 12, 686⟩ := by
  refine packed_advance (k := 8192) block791 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block793 : Safe 12992519 ⟨848776, 12992501, 12, 670⟩ := by
  refine packed_advance (k := 8192) block792 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block794 : Safe 13008903 ⟨849801, 13008883, 2, 667⟩ := by
  refine packed_advance (k := 8192) block793 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block795 : Safe 13025287 ⟨850803, 13025267, 36, 700⟩ := by
  refine packed_advance (k := 8192) block794 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block796 : Safe 13041671 ⟨851787, 13041661, 14, 684⟩ := by
  refine packed_advance (k := 8192) block795 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block797 : Safe 13058055 ⟨852776, 13058029, 18, 688⟩ := by
  refine packed_advance (k := 8192) block796 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block798 : Safe 13074439 ⟨853752, 13074433, 6, 671⟩ := by
  refine packed_advance (k := 8192) block797 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block799 : Safe 13090823 ⟨854734, 13090793, 22, 676⟩ := by
  refine packed_advance (k := 8192) block798 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block800 : Safe 13107207 ⟨855731, 13107197, 6, 648⟩ := by
  refine packed_advance (k := 8192) block799 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block801 : Safe 13123591 ⟨856716, 13123589, 12, 630⟩ := by
  refine packed_advance (k := 8192) block800 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block802 : Safe 13139975 ⟨857729, 13139947, 6, 621⟩ := by
  refine packed_advance (k := 8192) block801 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block803 : Safe 13156359 ⟨858720, 13156357, 20, 607⟩ := by
  refine packed_advance (k := 8192) block802 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block804 : Safe 13172743 ⟨859708, 13172729, 12, 628⟩ := by
  refine packed_advance (k := 8192) block803 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block805 : Safe 13189127 ⟨860729, 13189091, 4, 627⟩ := by
  refine packed_advance (k := 8192) block804 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block806 : Safe 13205511 ⟨861740, 13205509, 32, 648⟩ := by
  refine packed_advance (k := 8192) block805 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block807 : Safe 13221895 ⟨862737, 13221881, 4, 653⟩ := by
  refine packed_advance (k := 8192) block806 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block808 : Safe 13238279 ⟨863735, 13238273, 10, 600⟩ := by
  refine packed_advance (k := 8192) block807 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block809 : Safe 13254663 ⟨864738, 13254649, 8, 610⟩ := by
  refine packed_advance (k := 8192) block808 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block810 : Safe 13271047 ⟨865711, 13271039, 10, 631⟩ := by
  refine packed_advance (k := 8192) block809 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block811 : Safe 13287431 ⟨866727, 13287397, 8, 632⟩ := by
  refine packed_advance (k := 8192) block810 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block812 : Safe 13303815 ⟨867718, 13303811, 12, 636⟩ := by
  refine packed_advance (k := 8192) block811 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block813 : Safe 13320199 ⟨868735, 13320191, 22, 599⟩ := by
  refine packed_advance (k := 8192) block812 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block814 : Safe 13336583 ⟨869725, 13336577, 6, 610⟩ := by
  refine packed_advance (k := 8192) block813 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block815 : Safe 13352967 ⟨870711, 13352959, 30, 610⟩ := by
  refine packed_advance (k := 8192) block814 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block816 : Safe 13369351 ⟨871734, 13369333, 44, 602⟩ := by
  refine packed_advance (k := 8192) block815 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block817 : Safe 13385735 ⟨872717, 13385731, 32, 599⟩ := by
  refine packed_advance (k := 8192) block816 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block818 : Safe 13402119 ⟨873727, 13402099, 36, 592⟩ := by
  refine packed_advance (k := 8192) block817 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block819 : Safe 13418503 ⟨874707, 13418501, 22, 602⟩ := by
  refine packed_advance (k := 8192) block818 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block820 : Safe 13434887 ⟨875702, 13434853, 2, 618⟩ := by
  refine packed_advance (k := 8192) block819 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block821 : Safe 13451271 ⟨876691, 13451257, 20, 624⟩ := by
  refine packed_advance (k := 8192) block820 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block822 : Safe 13467655 ⟨877667, 13467653, 6, 625⟩ := by
  refine packed_advance (k := 8192) block821 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block823 : Safe 13484039 ⟨878664, 13484017, 6, 617⟩ := by
  refine packed_advance (k := 8192) block822 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block824 : Safe 13500423 ⟨879662, 13500419, 46, 652⟩ := by
  refine packed_advance (k := 8192) block823 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block825 : Safe 13516807 ⟨880641, 13516787, 28, 662⟩ := by
  refine packed_advance (k := 8192) block824 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block826 : Safe 13533191 ⟨881638, 13533161, 10, 667⟩ := by
  refine packed_advance (k := 8192) block825 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block827 : Safe 13549575 ⟨882624, 13549559, 18, 641⟩ := by
  refine packed_advance (k := 8192) block826 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block828 : Safe 13565959 ⟨883619, 13565953, 56, 611⟩ := by
  refine packed_advance (k := 8192) block827 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block829 : Safe 13582343 ⟨884621, 13582297, 6, 617⟩ := by
  refine packed_advance (k := 8192) block828 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block830 : Safe 13598727 ⟨885625, 13598719, 26, 574⟩ := by
  refine packed_advance (k := 8192) block829 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block831 : Safe 13615111 ⟨886658, 13615109, 10, 582⟩ := by
  refine packed_advance (k := 8192) block830 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block832 : Safe 13631495 ⟨887643, 13631491, 2, 583⟩ := by
  refine packed_advance (k := 8192) block831 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block833 : Safe 13647879 ⟨888639, 13647869, 6, 581⟩ := by
  refine packed_advance (k := 8192) block832 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block834 : Safe 13664263 ⟨889642, 13664257, 6, 587⟩ := by
  refine packed_advance (k := 8192) block833 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block835 : Safe 13680647 ⟨890670, 13680643, 6, 592⟩ := by
  refine packed_advance (k := 8192) block834 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block836 : Safe 13697031 ⟨891662, 13697023, 20, 591⟩ := by
  refine packed_advance (k := 8192) block835 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block837 : Safe 13713415 ⟨892650, 13713397, 6, 596⟩ := by
  refine packed_advance (k := 8192) block836 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block838 : Safe 13729799 ⟨893651, 13729783, 24, 608⟩ := by
  refine packed_advance (k := 8192) block837 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block839 : Safe 13746183 ⟨894633, 13746181, 2, 632⟩ := by
  refine packed_advance (k := 8192) block838 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block840 : Safe 13762567 ⟨895637, 13762549, 2, 633⟩ := by
  refine packed_advance (k := 8192) block839 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block841 : Safe 13778951 ⟨896614, 13778929, 2, 601⟩ := by
  refine packed_advance (k := 8192) block840 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block842 : Safe 13795335 ⟨897664, 13795307, 16, 629⟩ := by
  refine packed_advance (k := 8192) block841 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block843 : Safe 13811719 ⟨898651, 13811713, 26, 641⟩ := by
  refine packed_advance (k := 8192) block842 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block844 : Safe 13828103 ⟨899637, 13828093, 2, 640⟩ := by
  refine packed_advance (k := 8192) block843 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block845 : Safe 13844487 ⟨900645, 13844471, 22, 651⟩ := by
  refine packed_advance (k := 8192) block844 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block846 : Safe 13860871 ⟨901651, 13860859, 2, 645⟩ := by
  refine packed_advance (k := 8192) block845 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block847 : Safe 13877255 ⟨902655, 13877251, 2, 639⟩ := by
  refine packed_advance (k := 8192) block846 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block848 : Safe 13893639 ⟨903648, 13893637, 24, 649⟩ := by
  refine packed_advance (k := 8192) block847 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block849 : Safe 13910023 ⟨904678, 13910003, 4, 646⟩ := by
  refine packed_advance (k := 8192) block848 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block850 : Safe 13926407 ⟨905678, 13926403, 12, 646⟩ := by
  refine packed_advance (k := 8192) block849 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block851 : Safe 13942791 ⟨906668, 13942783, 14, 666⟩ := by
  refine packed_advance (k := 8192) block850 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block852 : Safe 13959175 ⟨907633, 13959163, 12, 645⟩ := by
  refine packed_advance (k := 8192) block851 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block853 : Safe 13975559 ⟨908608, 13975541, 4, 636⟩ := by
  refine packed_advance (k := 8192) block852 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block854 : Safe 13991943 ⟨909581, 13991933, 22, 650⟩ := by
  refine packed_advance (k := 8192) block853 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block855 : Safe 14008327 ⟨910567, 14008307, 34, 658⟩ := by
  refine packed_advance (k := 8192) block854 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block856 : Safe 14024711 ⟨911572, 14024707, 36, 635⟩ := by
  refine packed_advance (k := 8192) block855 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block857 : Safe 14041095 ⟨912578, 14041087, 6, 610⟩ := by
  refine packed_advance (k := 8192) block856 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block858 : Safe 14057479 ⟨913537, 14057467, 26, 571⟩ := by
  refine packed_advance (k := 8192) block857 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block859 : Safe 14073863 ⟨914550, 14073853, 6, 576⟩ := by
  refine packed_advance (k := 8192) block858 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block860 : Safe 14090247 ⟨915555, 14090239, 6, 589⟩ := by
  refine packed_advance (k := 8192) block859 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block861 : Safe 14106631 ⟨916543, 14106619, 8, 554⟩ := by
  refine packed_advance (k := 8192) block860 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block862 : Safe 14123015 ⟨917563, 14123009, 6, 554⟩ := by
  refine packed_advance (k := 8192) block861 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block863 : Safe 14139399 ⟨918562, 14139397, 36, 536⟩ := by
  refine packed_advance (k := 8192) block862 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block864 : Safe 14155783 ⟨919552, 14155777, 14, 533⟩ := by
  refine packed_advance (k := 8192) block863 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block865 : Safe 14172167 ⟨920541, 14172161, 30, 534⟩ := by
  refine packed_advance (k := 8192) block864 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block866 : Safe 14188551 ⟨921520, 14188549, 20, 524⟩ := by
  refine packed_advance (k := 8192) block865 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block867 : Safe 14204935 ⟨922480, 14204923, 6, 514⟩ := by
  refine packed_advance (k := 8192) block866 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block868 : Safe 14221319 ⟨923485, 14221309, 12, 535⟩ := by
  refine packed_advance (k := 8192) block867 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block869 : Safe 14237703 ⟨924489, 14237681, 4, 533⟩ := by
  refine packed_advance (k := 8192) block868 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block870 : Safe 14254087 ⟨925476, 14254073, 114, 529⟩ := by
  refine packed_advance (k := 8192) block869 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block871 : Safe 14270471 ⟨926478, 14270467, 6, 541⟩ := by
  refine packed_advance (k := 8192) block870 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block872 : Safe 14286855 ⟨927495, 14286809, 10, 529⟩ := by
  refine packed_advance (k := 8192) block871 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block873 : Safe 14303239 ⟨928481, 14303221, 8, 553⟩ := by
  refine packed_advance (k := 8192) block872 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block874 : Safe 14319623 ⟨929499, 14319601, 18, 532⟩ := by
  refine packed_advance (k := 8192) block873 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block875 : Safe 14336007 ⟨930476, 14335963, 2, 533⟩ := by
  refine packed_advance (k := 8192) block874 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block876 : Safe 14352391 ⟨931494, 14352389, 22, 538⟩ := by
  refine packed_advance (k := 8192) block875 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block877 : Safe 14368775 ⟨932504, 14368763, 16, 555⟩ := by
  refine packed_advance (k := 8192) block876 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block878 : Safe 14385159 ⟨933519, 14385139, 18, 569⟩ := by
  refine packed_advance (k := 8192) block877 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block879 : Safe 14401543 ⟨934528, 14401529, 6, 568⟩ := by
  refine packed_advance (k := 8192) block878 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block880 : Safe 14417927 ⟨935511, 14417881, 12, 568⟩ := by
  refine packed_advance (k := 8192) block879 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block881 : Safe 14434311 ⟨936493, 14434307, 10, 554⟩ := by
  refine packed_advance (k := 8192) block880 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block882 : Safe 14450695 ⟨937485, 14450669, 28, 515⟩ := by
  refine packed_advance (k := 8192) block881 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block883 : Safe 14467079 ⟨938464, 14467021, 12, 503⟩ := by
  refine packed_advance (k := 8192) block882 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block884 : Safe 14483463 ⟨939485, 14483437, 6, 493⟩ := by
  refine packed_advance (k := 8192) block883 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block885 : Safe 14499847 ⟨940447, 14499841, 2, 494⟩ := by
  refine packed_advance (k := 8192) block884 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block886 : Safe 14516231 ⟨941433, 14516219, 6, 489⟩ := by
  refine packed_advance (k := 8192) block885 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block887 : Safe 14532615 ⟨942432, 14532613, 2, 484⟩ := by
  refine packed_advance (k := 8192) block886 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block888 : Safe 14548999 ⟨943417, 14548997, 18, 499⟩ := by
  refine packed_advance (k := 8192) block887 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block889 : Safe 14565383 ⟨944424, 14565367, 8, 495⟩ := by
  refine packed_advance (k := 8192) block888 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block890 : Safe 14581767 ⟨945437, 14581757, 18, 503⟩ := by
  refine packed_advance (k := 8192) block889 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block891 : Safe 14598151 ⟨946444, 14598127, 18, 514⟩ := by
  refine packed_advance (k := 8192) block890 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block892 : Safe 14614535 ⟨947404, 14614507, 18, 515⟩ := by
  refine packed_advance (k := 8192) block891 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block893 : Safe 14630919 ⟨948378, 14630909, 22, 546⟩ := by
  refine packed_advance (k := 8192) block892 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block894 : Safe 14647303 ⟨949354, 14647273, 6, 543⟩ := by
  refine packed_advance (k := 8192) block893 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block895 : Safe 14663687 ⟨950348, 14663681, 22, 529⟩ := by
  refine packed_advance (k := 8192) block894 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block896 : Safe 14680071 ⟨951351, 14680067, 4, 516⟩ := by
  refine packed_advance (k := 8192) block895 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block897 : Safe 14696455 ⟨952364, 14696447, 16, 511⟩ := by
  refine packed_advance (k := 8192) block896 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block898 : Safe 14712839 ⟨953341, 14712811, 12, 483⟩ := by
  refine packed_advance (k := 8192) block897 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block899 : Safe 14729223 ⟨954338, 14729207, 4, 490⟩ := by
  refine packed_advance (k := 8192) block898 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block900 : Safe 14745607 ⟨955331, 14745559, 12, 486⟩ := by
  refine packed_advance (k := 8192) block899 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block901 : Safe 14761991 ⟨956332, 14761961, 24, 483⟩ := by
  refine packed_advance (k := 8192) block900 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block902 : Safe 14778375 ⟨957356, 14778373, 6, 476⟩ := by
  refine packed_advance (k := 8192) block901 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block903 : Safe 14794759 ⟨958331, 14794729, 8, 458⟩ := by
  refine packed_advance (k := 8192) block902 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block904 : Safe 14811143 ⟨959332, 14811133, 26, 471⟩ := by
  refine packed_advance (k := 8192) block903 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block905 : Safe 14827527 ⟨960315, 14827523, 12, 476⟩ := by
  refine packed_advance (k := 8192) block904 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block906 : Safe 14843911 ⟨961332, 14843903, 6, 494⟩ := by
  refine packed_advance (k := 8192) block905 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block907 : Safe 14860295 ⟨962306, 14860283, 34, 470⟩ := by
  refine packed_advance (k := 8192) block906 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block908 : Safe 14876679 ⟨963300, 14876657, 6, 425⟩ := by
  refine packed_advance (k := 8192) block907 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block909 : Safe 14893063 ⟨964274, 14893057, 8, 411⟩ := by
  refine packed_advance (k := 8192) block908 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block910 : Safe 14909447 ⟨965250, 14909441, 12, 361⟩ := by
  refine packed_advance (k := 8192) block909 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block911 : Safe 14925831 ⟨966233, 14925829, 8, 347⟩ := by
  refine packed_advance (k := 8192) block910 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block912 : Safe 14942215 ⟨967230, 14942209, 12, 349⟩ := by
  refine packed_advance (k := 8192) block911 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block913 : Safe 14958599 ⟨968237, 14958569, 42, 369⟩ := by
  refine packed_advance (k := 8192) block912 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block914 : Safe 14974983 ⟨969196, 14974979, 48, 382⟩ := by
  refine packed_advance (k := 8192) block913 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block915 : Safe 14991367 ⟨970174, 14991349, 36, 371⟩ := by
  refine packed_advance (k := 8192) block914 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block916 : Safe 15007751 ⟨971172, 15007723, 2, 366⟩ := by
  refine packed_advance (k := 8192) block915 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block917 : Safe 15024135 ⟨972165, 15024133, 2, 345⟩ := by
  refine packed_advance (k := 8192) block916 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block918 : Safe 15040519 ⟨973167, 15040489, 20, 352⟩ := by
  refine packed_advance (k := 8192) block917 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block919 : Safe 15056903 ⟨974158, 15056869, 8, 317⟩ := by
  refine packed_advance (k := 8192) block918 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block920 : Safe 15073287 ⟨975128, 15073277, 60, 320⟩ := by
  refine packed_advance (k := 8192) block919 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block921 : Safe 15089671 ⟨976130, 15089651, 12, 308⟩ := by
  refine packed_advance (k := 8192) block920 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block922 : Safe 15106055 ⟨977117, 15106051, 8, 313⟩ := by
  refine packed_advance (k := 8192) block921 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block923 : Safe 15122439 ⟨978098, 15122413, 6, 301⟩ := by
  refine packed_advance (k := 8192) block922 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block924 : Safe 15138823 ⟨979097, 15138821, 28, 291⟩ := by
  refine packed_advance (k := 8192) block923 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block925 : Safe 15155207 ⟨980073, 15155167, 36, 269⟩ := by
  refine packed_advance (k := 8192) block924 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block926 : Safe 15171591 ⟨981099, 15171539, 16, 230⟩ := by
  refine packed_advance (k := 8192) block925 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block927 : Safe 15187975 ⟨982055, 15187943, 10, 224⟩ := by
  refine packed_advance (k := 8192) block926 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block928 : Safe 15204359 ⟨983028, 15204349, 12, 229⟩ := by
  refine packed_advance (k := 8192) block927 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block929 : Safe 15220743 ⟨984024, 15220741, 2, 262⟩ := by
  refine packed_advance (k := 8192) block928 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block930 : Safe 15237127 ⟨985021, 15237113, 54, 271⟩ := by
  refine packed_advance (k := 8192) block929 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block931 : Safe 15253511 ⟨986023, 15253501, 2, 263⟩ := by
  refine packed_advance (k := 8192) block930 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block932 : Safe 15269895 ⟨987025, 15269869, 18, 236⟩ := by
  refine packed_advance (k := 8192) block931 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block933 : Safe 15286279 ⟨988020, 15286267, 6, 252⟩ := by
  refine packed_advance (k := 8192) block932 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block934 : Safe 15302663 ⟨989014, 15302647, 6, 288⟩ := by
  refine packed_advance (k := 8192) block933 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block935 : Safe 15319047 ⟨990007, 15319043, 6, 319⟩ := by
  refine packed_advance (k := 8192) block934 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block936 : Safe 15335431 ⟨990983, 15335407, 14, 315⟩ := by
  refine packed_advance (k := 8192) block935 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block937 : Safe 15351815 ⟨991987, 15351797, 4, 303⟩ := by
  refine packed_advance (k := 8192) block936 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block938 : Safe 15368199 ⟨992984, 15368189, 28, 313⟩ := by
  refine packed_advance (k := 8192) block937 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block939 : Safe 15384583 ⟨993929, 15384581, 10, 326⟩ := by
  refine packed_advance (k := 8192) block938 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block940 : Safe 15400967 ⟨994888, 15400951, 2, 349⟩ := by
  refine packed_advance (k := 8192) block939 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block941 : Safe 15417351 ⟨995872, 15417343, 24, 369⟩ := by
  refine packed_advance (k := 8192) block940 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block942 : Safe 15433735 ⟨996861, 15433727, 54, 394⟩ := by
  refine packed_advance (k := 8192) block941 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block943 : Safe 15450119 ⟨997826, 15450107, 6, 380⟩ := by
  refine packed_advance (k := 8192) block942 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block944 : Safe 15466503 ⟨998841, 15466501, 2, 351⟩ := by
  refine packed_advance (k := 8192) block943 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block945 : Safe 15482887 ⟨999821, 15482861, 10, 338⟩ := by
  refine packed_advance (k := 8192) block944 ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem block946 : Safe 15485869 ⟨1000000, 15485867, 4, 343⟩ := by
  refine packed_advance (k := 1491) block945 ?_ ?_ ?_ ?_ <;> decide +kernel

end
end
end OMA.PrimeGapUpper
theorem OMA.solution : OMA.R_OeisA92243_conjecture3_R1.H1 := by
  exact OMA.PrimeGapUpper.block946.2
