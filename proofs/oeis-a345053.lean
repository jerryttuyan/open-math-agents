import OMAStatements.S_oeis_a345053

namespace OMA.S_oeis_a345053

private theorem split_prime_power {p j m : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hm : p ^ j ∣ m * (m + 1)) : p ^ j ∣ m ∨ p ^ j ∣ m + 1 := by
  have hd : p ∣ m * (m + 1) :=
    dvd_trans (by simpa using Nat.pow_dvd_pow p hj) hm
  rcases hp.dvd_mul.mp hd with h | h
  · left
    have hc : p.Coprime (m + 1) := hp.coprime_iff_not_dvd.mpr fun h' =>
      hp.not_dvd_one (by simpa using Nat.dvd_sub h' h)
    exact (hc.pow_left j).dvd_of_dvd_mul_right hm
  · right
    have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun h' =>
      hp.not_dvd_one (by simpa using Nat.dvd_sub h h')
    exact (hc.pow_left j).dvd_of_dvd_mul_right (by simpa [mul_comm] using hm)

private theorem a_certificate {n p j m : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hm : 0 < m) (hd : n ∣ m * (m + 1) / 2)
    (hpdiv : p ^ j ∣ 2 * n) (he : m + 1 = p ^ j) : a n = m := by
  have hmem : m ∈ {k : ℕ | 0 < k ∧ n ∣ k * (k + 1) / 2} := ⟨hm, hd⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  have hleast := Nat.sInf_mem ⟨m, hmem⟩
  change 0 < a n ∧ n ∣ a n * (a n + 1) / 2 at hleast
  obtain ⟨ha, hn⟩ := hleast
  have hprod : p ^ j ∣ a n * (a n + 1) :=
    (Nat.dvd_div_iff_mul_dvd (Nat.two_dvd_mul_add_one _)).mp hn |> dvd_trans hpdiv
  rcases split_prime_power hp hj hprod with h | h
  · have := Nat.le_of_dvd ha h
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega

private def grid (i j : ℕ) : Finset ℕ :=
  ((Finset.range (i + 1)) ×ˢ (Finset.range (j + 1))).image
    fun uv => 2 ^ uv.1 * 257 ^ uv.2

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem proper_grid (i j : ℕ) :
    (2 ^ i * 257 ^ j : ℕ).properDivisors = (grid i j).erase (2 ^ i * 257 ^ j) := by
  ext d
  rw [Nat.mem_properDivisors, Finset.mem_erase]
  have hd : d ∈ grid i j ↔ d ∣ 2 ^ i * 257 ^ j := by
    simp only [grid, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
    · intro h
      obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp h
      obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
      obtain ⟨v, hv, rfl⟩ := (Nat.dvd_prime_pow prime257).mp hy
      exact ⟨u, v, ⟨by omega, by omega⟩, rfl⟩
  rw [hd]
  constructor
  · omega
  · rintro ⟨hne, hdvd⟩
    have hle := Nat.le_of_dvd (by positivity : 0 < 2 ^ i * 257 ^ j) hdvd
    exact ⟨hdvd, lt_of_le_of_ne hle hne⟩

private theorem b_recurrence {n : ℕ} (hn : 1 < n) :
    b n = -∑ d ∈ n.properDivisors, b d * (a (n / d) : ℤ) := by
  rw [b.eq_1, dif_neg (not_le_of_gt hn)]
  rw [Finset.sum_attach n.properDivisors (fun d => b d * (a (n / d) : ℤ))]




set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_2 : a 2 = 3 := by
  apply a_certificate (p := 2) (j := 2) Nat.prime_two <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_4 : a 4 = 7 := by
  apply a_certificate (p := 2) (j := 3) Nat.prime_two <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_8 : a 8 = 15 := by
  apply a_certificate (p := 2) (j := 4) Nat.prime_two <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_16 : a 16 = 31 := by
  apply a_certificate (p := 2) (j := 5) Nat.prime_two <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_32 : a 32 = 63 := by
  apply a_certificate (p := 2) (j := 6) Nat.prime_two <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_64 : a 64 = 127 := by
  apply a_certificate (p := 2) (j := 7) Nat.prime_two <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_257 : a 257 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_514 : a 514 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_1028 : a 1028 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_2056 : a 2056 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_4112 : a 4112 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_8224 : a 8224 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_16448 : a 16448 = 256 := by
  apply a_certificate (p := 257) (j := 1) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_66049 : a 66049 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_132098 : a 132098 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_264196 : a 264196 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_528392 : a 528392 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_1056784 : a 1056784 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_2113568 : a 2113568 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_4227136 : a 4227136 = 66048 := by
  apply a_certificate (p := 257) (j := 2) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_16974593 : a 16974593 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_33949186 : a 33949186 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_67898372 : a 67898372 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_135796744 : a 135796744 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_271593488 : a 271593488 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_543186976 : a 543186976 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a_1086373952 : a 1086373952 = 16974592 := by
  apply a_certificate (p := 257) (j := 3) prime257 <;> norm_num
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_1 : b 1 = 1 := by rw [b.eq_1]; decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_2 : b 2 = -3 := by
  have hd : (2 : ℕ).properDivisors = {1} := by
    change (2 ^ 1 * 257 ^ 0 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_4 : b 4 = 2 := by
  have hd : (4 : ℕ).properDivisors = {1, 2} := by
    change (2 ^ 2 * 257 ^ 0 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_8 : b 8 = 0 := by
  have hd : (8 : ℕ).properDivisors = {1, 2, 4} := by
    change (2 ^ 3 * 257 ^ 0 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_16 : b 16 = 0 := by
  have hd : (16 : ℕ).properDivisors = {1, 2, 4, 8} := by
    change (2 ^ 4 * 257 ^ 0 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_32 : b 32 = 0 := by
  have hd : (32 : ℕ).properDivisors = {1, 2, 4, 8, 16} := by
    change (2 ^ 5 * 257 ^ 0 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_64 : b 64 = 0 := by
  have hd : (64 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32} := by
    change (2 ^ 6 * 257 ^ 0 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, a_64, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_257 : b 257 = -256 := by
  have hd : (257 : ℕ).properDivisors = {1} := by
    change (2 ^ 0 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, a_257]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_514 : b 514 = 1280 := by
  have hd : (514 : ℕ).properDivisors = {1, 2, 257} := by
    change (2 ^ 1 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_257, a_514, a_257, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_1028 : b 1028 = -2048 := by
  have hd : (1028 : ℕ).properDivisors = {1, 2, 4, 257, 514} := by
    change (2 ^ 2 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_257, b_514, a_1028, a_514, a_257, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_2056 : b 2056 = 1024 := by
  have hd : (2056 : ℕ).properDivisors = {1, 2, 4, 8, 257, 514, 1028} := by
    change (2 ^ 3 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_257, b_514, b_1028, a_2056, a_1028, a_514, a_257, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_4112 : b 4112 = 0 := by
  have hd : (4112 : ℕ).properDivisors = {1, 2, 4, 8, 16, 257, 514, 1028, 2056} := by
    change (2 ^ 4 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_257, b_514, b_1028, b_2056, a_4112, a_2056, a_1028, a_514, a_257, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_8224 : b 8224 = 0 := by
  have hd : (8224 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32, 257, 514, 1028, 2056, 4112} := by
    change (2 ^ 5 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, b_257, b_514, b_1028, b_2056, b_4112, a_8224, a_4112, a_2056, a_1028, a_514, a_257, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_16448 : b 16448 = 0 := by
  have hd : (16448 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32, 64, 257, 514, 1028, 2056, 4112, 8224} := by
    change (2 ^ 6 * 257 ^ 1 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, b_64, b_257, b_514, b_1028, b_2056, b_4112, b_8224, a_16448, a_8224, a_4112, a_2056, a_1028, a_514, a_257, a_64, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_66049 : b 66049 = -512 := by
  have hd : (66049 : ℕ).properDivisors = {1, 257} := by
    change (2 ^ 0 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_257, a_66049, a_257]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_132098 : b 132098 = -128512 := by
  have hd : (132098 : ℕ).properDivisors = {1, 2, 257, 514, 66049} := by
    change (2 ^ 1 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_257, b_514, b_66049, a_132098, a_66049, a_514, a_257, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_264196 : b 264196 = 651264 := by
  have hd : (264196 : ℕ).properDivisors = {1, 2, 4, 257, 514, 1028, 66049, 132098} := by
    change (2 ^ 2 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_257, b_514, b_1028, b_66049, b_132098, a_264196, a_132098, a_66049, a_1028, a_514, a_257, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_528392 : b 528392 = -1046528 := by
  have hd : (528392 : ℕ).properDivisors = {1, 2, 4, 8, 257, 514, 1028, 2056, 66049, 132098, 264196} := by
    change (2 ^ 3 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_257, b_514, b_1028, b_2056, b_66049, b_132098, b_264196, a_528392, a_264196, a_132098, a_66049, a_2056, a_1028, a_514, a_257, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_1056784 : b 1056784 = 524288 := by
  have hd : (1056784 : ℕ).properDivisors = {1, 2, 4, 8, 16, 257, 514, 1028, 2056, 4112, 66049, 132098, 264196, 528392} := by
    change (2 ^ 4 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_257, b_514, b_1028, b_2056, b_4112, b_66049, b_132098, b_264196, b_528392, a_1056784, a_528392, a_264196, a_132098, a_66049, a_4112, a_2056, a_1028, a_514, a_257, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_2113568 : b 2113568 = 0 := by
  have hd : (2113568 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32, 257, 514, 1028, 2056, 4112, 8224, 66049, 132098, 264196, 528392, 1056784} := by
    change (2 ^ 5 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, b_257, b_514, b_1028, b_2056, b_4112, b_8224, b_66049, b_132098, b_264196, b_528392, b_1056784, a_2113568, a_1056784, a_528392, a_264196, a_132098, a_66049, a_8224, a_4112, a_2056, a_1028, a_514, a_257, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_4227136 : b 4227136 = 0 := by
  have hd : (4227136 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32, 64, 257, 514, 1028, 2056, 4112, 8224, 16448, 66049, 132098, 264196, 528392, 1056784, 2113568} := by
    change (2 ^ 6 * 257 ^ 2 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, b_64, b_257, b_514, b_1028, b_2056, b_4112, b_8224, b_16448, b_66049, b_132098, b_264196, b_528392, b_1056784, b_2113568, a_4227136, a_2113568, a_1056784, a_528392, a_264196, a_132098, a_66049, a_16448, a_8224, a_4112, a_2056, a_1028, a_514, a_257, a_64, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_16974593 : b 16974593 = 64768 := by
  have hd : (16974593 : ℕ).properDivisors = {1, 257, 66049} := by
    change (2 ^ 0 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_257, b_66049, a_16974593, a_66049, a_257]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_33949186 : b 33949186 = -848128 := by
  have hd : (33949186 : ℕ).properDivisors = {1, 2, 257, 514, 66049, 132098, 16974593} := by
    change (2 ^ 1 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_257, b_514, b_66049, b_132098, b_16974593, a_33949186, a_16974593, a_132098, a_66049, a_514, a_257, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_67898372 : b 67898372 = -63969280 := by
  have hd : (67898372 : ℕ).properDivisors = {1, 2, 4, 257, 514, 1028, 66049, 132098, 264196, 16974593, 33949186} := by
    change (2 ^ 2 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_257, b_514, b_1028, b_66049, b_132098, b_264196, b_16974593, b_33949186, a_67898372, a_33949186, a_16974593, a_264196, a_132098, a_66049, a_1028, a_514, a_257, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_135796744 : b 135796744 = 331090944 := by
  have hd : (135796744 : ℕ).properDivisors = {1, 2, 4, 8, 257, 514, 1028, 2056, 66049, 132098, 264196, 528392, 16974593, 33949186, 67898372} := by
    change (2 ^ 3 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_257, b_514, b_1028, b_2056, b_66049, b_132098, b_264196, b_528392, b_16974593, b_33949186, b_67898372, a_135796744, a_67898372, a_33949186, a_16974593, a_528392, a_264196, a_132098, a_66049, a_2056, a_1028, a_514, a_257, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_271593488 : b 271593488 = -534773760 := by
  have hd : (271593488 : ℕ).properDivisors = {1, 2, 4, 8, 16, 257, 514, 1028, 2056, 4112, 66049, 132098, 264196, 528392, 1056784, 16974593, 33949186, 67898372, 135796744} := by
    change (2 ^ 4 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_257, b_514, b_1028, b_2056, b_4112, b_66049, b_132098, b_264196, b_528392, b_1056784, b_16974593, b_33949186, b_67898372, b_135796744, a_271593488, a_135796744, a_67898372, a_33949186, a_16974593, a_1056784, a_528392, a_264196, a_132098, a_66049, a_4112, a_2056, a_1028, a_514, a_257, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_543186976 : b 543186976 = 268435456 := by
  have hd : (543186976 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32, 257, 514, 1028, 2056, 4112, 8224, 66049, 132098, 264196, 528392, 1056784, 2113568, 16974593, 33949186, 67898372, 135796744, 271593488} := by
    change (2 ^ 5 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, b_257, b_514, b_1028, b_2056, b_4112, b_8224, b_66049, b_132098, b_264196, b_528392, b_1056784, b_2113568, b_16974593, b_33949186, b_67898372, b_135796744, b_271593488, a_543186976, a_271593488, a_135796744, a_67898372, a_33949186, a_16974593, a_2113568, a_1056784, a_528392, a_264196, a_132098, a_66049, a_8224, a_4112, a_2056, a_1028, a_514, a_257, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b_1086373952 : b 1086373952 = 0 := by
  have hd : (1086373952 : ℕ).properDivisors = {1, 2, 4, 8, 16, 32, 64, 257, 514, 1028, 2056, 4112, 8224, 16448, 66049, 132098, 264196, 528392, 1056784, 2113568, 4227136, 16974593, 33949186, 67898372, 135796744, 271593488, 543186976} := by
    change (2 ^ 6 * 257 ^ 3 : ℕ).properDivisors = _
    rw [proper_grid]
    decide
  rw [b_recurrence (by decide), hd]
  norm_num [Finset.sum_insert, b_1, b_2, b_4, b_8, b_16, b_32, b_64, b_257, b_514, b_1028, b_2056, b_4112, b_8224, b_16448, b_66049, b_132098, b_264196, b_528392, b_1056784, b_2113568, b_4227136, b_16974593, b_33949186, b_67898372, b_135796744, b_271593488, b_543186976, a_1086373952, a_543186976, a_271593488, a_135796744, a_67898372, a_33949186, a_16974593, a_4227136, a_2113568, a_1056784, a_528392, a_264196, a_132098, a_66049, a_16448, a_8224, a_4112, a_2056, a_1028, a_514, a_257, a_64, a_32, a_16, a_8, a_4, a_2]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem witness_zero : b 1086373952 = 0 := b_1086373952

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem prime_exponent_le_one {q : ℕ} (hq : q.Prime) :
    q.factorization 257 ≤ 1 := by
  rw [hq.factorization]
  by_cases h : q = 257
  · subst q
    simp
  · simp [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem exponent_two_pow (i : ℕ) : (2 ^ i : ℕ).factorization 257 = 0 := by
  simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬257 ∣ 2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem witness_exponent : (1086373952 : ℕ).factorization 257 = 3 := by
  change (2 ^ 6 * 257 ^ 3 : ℕ).factorization 257 = 3
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    exponent_two_pow, Nat.Prime.factorization_pow prime257]
  simp

end OMA.S_oeis_a345053

open OMA.S_oeis_a345053

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a345053.main) := by
  intro h
  have hcases := h 1086373952 (by decide) witness_zero
  have hf := witness_exponent
  rcases hcases with ⟨i, he⟩ | ⟨i, p, hp, he⟩ | ⟨i, p, q, hp, hq, he⟩ | ⟨p, hp, he⟩
  · rw [he, exponent_two_pow] at hf
    omega
  · rw [he, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
      exponent_two_pow] at hf
    have := prime_exponent_le_one hp
    omega
  · rw [he, Nat.factorization_mul (mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero,
      Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
      Finsupp.add_apply, exponent_two_pow] at hf
    have := prime_exponent_le_one hp
    have := prime_exponent_le_one hq
    omega
  · rw [he, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬257 ∣ 7 ^ 2)] at hf
    have := prime_exponent_le_one hp
    omega
