module

public import Reciprocity.Rational

@[expose] public section

/-!
# The value of `(a/π)₄`

For `π = a + bi`, `a² + b² = p` prime, `b` even: for every positive divisor `m` of `a`,
`χ(m) = (-1)^(Q·[m ≡ 3 (mod 4)]) i^((m² - 1)/4)`, `Q = (p - 1)/4`; and for `a ≡ 3 (mod 4)`,
`(a/π)₄ = (-1)^Q i^((a² - 1)/4)`. For `p ≡ 5 (mod 8)` this is `i^(Q+1)`.
-/

noncomputable section

namespace Reciprocity

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

/-- `[m ≡ 3 (mod 4)]`. -/
def t3 (m : ℕ) : ℕ := if m % 4 = 3 then 1 else 0

/-- `(m² - 1)/4`. -/
def e4 (m : ℕ) : ℕ := (m ^ 2 - 1) / 4

theorem e4_odd (s : ℕ) : e4 (2 * s + 1) = s * (s + 1) := by
  unfold e4
  rw [show (2 * s + 1) ^ 2 - 1 = 4 * (s * (s + 1)) by ring_nf; omega]
  omega

theorem e4_mul_mod {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    e4 (m * n) % 4 = (e4 m + e4 n) % 4 := by
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
  rw [show (2 * s + 1) * (2 * t + 1) = 2 * (2 * s * t + s + t) + 1 by ring, e4_odd, e4_odd, e4_odd]
  rw [show (2 * s * t + s + t) * (2 * s * t + s + t + 1) =
      s * (s + 1) + t * (t + 1) + 4 * (s * t * (s * t + s + t + 1)) by ring]
  omega

theorem t3_mul_mod {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    t3 (m * n) % 2 = (t3 m + t3 n) % 2 := by
  unfold t3
  have h1 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have h2 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hmn : (m * n) % 4 = (m % 4) * (n % 4) % 4 := Nat.mul_mod _ _ _
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, hmn]

theorem gi_pow_mod (k : ℕ) : gi ^ k = gi ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, gi_pow_four, one_pow, one_mul]

theorem neg_one_pow_mod (k : ℕ) : (-1 : GaussianInt) ^ k = (-1) ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `(-1)^((q-1)/4) = i^((q² - 1)/4)` for `q ≡ 1 (mod 4)`. -/
theorem neg_one_pow_one (q : ℕ) (hq : q % 4 = 1) : (-1 : GaussianInt) ^ ((q - 1) / 4) = gi ^ e4 q := by
  obtain ⟨n, rfl⟩ : ∃ n, q = 4 * n + 1 := ⟨q / 4, by omega⟩
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, e4_odd, show (2 * (2 * n) + 1 - 1) / 4 = n by omega,
    show 2 * n * (2 * n + 1) = 2 * (n * (2 * n + 1)) by ring, pow_mul, pow_two, gi_mul_gi,
    show n * (2 * n + 1) = n + 2 * (n * n) by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- `(-1)^((q+1)/4) = i^((q² - 1)/4)` for `q ≡ 3 (mod 4)`. -/
theorem neg_one_pow_three (q : ℕ) (hq : q % 4 = 3) : (-1 : GaussianInt) ^ ((q + 1) / 4) = gi ^ e4 q := by
  obtain ⟨n, rfl⟩ : ∃ n, q = 4 * n + 3 := ⟨q / 4, by omega⟩
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring, e4_odd, show (2 * (2 * n + 1) + 1 + 1) / 4 = n + 1 by omega,
    show (2 * n + 1) * (2 * n + 1 + 1) = 2 * ((2 * n + 1) * (n + 1)) by ring, pow_mul, pow_two, gi_mul_gi,
    show (2 * n + 1) * (n + 1) = (n + 1) + 2 * (n * (n + 1)) by ring]
  conv_rhs => rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

section Value

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

omit hχ in
theorem a_odd : a % 2 = 1 := by
  by_contra h
  have ha : (2 : ℤ) ∣ a := by omega
  have : (2 : ℤ) ∣ p := by rw [← hab]; exact dvd_add (dvd_pow ha two_ne_zero) (dvd_pow hb two_ne_zero)
  have h2p : (2 : ℕ) ∣ p := by exact_mod_cast this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2p).symm

/-- **`χ` at the positive divisors of `a`.** -/
theorem chi_divisor (m : ℕ) (hm : (m : ℤ) ∣ a) :
    χ m = (-1) ^ ((p - 1) / 4 * t3 m) * gi ^ e4 m := by
  have hA : (a.natAbs) % 2 = 1 := by have := a_odd hab hp2 hb; omega
  have hmA : m ∣ a.natAbs := Int.natCast_dvd.mp hm
  induction m using Nat.recOnMul with
  | zero =>
    exfalso
    have := Nat.eq_zero_of_zero_dvd hmA
    omega
  | one => simp [t3, e4]
  | prime q hq =>
    have : Fact q.Prime := ⟨hq⟩
    have hqodd : q % 2 = 1 := by
      obtain ⟨k, hk⟩ := hmA
      have := Nat.mul_mod q k 2
      rw [← hk] at this
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rcases Nat.mod_two_eq_zero_or_one k with h' | h' <;>
        simp_all
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h1 | h3
    · rw [chi_prime_one hab hp2 hχ hb h1 hm, neg_one_pow_one q h1]
      simp [t3, h1]
    · have hc := chi_prime_three hab hp2 hχ hb h3 hm
      rw [chi_neg_one hab hp2 hχ, neg_one_pow_three q h3] at hc
      have hQ : ((-1 : GaussianInt)) ^ ((p - 1) / 4) * (-1) ^ ((p - 1) / 4) = 1 := by
        rw [← mul_pow]; simp
      simp only [t3, h3, ite_true, mul_one]
      linear_combination (-1 : GaussianInt) ^ ((p - 1) / 4) * hc - χ q * hQ
  | mul m n ihm ihn =>
    have hmn : m * n ∣ a.natAbs := hmA
    have hm' : m ∣ a.natAbs := dvd_trans (dvd_mul_right m n) hmn
    have hn' : n ∣ a.natAbs := dvd_trans (dvd_mul_left n m) hmn
    have odd_of : ∀ d, d ∣ a.natAbs → d % 2 = 1 := by
      intro d ⟨k, hk⟩
      have := Nat.mul_mod d k 2
      rw [← hk] at this
      rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rcases Nat.mod_two_eq_zero_or_one k with h' | h' <;>
        simp_all
    have hmo := odd_of m hm'
    have hno := odd_of n hn'
    rw [Nat.cast_mul, map_mul, ihm (Int.natCast_dvd.mpr hm') hm', ihn (Int.natCast_dvd.mpr hn') hn']
    rw [gi_pow_mod (e4 (m * n)), e4_mul_mod hmo hno, ← gi_pow_mod,
      neg_one_pow_mod ((p - 1) / 4 * t3 (m * n)), Nat.mul_mod, t3_mul_mod hmo hno, ← Nat.mul_mod,
      ← neg_one_pow_mod, mul_add, pow_add, pow_add]
    ring

/-- **The value of `(a/π)₄`** for `a ≡ 3 (mod 4)`: `(-1)^Q i^((a² - 1)/4)`. -/
theorem chi_a (ha3 : a % 4 = 3) : χ a = (-1) ^ ((p - 1) / 4) * gi ^ e4 a.natAbs := by
  have hdvd : ((a.natAbs : ℕ) : ℤ) ∣ a := Int.natAbs_dvd.mpr dvd_rfl
  have hd := chi_divisor hab hp2 hχ hb a.natAbs hdvd
  rcases le_or_gt 0 a with hpos | hneg
  · have hA : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hpos
    have h3 : a.natAbs % 4 = 3 := by omega
    have hc : (a : ZMod p) = ((a.natAbs : ℕ) : ZMod p) := by
      rw [← Int.cast_natCast, hA]
    rw [hc, hd]
    simp [t3, h3]
  · have hA : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hneg.le
    have h1 : a.natAbs % 4 = 1 := by omega
    have hc : (a : ZMod p) = -1 * ((a.natAbs : ℕ) : ZMod p) := by
      rw [← Int.cast_natCast, hA]; push_cast; ring
    rw [hc, map_mul, hd, chi_neg_one hab hp2 hχ]
    simp [t3, h1]

/-- **The pinned value.** For `p ≡ 5 (mod 8)` and `a ≡ 3 (mod 4)`: `(a/π)₄ = i^(Q+1)`. -/
theorem chi_a_pinned (hp8 : p % 8 = 5) (ha3 : a % 4 = 3) :
    χ a = gi ^ ((p - 1) / 4 + 1) := by
  rw [chi_a hab hp2 hχ hb ha3]
  set A := a.natAbs
  set B := b.natAbs
  have hpn : A ^ 2 + B ^ 2 = p := by
    have : ((A ^ 2 + B ^ 2 : ℕ) : ℤ) = p := by
      push_cast; rw [Int.natAbs_sq, Int.natAbs_sq]; exact hab
    exact_mod_cast this
  have hAodd : A % 2 = 1 := by have := a_odd hab hp2 hb; omega
  have hBeven : B % 2 = 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, A = 2 * s + 1 := ⟨A / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, B = 2 * c := ⟨B / 2, by omega⟩
  have he : e4 A = s * (s + 1) := by rw [hs, e4_odd]
  have hp' : p = 4 * (s * (s + 1)) + 4 * (c * c) + 1 := by
    rw [← hpn, hs, hc]; ring
  have hev : (s * (s + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self s)
  have hcodd : c % 2 = 1 := by
    have h8 : (4 * (s * (s + 1)) + 4 * (c * c) + 1) % 8 = 5 := by rw [← hp']; exact hp8
    have hcc : (c * c) % 2 = (c % 2) * (c % 2) % 2 := Nat.mul_mod _ _ _
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] at hcc <;> omega
  obtain ⟨d, hd⟩ : ∃ d, c = 2 * d + 1 := ⟨c / 2, by omega⟩
  have hQ : (p - 1) / 4 = s * (s + 1) + c * c := by omega
  have hcc : c * c = 4 * (d * d + d) + 1 := by rw [hd]; ring
  rw [he, hQ, show ((-1 : GaussianInt)) ^ (s * (s + 1) + c * c) = gi ^ (2 * (s * (s + 1) + c * c)) by
    rw [pow_mul, pow_two, gi_mul_gi], ← pow_add, gi_pow_mod, gi_pow_mod (s * (s + 1) + c * c + 1)]
  congr 1
  omega

end Value

end Reciprocity
