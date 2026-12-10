module

public import Reciprocity.Congr
public import Reciprocity.Value
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section

/-!
# Powers of `i` with integer exponents, unit values, and primary rational divisors

`ipow k = i^k` for `k : ℤ`. The values of the symbol of `i - 1` at rational primes, and the
induction that extends a formula `χ(x) = i^{E(x)}` from primary prime divisors `x = ±q ≡ 1 (mod 4)`
of a fixed integer to all its divisors `x ≡ 1 (mod 4)`, when `E` is additive modulo 4.
-/

noncomputable section

namespace Reciprocity

/-- `i^k` for an integer exponent. -/
def ipow (k : ℤ) : GaussianInt := gi ^ (k % 4).toNat

theorem ipow_congr {k l : ℤ} (h : k % 4 = l % 4) : ipow k = ipow l := by
  unfold ipow; rw [h]

theorem ipow_add (k l : ℤ) : ipow (k + l) = ipow k * ipow l := by
  unfold ipow
  rw [← pow_add, gi_pow_mod ((k % 4).toNat + (l % 4).toNat)]
  congr 1
  omega

theorem ipow_natCast (n : ℕ) : ipow n = gi ^ n := by
  unfold ipow
  rw [gi_pow_mod n]
  congr 1

theorem ipow_zero : ipow 0 = 1 := by simp [ipow]

theorem neg_one_pow_eq_ipow (n : ℕ) : (-1 : GaussianInt) ^ n = ipow (2 * n) := by
  rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, ipow_natCast, pow_mul, pow_two,
    gi_mul_gi]

theorem star_ipow (k : ℤ) : star (ipow k) = ipow (-k) := by
  unfold ipow
  rw [star_pow, show star gi = gi ^ 3 by decide, ← pow_mul, gi_pow_mod]
  congr 1
  omega

theorem ipow_mul_star (k : ℤ) : ipow k * star (ipow k) = 1 := by
  rw [star_ipow, ← ipow_add, add_neg_cancel, ipow_zero]

/-! ### The symbol of `i - 1` at rational primes -/

theorem star_gi_sub_one : star (gi - 1) = gi * (gi - 1) := by decide

theorem gi_sub_one_mul_star : (gi - 1) * star (gi - 1) = 2 := by decide

/-- `((i - 1)/q)₄ = i^((q+1)/4)` for a prime `q ≡ 3 (mod 4)`. -/
theorem qres_inert_gi_sub_one {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 4 = 3) :
    qres (q : GaussianInt) (gi - 1) = gi ^ ((q + 1) / 4) := by
  have hf := isResidueField_phiQ (q := q) hq3
  set f := phiQ q (by omega)
  have hcard := hf.card_four
  rw [card_galoisField_two] at hcard
  set u := f (gi - 1)
  have hst : u ^ q = f gi * u := by
    rw [← phiQ_star hq3, star_gi_sub_one, map_mul]
  have hu : u ≠ 0 := fun h0 => hf.two (by
    have := congrArg f gi_sub_one_mul_star
    rw [map_mul, map_ofNat] at this
    rw [← this, show f (gi - 1) = u from rfl, h0, zero_mul])
  have hq1 : u ^ (q - 1) = f gi := by
    have : u ^ (q - 1) * u = f gi * u := by
      rw [← pow_succ, show q - 1 + 1 = q by have := hq.out.two_le; omega, hst]
    exact mul_right_cancel₀ hu this
  obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  have hQ : qexp (q : GaussianInt) = (q - 1) * ((q + 1) / 4) := by
    have hsq : q ^ 2 = 16 * (k * k) + 24 * k + 9 := by rw [hk]; ring
    have : (q - 1) * ((q + 1) / 4) = 4 * (k * k) + 6 * k + 2 := by
      rw [hk, show 4 * k + 3 - 1 = 4 * k + 2 by omega, show (4 * k + 3 + 1) / 4 = k + 1 by omega]
      ring
    omega
  apply hf.qres_eq_pow hu
  rw [hQ, pow_mul, hq1]

/-- `((i - 1)/λ)₄ ((i - 1)/λ̄)₄ = i^(3(q-1)/4)` for `λ = c + di` of prime norm `q ≠ 2`. -/
theorem qres_split_gi_sub_one {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) {c d : ℤ}
    (hcd : c ^ 2 + d ^ 2 = q) :
    qres ⟨c, d⟩ (gi - 1) * qres ⟨c, -d⟩ (gi - 1) = gi ^ (3 * ((q - 1) / 4)) := by
  have hf := isResidueField_phi hcd hq2
  set f := phi q c d hcd
  have h2 : f (gi - 1) * f (star (gi - 1)) = 2 := by rw [← map_mul, gi_sub_one_mul_star, map_ofNat]
  have hx : f (gi - 1) ≠ 0 := fun h0 => hf.two (by rw [← h2, h0, zero_mul])
  have hgi : f gi ≠ 0 := map_gi_ne_zero f
  have hQ := qexp_eq' hcd
  have egi : qres ⟨c, d⟩ gi = gi ^ ((q - 1) / 4) := hf.qres_eq_pow hgi (by rw [hQ])
  obtain ⟨k, hk⟩ := hf.exists_pow hx
  have ex : qres ⟨c, d⟩ (gi - 1) = gi ^ k := hf.qres_eq_pow hx hk
  have e' : qres ⟨c, -d⟩ (gi - 1) = star (qres ⟨c, d⟩ (star (gi - 1))) := by
    rw [← qres_star hcd hq2, star_star]
  rw [e', star_gi_sub_one, hf.qres_mul, egi, ex, star_mul, star_pow, star_pow,
    show star gi = gi ^ 3 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, gi_pow_mod,
    gi_pow_mod (3 * ((q - 1) / 4))]
  congr 1
  omega

/-! ### Primary rational divisors -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem odd_of_mod_four {x : ℤ} (hx : x % 4 = 1) : x.natAbs % 2 = 1 := by omega

/-- If `F(x) = i^{E(x)}`, for `F` multiplicative, at every `x = ±q ≡ 1 (mod 4)` with `q` a prime dividing `N`, and `E` is
additive modulo 4 on `1 (mod 4)`, then `χ(x) = i^{E(x)}` for every divisor `x ≡ 1 (mod 4)` of
`N`. -/
theorem primary_divisor (F : ℤ → GaussianInt) (hF1 : F 1 = 1)
    (hFmul : ∀ y z : ℤ, F (y * z) = F y * F z) (E : ℤ → ℤ) {N : ℤ} (hN : N ≠ 0)
    (hE : ∀ y z : ℤ, y % 4 = 1 → z % 4 = 1 → E (y * z) % 4 = (E y + E z) % 4)
    (hE1 : E 1 % 4 = 0)
    (hprime : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ N → ∀ x : ℤ, (x = q ∨ x = -q) → x % 4 = 1 →
      F x = ipow (E x)) :
    ∀ x : ℤ, x ∣ N → x % 4 = 1 → F x = ipow (E x) := by
  intro x hxN hx1
  have key : ∀ m : ℕ, ∀ x : ℤ, x.natAbs = m → x ∣ N → x % 4 = 1 → F x = ipow (E x) := by
    intro m
    induction m using Nat.recOnMul with
    | zero =>
      intro x hx hxN _
      have : x = 0 := Int.natAbs_eq_zero.mp hx
      subst this
      exact absurd (zero_dvd_iff.mp hxN) hN
    | one =>
      intro x hx _ hx1
      have : x = 1 := by omega
      subst this
      rw [ipow_congr (show E 1 % 4 = (0 : ℤ) % 4 by omega), ipow_zero, hF1]
    | prime q hq =>
      intro x hx hxN hx1
      have hxq : x = q ∨ x = -q := by omega
      have hqN : (q : ℤ) ∣ N := by
        rcases hxq with h | h <;> rw [h] at hxN
        · exact hxN
        · exact (neg_dvd).mp hxN
      exact hprime q hq hqN x hxq hx1
    | mul m n ihm ihn =>
      intro x hx hxN hx1
      have hodd : (m * n) % 2 = 1 := by have := odd_of_mod_four hx1; omega
      have hm2 : m % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · exfalso; have := Nat.mul_mod m n 2; rw [h] at this; omega
        · exact h
      have hn2 : n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · exfalso; have := Nat.mul_mod m n 2; rw [h] at this; simp at this; omega
        · exact h
      set y : ℤ := if m % 4 = 1 then (m : ℤ) else -(m : ℤ)
      set z : ℤ := if n % 4 = 1 then (n : ℤ) else -(n : ℤ)
      have hy1 : y % 4 = 1 := by simp only [y]; split_ifs with h <;> omega
      have hz1 : z % 4 = 1 := by simp only [z]; split_ifs with h <;> omega
      have hyabs : y.natAbs = m := by simp only [y]; split_ifs <;> simp
      have hzabs : z.natAbs = n := by simp only [z]; split_ifs <;> simp
      have hyz : x = y * z := by
        have habs : (y * z).natAbs = x.natAbs := by rw [Int.natAbs_mul, hyabs, hzabs, hx]
        have h1 : (y * z) % 4 = 1 := by
          obtain ⟨u, hu⟩ : ∃ u, y = 4 * u + 1 := ⟨y / 4, by omega⟩
          obtain ⟨v, hv⟩ : ∃ v, z = 4 * v + 1 := ⟨z / 4, by omega⟩
          rw [hu, hv, show (4 * u + 1) * (4 * v + 1) = 4 * (4 * u * v + u + v) + 1 by ring]
          omega
        rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
        · exact h.symm
        · omega
      have hyN : y ∣ N := dvd_trans ⟨z, hyz⟩ hxN
      have hzN : z ∣ N := dvd_trans ⟨y, by rw [hyz, mul_comm]⟩ hxN
      rw [hyz, hFmul, ihm y hyabs hyN hy1, ihn z hzabs hzN hz1, ← ipow_add]
      exact ipow_congr (hE y z hy1 hz1).symm
  exact key _ x rfl hxN hx1

theorem chi_primary_divisor (χ : MulChar (ZMod p) GaussianInt) (E : ℤ → ℤ) {N : ℤ} (hN : N ≠ 0)
    (hE : ∀ y z : ℤ, y % 4 = 1 → z % 4 = 1 → E (y * z) % 4 = (E y + E z) % 4)
    (hE1 : E 1 % 4 = 0)
    (hprime : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ N → ∀ x : ℤ, (x = q ∨ x = -q) → x % 4 = 1 →
      χ x = ipow (E x)) :
    ∀ x : ℤ, x ∣ N → x % 4 = 1 → χ x = ipow (E x) :=
  primary_divisor (fun x => χ x) (by simp) (fun y z => by simp) E hN hE hE1 hprime

end Reciprocity
