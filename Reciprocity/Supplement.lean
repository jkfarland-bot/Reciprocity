module

public import Reciprocity.Primary

@[expose] public section

/-!
# The supplementary laws for `1 + i` and `2`

For `π = a + bi` primary (`b` even, `a + b ≡ 1 (mod 4)`) of odd prime norm `p`:
`((1+i)/π)₄ = i^((a - b - b² - 1)/4)` and `(2/π)₄ = i^(ab/2)`.

Modulo `π`, `a (1 + i) ≡ a + b`, so `((1+i)/π)₄ = χ(a + b)/χ(a)`. At a prime `q ∣ a + b`,
`π ≡ b (i - 1) (mod q)`, so the reductions of `Congr.lean` and the values of the symbol of `i - 1`
give `χ(±q) = i^{-(±q - 1)/4}` at the primary sign; at a prime `q ∣ a`, `χ(±q) = (-1)^{(±q-1)/4}`.
-/

noncomputable section

namespace Reciprocity

theorem div4_mul {y z : ℤ} (hy : y % 4 = 1) (hz : z % 4 = 1) :
    (y * z - 1) / 4 = (y - 1) / 4 + (z - 1) / 4 + 4 * ((y - 1) / 4 * ((z - 1) / 4)) := by
  obtain ⟨u, rfl⟩ : ∃ u, y = 4 * u + 1 := ⟨y / 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, z = 4 * v + 1 := ⟨z / 4, by omega⟩
  rw [show (4 * u + 1) * (4 * v + 1) - 1 = 4 * (u + v + 4 * (u * v)) by ring,
    show (4 * u + 1 - 1) / 4 = u by omega, show (4 * v + 1 - 1) / 4 = v by omega]
  omega

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

section Supp

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

omit hab hp2 hχ hb in
theorem chi_neg_cast (q : ℕ) : χ ((-(q : ℤ) : ℤ) : ZMod p) = χ (-1) * χ q := by
  rw [← map_mul]; congr 1; push_cast; ring

/-- `χ` at the primary divisors of `a`: `χ(x) = (-1)^((x-1)/4)`. -/
theorem chi_primary_a (x : ℤ) (hx : x ∣ a) (hx1 : x % 4 = 1) : χ x = ipow (2 * ((x - 1) / 4)) := by
  have ha0 : a ≠ 0 := by have := a_odd hab hp2 hb; omega
  refine chi_primary_divisor χ (fun x => 2 * ((x - 1) / 4)) ha0 ?_ (by norm_num) ?_ x hx hx1
  · intro y z hy hz; rw [div4_mul hy hz]; omega
  · intro q hq hqa x hxq hx1
    have : Fact q.Prime := ⟨hq⟩
    rcases hxq with rfl | rfl
    · have hq1 : q % 4 = 1 := by omega
      rw [Int.cast_natCast, chi_prime_one hab hp2 hχ hb hq1 hqa, neg_one_pow_eq_ipow]
      apply ipow_congr; omega
    · have hq3 : q % 4 = 3 := by omega
      rw [chi_neg_cast, mul_comm, chi_prime_three hab hp2 hχ hb hq3 hqa,
        neg_one_pow_eq_ipow]
      apply ipow_congr; omega

/-- `χ` at the primary divisors of `a + b`: `χ(x) = i^{-(x-1)/4}`. -/
theorem chi_primary_sum (x : ℤ) (hx : x ∣ a + b) (hx1 : x % 4 = 1) :
    χ x = ipow (-((x - 1) / 4)) := by
  have hao := a_odd hab hp2 hb
  have hs0 : a + b ≠ 0 := by omega
  refine chi_primary_divisor χ (fun x => -((x - 1) / 4)) hs0 ?_ (by norm_num) ?_ x hx hx1
  · intro y z hy hz; rw [div4_mul hy hz]; omega
  · intro q hq hqs x hxq hx1
    have : Fact q.Prime := ⟨hq⟩
    have hqb : ¬ (q : ℤ) ∣ b := fun hqb => by
      have hqa : (q : ℤ) ∣ a := by
        have := dvd_sub hqs hqb; rwa [add_sub_cancel_right] at this
      exact not_dvd_b hab hqa hqb
    have hqp : q ≠ p := by
      rintro rfl
      have hpa : (q : ℤ) ∣ a := by
        have h2 : (q : ℤ) ∣ 2 * b ^ 2 := by
          have : 2 * b ^ 2 = (q : ℤ) - (a + b) * (a - b) := by linear_combination hab
          rw [this]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hqs _)
        have hq2 : ¬ (q : ℤ) ∣ 2 := by
          intro h; have := Int.le_of_dvd two_pos h; have := hq.two_le; have : q ≠ 2 := hp2
          omega
        have hb2 : (q : ℤ) ∣ b := Int.Prime.dvd_pow' hq
          ((Int.Prime.dvd_mul' hq h2).resolve_left hq2)
        exact absurd hb2 hqb
      exact q_ne_p_of_dvd hab hpa rfl
    have hc : (q : GaussianInt) ∣ ⟨a, b⟩ - (b : GaussianInt) * (gi - 1) := by
      have e : (⟨a, b⟩ : GaussianInt) - (b : GaussianInt) * (gi - 1) = ((a + b : ℤ) : GaussianInt) := by
        ext <;> simp [gi]
      rw [e]
      have := (Int.castRingHom GaussianInt).map_dvd hqs
      simpa using this
    rcases hxq with rfl | rfl
    · have hq1 : q % 4 = 1 := by omega
      obtain ⟨c, d, hcd⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
      have hcd' : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = q := by exact_mod_cast hcd
      rw [Int.cast_natCast, chi_split_congr hab hp2 hχ hb hq1 hqp hcd' hqb hc,
        qres_split_gi_sub_one (by omega) hcd', ← ipow_natCast]
      apply ipow_congr; push_cast; omega
    · have hq3 : q % 4 = 3 := by omega
      rw [chi_neg_cast, mul_comm, chi_inert_congr hab hp2 hχ hb hq3 hqp hqb hc,
        qres_inert_gi_sub_one hq3, ← ipow_natCast]
      apply ipow_congr; push_cast; omega

omit hχ hb in
theorem qres_gi_pi : qres ⟨a, b⟩ gi = gi ^ ((p - 1) / 4) := by
  have hf := isResidueField_phi hab hp2
  exact hf.qres_eq_pow (map_gi_ne_zero _) (by rw [qexp_eq' hab])

theorem chi_a_ipow : ∃ K : ℤ, χ a = ipow K ∧
    (a % 4 = 1 → K = 2 * ((a - 1) / 4)) ∧
    (a % 4 = 3 → K = 2 * ((p - 1) / 4 : ℕ) + 2 * ((-a - 1) / 4)) := by
  have hao := a_odd hab hp2 hb
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h1 | h3
  · exact ⟨_, chi_primary_a hab hp2 hχ hb a dvd_rfl h1, fun _ => rfl, fun h => by omega⟩
  · refine ⟨2 * ((p - 1) / 4 : ℕ) + 2 * ((-a - 1) / 4), ?_, fun h => by omega, fun _ => rfl⟩
    have e : (a : ZMod p) = -1 * ((-a : ℤ) : ZMod p) := by push_cast; ring
    rw [e, map_mul, chi_neg_one hab hp2 hχ, neg_one_pow_eq_ipow,
      chi_primary_a hab hp2 hχ hb (-a) (neg_dvd.mpr dvd_rfl) (by omega), ← ipow_add]

/-- **The supplement for `1 + i`.** For `π = a + bi` primary: `((1+i)/π)₄ = i^((a - b - b² - 1)/4)`. -/
theorem qres_one_add_gi_chi (hprim : (a + b) % 4 = 1) :
    qres ⟨a, b⟩ (1 + gi) = ipow ((a - b - b ^ 2 - 1) / 4) := by
  have hf := isResidueField_phi hab hp2
  have e1 : qres ⟨a, b⟩ ((a : GaussianInt) * (1 + gi)) = qres ⟨a, b⟩ ((a + b : ℤ) : GaussianInt) := by
    apply hf.qres_congr
    have hd : (⟨a, b⟩ : GaussianInt) ∣ (a : GaussianInt) * (1 + gi) - ((a + b : ℤ) : GaussianInt) :=
      ⟨gi, by ext <;> simp [gi]⟩
    have := (hf.ker _).mp hd
    rwa [map_sub, sub_eq_zero] at this
  rw [hf.qres_mul, ← hχ, ← hχ, chi_primary_sum hab hp2 hχ hb (a + b) dvd_rfl hprim] at e1
  obtain ⟨K, hK, hK1, hK3⟩ := chi_a_ipow hab hp2 hχ hb
  rw [hK] at e1
  have hX : qres ⟨a, b⟩ (1 + gi) = ipow (-((a + b - 1) / 4) + -K) := by
    rw [ipow_add, ← e1, ← star_ipow, mul_comm (ipow K), mul_assoc, ipow_mul_star, mul_one]
  rw [hX]
  apply ipow_congr
  have hao := a_odd hab hp2 hb
  obtain ⟨w', hw'⟩ := hb
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h1 | h3
  · rw [hK1 h1]
    obtain ⟨w, rfl⟩ : ∃ w, b = 4 * w := ⟨b / 4, by omega⟩
    rw [show (4 * w) ^ 2 = 16 * (w * w) by ring]
    omega
  · rw [hK3 h3]
    obtain ⟨u, rfl⟩ : ∃ u, a = 4 * u + 3 := ⟨a / 4, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, b = 4 * w + 2 := ⟨b / 4, by omega⟩
    have hp' : (p : ℤ) = 16 * (u * u) + 24 * u + 9 + (16 * (w * w) + 16 * w + 4) := by
      rw [← hab]; ring
    rw [show (4 * w + 2) ^ 2 = 16 * (w * w) + 16 * w + 4 by ring]
    omega

/-- **The supplement for `2`.** For `π = a + bi` primary: `(2/π)₄ = i^(ab/2)`. -/
theorem qres_two_chi (hprim : (a + b) % 4 = 1) : qres ⟨a, b⟩ 2 = ipow (a * b / 2) := by
  have hf := isResidueField_phi hab hp2
  have h2 : (2 : GaussianInt) = -1 * gi * (1 + gi) * (1 + gi) := by decide
  have hm1 : qres ⟨a, b⟩ (-1) = ipow (2 * ((p - 1) / 4 : ℕ)) := by
    rw [← neg_one_pow_eq_ipow, ← chi_neg_one hab hp2 hχ]
    have := hχ (-1); push_cast at this; exact this.symm
  rw [h2, hf.qres_mul, hf.qres_mul, hf.qres_mul, hm1, qres_gi_pi hab hp2,
    qres_one_add_gi_chi hab hp2 hχ hb hprim, ← ipow_natCast, ← ipow_add, ← ipow_add, ← ipow_add]
  apply ipow_congr
  have hao := a_odd hab hp2 hb
  obtain ⟨w', hw'⟩ := hb
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h1 | h3
  · obtain ⟨u, rfl⟩ : ∃ u, a = 4 * u + 1 := ⟨a / 4, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, b = 4 * w := ⟨b / 4, by omega⟩
    have hp' : (p : ℤ) = 16 * (u * u) + 8 * u + 1 + 16 * (w * w) := by rw [← hab]; ring
    rw [show (4 * w) ^ 2 = 16 * (w * w) by ring,
      show (4 * u + 1) * (4 * w) = 16 * (u * w) + 4 * w by ring]
    push_cast
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, a = 4 * u + 3 := ⟨a / 4, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, b = 4 * w + 2 := ⟨b / 4, by omega⟩
    have hp' : (p : ℤ) = 16 * (u * u) + 24 * u + 9 + (16 * (w * w) + 16 * w + 4) := by
      rw [← hab]; ring
    rw [show (4 * w + 2) ^ 2 = 16 * (w * w) + 16 * w + 4 by ring,
      show (4 * u + 3) * (4 * w + 2) = 16 * (u * w) + 8 * u + 12 * w + 6 by ring]
    push_cast
    omega

end Supp

end Reciprocity
