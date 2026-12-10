module

public import Reciprocity.Laws

@[expose] public section

/-!
# The rational laws at a congruence `π ≡ r ε (mod q)`

If a rational prime `q ≠ p` divides `π - r ε` with `r` a rational integer prime to `q`, the rational
laws reduce `χ(q)` to the symbol of `ε` alone: rational integers prime to `q` have symbol `1` at an
inert `q`, and symbols at `λ` and `λ̄` that multiply to `1` at a split `q = λ λ̄`.
-/

noncomputable section

namespace Reciprocity

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

omit hp in
/-- A rational integer prime to an inert `q` has symbol `1` modulo `q`. -/
theorem qres_intCast_inert {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 4 = 3) {r : ℤ}
    (hr : ¬ (q : ℤ) ∣ r) : qres (q : GaussianInt) (r : GaussianInt) = 1 := by
  have hf := isResidueField_phiQ (q := q) hq3
  have hcard := hf.card_four
  rw [card_galoisField_two] at hcard
  have hfr : phiQ q (by omega) (r : GaussianInt) = (r : GaloisField q 2) := map_intCast _ r
  have h1 : (r : GaloisField q 2) ^ (q - 1) = 1 := cast_pow_sub_one hr
  have hr0 : (r : GaloisField q 2) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by have := hq.out.two_le; omega)] at h1; exact zero_ne_one h1
  rw [← pow_zero gi]
  apply hf.qres_eq_pow (by rw [hfr]; exact hr0)
  obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  have hQ : qexp (q : GaussianInt) = (q - 1) * (k + 1) := by
    have hsq : q ^ 2 = 16 * (k * k) + 24 * k + 9 := by rw [hk]; ring
    have : (q - 1) * (k + 1) = 4 * (k * k) + 6 * k + 2 := by
      rw [hk, show 4 * k + 3 - 1 = 4 * k + 2 by omega]; ring
    omega
  rw [hfr, hQ, pow_mul, h1, one_pow, pow_zero]

omit hp in
/-- At a split `q = c² + d²`, a rational integer prime to `q` has symbols at `λ` and `λ̄`
multiplying to `1`. -/
theorem qres_intCast_split {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) {c d : ℤ}
    (hcd : c ^ 2 + d ^ 2 = q) {r : ℤ} (hr : ¬ (q : ℤ) ∣ r) :
    qres ⟨c, d⟩ (r : GaussianInt) * qres ⟨c, -d⟩ (r : GaussianInt) = 1 := by
  have hf := isResidueField_phi hcd hq2
  have hfr : phi q c d hcd (r : GaussianInt) ≠ 0 := by
    rw [map_intCast]
    exact fun h0 => hr ((ZMod.intCast_zmod_eq_zero_iff_dvd r q).mp h0)
  obtain ⟨k, hk⟩ := hf.exists_pow hfr
  have e : qres ⟨c, d⟩ (r : GaussianInt) = gi ^ k := hf.qres_eq_pow hfr hk
  have hs : star (r : GaussianInt) = r := by ext <;> simp
  rw [← hs, qres_star hcd hq2, hs, e, star_pow, ← mul_pow, show gi * star gi = 1 by decide, one_pow]

omit hp in
theorem dvd_of_dvd_natCast {q : ℕ} {x y : GaussianInt} (hx : x ∣ (q : GaussianInt))
    (h : (q : GaussianInt) ∣ y) : x ∣ y := dvd_trans hx h

section Congr

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

/-- **Inert reduction.** If `q ∣ π - r ε`, `q ∤ r`: `χ(q) χ(-1) = (ε/q)₄`. -/
theorem chi_inert_congr {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 4 = 3) (hqp : q ≠ p) {r : ℤ}
    (hr : ¬ (q : ℤ) ∣ r) {ε : GaussianInt}
    (hc : (q : GaussianInt) ∣ ⟨a, b⟩ - r * ε) :
    χ q * χ (-1) = qres (q : GaussianInt) ε := by
  have hf := isResidueField_phiQ (q := q) hq3
  rw [chi_inert hab hp2 hχ hb hq3 hqp]
  have e : phiQ q (by omega) ⟨a, b⟩ = phiQ q (by omega) (r * ε) := by
    have := (hf.ker _).mp hc
    rwa [map_sub, sub_eq_zero] at this
  rw [hf.qres_congr e, hf.qres_mul, qres_intCast_inert hq3 hr, one_mul]

/-- **Split reduction.** If `q = c² + d²` divides `π - r ε`, `q ∤ r`:
`χ(q) = (ε/λ)₄ (ε/λ̄)₄`, `λ = c + di`. -/
theorem chi_split_congr {q : ℕ} [hq : Fact q.Prime] (hq1 : q % 4 = 1) (hqp : q ≠ p) {c d : ℤ}
    (hcd : c ^ 2 + d ^ 2 = q) {r : ℤ} (hr : ¬ (q : ℤ) ∣ r) {ε : GaussianInt}
    (hc : (q : GaussianInt) ∣ ⟨a, b⟩ - r * ε) :
    χ q = qres ⟨c, d⟩ ε * qres ⟨c, -d⟩ ε := by
  have hq2 : q ≠ 2 := by omega
  have hf := isResidueField_phi hcd hq2
  have hf' := isResidueField_phi (hab_star hcd) hq2
  rw [chi_split hab hp2 hχ hb hq1 hqp hcd]
  have hl : (⟨c, d⟩ : GaussianInt) ∣ (q : GaussianInt) := ⟨star ⟨c, d⟩, (mul_star_eq hcd).symm⟩
  have hl' : (⟨c, -d⟩ : GaussianInt) ∣ (q : GaussianInt) :=
    ⟨⟨c, d⟩, by
      have := mul_star_eq (hab_star hcd)
      rw [← this]; congr 1; ext <;> simp⟩
  have e1 : phi q c d hcd ⟨a, b⟩ = phi q c d hcd (r * ε) := by
    have := (hf.ker _).mp (dvd_trans hl hc)
    rwa [map_sub, sub_eq_zero] at this
  have e2 : phi q c (-d) (hab_star hcd) ⟨a, b⟩ = phi q c (-d) (hab_star hcd) (r * ε) := by
    have := (hf'.ker _).mp (dvd_trans hl' hc)
    rwa [map_sub, sub_eq_zero] at this
  rw [hf.qres_congr e1, hf'.qres_congr e2, hf.qres_mul, hf'.qres_mul]
  have := qres_intCast_split hq2 hcd hr
  linear_combination qres ⟨c, d⟩ ε * qres ⟨c, -d⟩ ε * this

end Congr

end Reciprocity
