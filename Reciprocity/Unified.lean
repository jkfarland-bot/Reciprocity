module

public import Reciprocity.Law
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

@[expose] public section

/-!
# The quartic reciprocity law for primary primes of `ℤ[i]`

A Gaussian integer `π` is primary when `Im π` is even and `Re π + Im π ≡ 1 (mod 4)`. A primary
prime is either `a + bi` of odd prime norm `p`, or `-q` for a rational prime `q ≡ 3 (mod 4)`. For
distinct primary primes `π`, `λ`:
`(λ/π)₄ = (π/λ)₄ (-1)^(((N π - 1)/4)((N λ - 1)/4))`.
-/

noncomputable section

namespace Reciprocity

/-- `π` is primary: `Im π` even and `Re π + Im π ≡ 1 (mod 4)`. -/
def IsPrimary (π : GaussianInt) : Prop := π.im % 2 = 0 ∧ (π.re + π.im) % 4 = 1

theorem norm_eq_sq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem unit_cases {u : GaussianInt} (hu : IsUnit u) : u = 1 ∨ u = -1 ∨ u = gi ∨ u = -gi := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  rw [norm_eq_sq] at h
  have h1 : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have e : u = ⟨u.re, u.im⟩ := rfl
  rcases (by omega : u.re = -1 ∨ u.re = 0 ∨ u.re = 1) with hr | hr | hr <;>
  rcases (by omega : u.im = -1 ∨ u.im = 0 ∨ u.im = 1) with hi | hi | hi <;>
    rw [hr, hi] at h <;> norm_num at h <;> rw [e, hr, hi] <;> decide

/-- Primary associates are equal. -/
theorem primary_assoc {π μ : GaussianInt} (hπ : IsPrimary π) (hμ : IsPrimary μ)
    (h : Associated π μ) : π = μ := by
  obtain ⟨u, hu⟩ := h
  rcases unit_cases u.isUnit with h1 | h1 | h1 | h1 <;> rw [h1] at hu
  · simpa using hu
  · exfalso; rw [← hu] at hμ; obtain ⟨_, h2⟩ := hμ; obtain ⟨_, h3⟩ := hπ; simp at h2; omega
  · exfalso; rw [← hu] at hμ; obtain ⟨h2, _⟩ := hμ; obtain ⟨h3, h4⟩ := hπ
    simp [gi] at h2; omega
  · exfalso; rw [← hu] at hμ; obtain ⟨h2, _⟩ := hμ; obtain ⟨h3, h4⟩ := hπ
    simp [gi] at h2; omega

/-- A prime divides a rational prime. -/
theorem exists_prime_dvd {π : GaussianInt} (hπ : Prime π) :
    ∃ p : ℕ, p.Prime ∧ π ∣ (p : GaussianInt) := by
  have hN : ∀ N : ℕ, N ≠ 0 → π ∣ (N : GaussianInt) → ∃ p : ℕ, p.Prime ∧ π ∣ (p : GaussianInt) := by
    intro N
    induction N using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one => intro _ h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hπ.not_isUnit
    | prime q hq => intro _ h; exact ⟨q, hq, h⟩
    | mul m n ihm ihn =>
      intro h0 h
      rw [Nat.cast_mul] at h
      rcases hπ.dvd_or_dvd h with h | h
      · exact ihm (by rintro rfl; simp at h0) h
      · exact ihn (by rintro rfl; simp at h0) h
  apply hN π.norm.natAbs
  · intro h0
    have : π.norm = 0 := Int.natAbs_eq_zero.mp h0
    exact hπ.ne_zero (GaussianInt.norm_eq_zero.mp this)
  · have e : ((π.norm.natAbs : ℕ) : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← Int.cast_natCast, GaussianInt.abs_natCast_norm]
    rw [e]; exact dvd_mul_right _ _

/-- **Primary primes.** Either of odd prime norm, or `-q` with `q ≡ 3 (mod 4)` prime. -/
theorem primary_prime_cases {π : GaussianInt} (hπ : Prime π) (hp : IsPrimary π) :
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ π.re ^ 2 + π.im ^ 2 = p) ∨
    (∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ π = -(q : GaussianInt)) := by
  obtain ⟨p, hpp, k, hk⟩ := exists_prime_dvd hπ
  have hnorm : π.norm * k.norm = (p : ℤ) ^ 2 := by
    rw [← Zsqrtd.norm_mul, ← hk, Zsqrtd.norm_natCast]; ring
  have hπ0 := Zsqrtd.norm_nonneg (by norm_num) π
  have hk0 := Zsqrtd.norm_nonneg (by norm_num) k
  have hdvd : π.norm.natAbs ∣ p ^ 2 := by
    have : (π.norm.natAbs : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hπ0]; push_cast; exact ⟨_, hnorm.symm⟩
    exact_mod_cast this
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hpp).mp hdvd
  have hN : π.norm = (p : ℤ) ^ i := by
    rw [← Int.natAbs_of_nonneg hπ0, hi']; push_cast; rfl
  interval_cases i
  · exfalso
    have : IsUnit π := (Zsqrtd.norm_eq_one_iff' (by norm_num) π).mp (by simpa using hN)
    exact hπ.not_isUnit this
  · left
    refine ⟨p, hpp, ?_, by rw [← norm_eq_sq, hN, pow_one]⟩
    rintro rfl
    have h2 := hN
    rw [norm_eq_sq] at h2
    obtain ⟨h1, _⟩ := hp
    obtain ⟨t, ht⟩ : ∃ t, π.im = 2 * t := ⟨π.im / 2, by omega⟩
    rcases Int.emod_two_eq_zero_or_one π.re with hr | hr
    · obtain ⟨s, hs⟩ : ∃ s, π.re = 2 * s := ⟨π.re / 2, by omega⟩
      rw [hs, ht] at h2
      have : 4 * (s * s + t * t) = 2 := by push_cast at h2; linarith
      omega
    · obtain ⟨s, hs⟩ : ∃ s, π.re = 2 * s + 1 := ⟨π.re / 2, by omega⟩
      rw [hs, ht] at h2
      have : 4 * (s * s + s + t * t) + 1 = 2 := by push_cast at h2; linarith
      omega
  · right
    have hk1 : k.norm = 1 := by
      have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hpp.pos; positivity
      rw [hN] at hnorm
      exact mul_left_cancel₀ hp0 (by rw [hnorm, mul_one])
    have hku : IsUnit k := (Zsqrtd.norm_eq_one_iff' (by norm_num) k).mp hk1
    have hass : Associated π (p : GaussianInt) := ⟨hku.unit, by rw [hk]; rfl⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hprime : Prime (p : GaussianInt) := hass.prime hπ
    have hp3 := GaussianInt.mod_four_eq_three_of_nat_prime_of_prime p hprime
    refine ⟨p, hpp, hp3, primary_assoc hp ?_ ?_⟩
    · constructor <;> (simp; try omega)
    · exact hass.trans ⟨-1, by simp⟩

theorem isPrimary_star {a b : ℤ} (h : IsPrimary ⟨a, b⟩) : IsPrimary ⟨a, -b⟩ := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp at * <;> omega

theorem norm_neg_natCast (q : ℕ) : (-(q : GaussianInt)).norm.toNat = q ^ 2 := by
  rw [norm_eq_sq]; simp; norm_cast

theorem norm_mk {a b : ℤ} {p : ℕ} (h : a ^ 2 + b ^ 2 = p) : (⟨a, b⟩ : GaussianInt).norm.toNat = p := by
  rw [norm_eq_sq]; simp [h]

theorem inert_exp_even {q : ℕ} (hq3 : q % 4 = 3) : (q ^ 2 - 1) / 4 % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, q = 4 * j + 3 := ⟨q / 4, by omega⟩
  have : (4 * j + 3) ^ 2 = 16 * (j * j) + 24 * j + 9 := by ring
  omega

theorem neg_one_pow_even_right (k : ℕ) {e : ℕ} (he : e % 2 = 0) : (-1 : GaussianInt) ^ (k * e) = 1 :=
  Even.neg_one_pow (Even.mul_left (Nat.even_iff.mpr he) k)

theorem neg_one_pow_even_left (k : ℕ) {e : ℕ} (he : e % 2 = 0) : (-1 : GaussianInt) ^ (e * k) = 1 :=
  Even.neg_one_pow (Even.mul_right (Nat.even_iff.mpr he) k)

/-- Two primes of the same norm `p`: `μ = π` or `μ = π̄`. -/
theorem eq_or_eq_star {a b c d : ℤ} {p : ℕ} (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = p)
    (hμ : Prime (⟨c, d⟩ : GaussianInt)) (pπ : IsPrimary ⟨a, b⟩) (pμ : IsPrimary ⟨c, d⟩) :
    (⟨c, d⟩ : GaussianInt) = ⟨a, b⟩ ∨ (⟨c, d⟩ : GaussianInt) = ⟨a, -b⟩ := by
  have hdvd : (⟨c, d⟩ : GaussianInt) ∣ ⟨a, b⟩ * star ⟨a, b⟩ := by
    rw [mul_star_eq hab, ← mul_star_eq hcd]; exact dvd_mul_right _ _
  have hp0 : (p : ℤ) ≠ 0 := by
    intro h0; rw [h0] at hcd
    have : c = 0 ∧ d = 0 := ⟨by nlinarith, by nlinarith⟩
    apply hμ.ne_zero; ext <;> simp [this.1, this.2]
  have assoc_of : ∀ {x : GaussianInt}, x.norm = p → (⟨c, d⟩ : GaussianInt) ∣ x →
      Associated (⟨c, d⟩ : GaussianInt) x := by
    intro x hx ⟨k, hk⟩
    have h1 : x.norm = (⟨c, d⟩ : GaussianInt).norm * k.norm := by rw [hk, Zsqrtd.norm_mul]
    have h2 : (⟨c, d⟩ : GaussianInt).norm = p := by rw [norm_eq_sq]; exact hcd
    have hn : (p : ℤ) * k.norm = p := by rw [h2, hx] at h1; exact h1.symm
    have hk1 : k.norm = 1 := mul_left_cancel₀ hp0 (by rw [hn, mul_one])
    exact ⟨((Zsqrtd.norm_eq_one_iff' (by norm_num) k).mp hk1).unit, by rw [hk]; rfl⟩
  rcases hμ.dvd_or_dvd hdvd with h | h
  · left
    exact primary_assoc pμ pπ (assoc_of (by rw [norm_eq_sq]; exact hab) h)
  · right
    have hs : star (⟨a, b⟩ : GaussianInt) = ⟨a, -b⟩ := by ext <;> simp
    rw [hs] at h
    exact primary_assoc pμ (isPrimary_star pπ)
      (assoc_of (by rw [norm_eq_sq]; simp; exact hab) h)

/-- **The quartic reciprocity law.** For distinct primary primes `π`, `μ` of `ℤ[i]`:
`(μ/π)₄ = (π/μ)₄ (-1)^(((N π - 1)/4)((N μ - 1)/4))`. -/
theorem qres_reciprocity_main {π μ : GaussianInt} (hπ : Prime π) (hμ : Prime μ) (pπ : IsPrimary π)
    (pμ : IsPrimary μ) (hne : π ≠ μ) :
    qres π μ = qres μ π * (-1) ^ (((π.norm.toNat - 1) / 4) * ((μ.norm.toNat - 1) / 4)) := by
  rcases primary_prime_cases hπ pπ with ⟨p, hp, hp2, hab⟩ | ⟨q, hq, hq3, rfl⟩ <;>
  rcases primary_prime_cases hμ pμ with ⟨p', hp', hp2', hcd⟩ | ⟨q', hq', hq3', rfl⟩
  · obtain ⟨a, b⟩ := π
    obtain ⟨c, d⟩ := μ
    simp only at hab hcd
    have : Fact p.Prime := ⟨hp⟩
    have : Fact p'.Prime := ⟨hp'⟩
    rw [norm_mk hab, norm_mk hcd]
    have hb : 2 ∣ b := by have := pπ.1; simp at this; omega
    have hd : 2 ∣ d := by have := pμ.1; simp at this; omega
    have hpa := pπ.2
    have hpc := pμ.2
    simp only at hpa hpc
    by_cases hpp : p = p'
    · subst hpp
      rcases eq_or_eq_star hab hcd hμ pπ pμ with h | h
      · exact absurd h.symm hne
      · rw [h]
        obtain ⟨χ, hχ⟩ := exists_chi hab hp2
        exact qres_law_conj hab hp2 hχ hb hpa
    · obtain ⟨χ, hχ⟩ := exists_chi hab hp2
      obtain ⟨χ', hχ'⟩ := exists_chi hcd hp2'
      exact qres_law_split hab hcd hp2 hp2' hχ hχ' hb hd hpp hpa hpc
  · obtain ⟨a, b⟩ := π
    simp only at hab
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q'.Prime := ⟨hq'⟩
    have hb : 2 ∣ b := by have := pπ.1; simp at this; omega
    obtain ⟨χ, hχ⟩ := exists_chi hab hp2
    have hqp : q' ≠ p := by have := p_mod_four hab hp2; omega
    rw [norm_neg_natCast, neg_one_pow_even_right _ (inert_exp_even hq3'), mul_one]
    exact qres_law_inert hab hp2 hχ hb hq3' hqp
  · obtain ⟨c, d⟩ := μ
    simp only at hcd
    have : Fact p'.Prime := ⟨hp'⟩
    have : Fact q.Prime := ⟨hq⟩
    have hd : 2 ∣ d := by have := pμ.1; simp at this; omega
    obtain ⟨χ, hχ⟩ := exists_chi hcd hp2'
    have hqp : q ≠ p' := by have := p_mod_four hcd hp2'; omega
    rw [norm_neg_natCast, neg_one_pow_even_left _ (inert_exp_even hq3), mul_one]
    exact (qres_law_inert hcd hp2' hχ hd hq3 hqp).symm
  · have : Fact q.Prime := ⟨hq⟩
    have : Fact q'.Prime := ⟨hq'⟩
    have hqq : q ≠ q' := by rintro rfl; exact hne rfl
    rw [norm_neg_natCast, neg_one_pow_even_left _ (inert_exp_even hq3), mul_one]
    exact qres_law_inert_inert hq3 hq3' hqq

end Reciprocity
