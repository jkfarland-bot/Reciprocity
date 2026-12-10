module

public import Reciprocity.Rational

@[expose] public section

/-!
# Rational quartic reciprocity at an inert prime

For `π = a + bi`, `a² + b² = p` prime, `b` even, and a prime `q ≡ 3 (mod 4)`, `q ≠ p`:
`(q/π)₄ = (π/q)₄ (-1)^((p-1)/4)`, in the form `χ(q) χ(-1) = (π/q)₄`.
-/

noncomputable section

namespace Reciprocity

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

/-- Frobenius on the residue field of an inert prime is conjugation. -/
theorem phiQ_star {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 4 = 3) (d : GaussianInt) :
    phiQ q (by omega) (star d) = phiQ q (by omega) d ^ q := by
  have hq2 : q ≠ 2 := by omega
  have hc : ∀ x : ℤ, ((x : GaloisField q 2)) ^ q = x := fun x => by
    have e : ((x : ℤ) : GaloisField q 2) = algebraMap (ZMod q) (GaloisField q 2) (x : ZMod q) :=
      (map_intCast _ x).symm
    rw [e, ← map_pow, ZMod.pow_card]
  have hι : iotaQ q hq2 ^ q = -iotaQ q hq2 := by
    obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
    have e : q = 2 * (2 * k + 1) + 1 := by omega
    calc iotaQ q hq2 ^ q = iotaQ q hq2 ^ (2 * (2 * k + 1) + 1) := congrArg (iotaQ q hq2 ^ ·) e
      _ = -iotaQ q hq2 := by
        rw [pow_succ, pow_mul, sq, iotaQ_sq, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
          neg_one_mul]
  rw [phiQ_apply, phiQ_apply, add_pow_char, mul_pow, hc, hc, hι, Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring

omit hp in
theorem mul_star_eq (hab : a ^ 2 + b ^ 2 = p) :
    (⟨a, b⟩ : GaussianInt) * star ⟨a, b⟩ = ((p : ℕ) : GaussianInt) := by
  ext
  · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    simp
    linear_combination hab
  · simp [Zsqrtd.im_mul]
    ring

omit hp in
/-- **Conjugation.** `(x̄/λ̄)₄ = conj (x/λ)₄` for `λ = c + di` of prime norm `q ≠ 2`. -/
theorem qres_star {q : ℕ} [Fact q.Prime] {c d : ℤ} (hcd : c ^ 2 + d ^ 2 = q) (hq2 : q ≠ 2)
    (x : GaussianInt) : qres ⟨c, -d⟩ (star x) = star (qres ⟨c, d⟩ x) := by
  have hf := isResidueField_phi hcd hq2
  have hf' := isResidueField_phi (hab_star hcd) hq2
  have hs : ∀ y, phi q c (-d) (hab_star hcd) (star y) = phi q c d hcd y := phi_star hcd
  have hQ : qexp ⟨c, -d⟩ = qexp ⟨c, d⟩ := by rw [qexp_eq' hcd, qexp_eq' (hab_star hcd)]
  by_cases hx : phi q c d hcd x = 0
  · rw [hf.qres_zero hx, hf'.qres_zero (by rw [hs, hx]), star_zero]
  obtain ⟨k, hk⟩ := hf.exists_pow hx
  rw [hf.qres_eq_pow hx hk]
  have hg : star gi = gi ^ 3 := by decide
  rw [star_pow, hg, ← pow_mul]
  apply hf'.qres_eq_pow (by rw [hs]; exact hx)
  rw [hs, hQ, hk, ← hs gi, hg, map_pow, ← pow_mul, mul_comm]

section Inert

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

/-- **Rational quartic reciprocity, inert case.** `χ(q) χ(-1) = (π/q)₄`. -/
theorem chi_inert {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 4 = 3) (hqp : q ≠ p) :
    χ q * χ (-1) = qres (q : GaussianInt) ⟨a, b⟩ := by
  have hq2 : q ≠ 2 := by omega
  have hf := isResidueField_phiQ (q := q) hq3
  set f := phiQ q hq2
  set R := FrobField p q hqp
  set h := frobHom p q hqp hq2
  have hh : ∀ x, h x = algebraMap (GaloisField q 2) R (f x) := fun x => rfl
  have hqp' : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h0).symm
  have key := frob_three hab hp2 hχ h q hb hq3 hqp' (frobChar_isPrimitive p q hqp)
  set u := h ⟨a, b⟩
  have hstar : h (star ⟨a, b⟩) = u ^ q := by
    rw [hh, phiQ_star hq3, map_pow]
    rfl
  have hpR : (p : R) = u * u ^ q := by
    rw [← hstar, ← map_mul, mul_star_eq hab, map_natCast]
  have hp0 : (p : R) ≠ 0 := p_ne_zero_R (R := R) q hqp'
  have hu : u ≠ 0 := fun h0 => hp0 (by rw [hpR, h0, zero_mul])
  -- the exponent of the symbol
  have hcard := hf.card_four
  rw [card_galoisField_two] at hcard
  obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  have hsq : q ^ 2 = 16 * (k * k) + 24 * k + 9 := by rw [hk]; ring
  have hQ : qexp (q : GaussianInt) = 4 * (k * k) + 6 * k + 2 := by omega
  have hsym : h (qres (q : GaussianInt) ⟨a, b⟩) = u ^ qexp (q : GaussianInt) := by
    rw [hh, hf.map_qres, map_pow]
    rfl
  have e1 : (u ^ 2 * (u * u ^ q)) ^ ((q + 1) / 4) = u ^ qexp (q : GaussianInt) * (u * u ^ q) := by
    rw [← pow_succ', ← pow_add, ← pow_mul, ← pow_add, hQ]
    congr 1
    rw [show (q + 1) / 4 = k + 1 by omega, hk]
    ring
  rw [hpR, e1, ← hsym] at key
  have hne : u * u ^ q ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hu)
  have key' := mul_right_cancel₀ hne key
  -- both sides are powers of `i`
  have h2 : (2 : R) ≠ 0 := two_ne_zero_R (R := R) q hq2
  obtain ⟨m, hm⟩ := chi_eq_pow hab hp2 hχ hqp'
  have hc : χ q * χ (-1) = gi ^ (m + 2 * ((p - 1) / 4)) := by
    rw [hm, chi_neg_one hab hp2 hχ, pow_add, pow_mul, pow_two, gi_mul_gi]
  have hfu : f ⟨a, b⟩ ≠ 0 := fun h0 => hu (by
    change algebraMap (GaloisField q 2) R (f ⟨a, b⟩) = 0
    rw [h0, map_zero])
  obtain ⟨j, hj⟩ := hf.exists_pow hfu
  have hs : qres (q : GaussianInt) ⟨a, b⟩ = gi ^ j := hf.qres_eq_pow hfu hj
  rw [hc, hs]
  apply gi_pow_inj h h2
  rw [← map_pow, ← map_pow, ← hc, ← hs, key']

end Inert

section Split

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

/-- **Rational quartic reciprocity, split case.** For `q = c² + d² ≡ 1 (mod 4)` prime, `q ≠ p`:
`χ(q) = (π/λ)₄ (π/λ̄)₄` with `λ = c + di`. -/
theorem chi_split {q : ℕ} [hq : Fact q.Prime] (hq1 : q % 4 = 1) (hqp : q ≠ p) {c d : ℤ}
    (hcd : c ^ 2 + d ^ 2 = q) :
    χ q = qres ⟨c, d⟩ ⟨a, b⟩ * qres ⟨c, -d⟩ ⟨a, b⟩ := by
  have hq2 : q ≠ 2 := by omega
  have hf := isResidueField_phi hcd hq2
  set f := phi q c d hcd
  set R := FrobField p q hqp
  set h : GaussianInt →+* R := (ZMod.castHom (dvd_refl q) R).comp f
  have hh : ∀ x, h x = ZMod.castHom (dvd_refl q) R (f x) := fun x => rfl
  have hqp' : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h0).symm
  have key := frob_one hab hp2 hχ h q hb hq1 hqp' (frobChar_isPrimitive p q hqp)
  set π : GaussianInt := ⟨a, b⟩
  have hpR : (p : R) = h π * h (star π) := by
    rw [← map_mul, mul_star_eq hab, map_natCast]
  have hp0 : (p : R) ≠ 0 := p_ne_zero_R (R := R) q hqp'
  have hu : f π ≠ 0 := fun h0 => hp0 (by rw [hpR, hh π, h0, map_zero, zero_mul])
  have hv : f (star π) ≠ 0 := fun h0 => hp0 (by rw [hpR, hh (star π), h0, map_zero, mul_zero])
  have hQ := qexp_eq' hcd
  have hsym : ∀ x, h (qres ⟨c, d⟩ x) = h x ^ ((q - 1) / 4) := fun x => by
    rw [hh, hf.map_qres, map_pow, hQ]
    rfl
  rw [hpR, show h π ^ 2 * (h π * h (star π)) = (h π) ^ 3 * h (star π) by ring, mul_pow,
    ← pow_mul, mul_comm 3, pow_mul, ← hsym, ← hsym, ← map_pow, ← map_mul] at key
  -- powers of `i`
  have h2 : (2 : R) ≠ 0 := two_ne_zero_R (R := R) q hq2
  obtain ⟨k, hk⟩ := hf.exists_pow hu
  obtain ⟨j, hj⟩ := hf.exists_pow hv
  have e1 : qres ⟨c, d⟩ π = gi ^ k := hf.qres_eq_pow hu hk
  have e2 : qres ⟨c, d⟩ (star π) = gi ^ j := hf.qres_eq_pow hv hj
  obtain ⟨m, hm⟩ := chi_eq_pow hab hp2 hχ hqp'
  have hg : star gi = gi ^ 3 := by decide
  have hs : star (χ q) = gi ^ (3 * m) := by rw [hm, star_pow, hg, ← pow_mul, mul_comm]
  have e3 : star (χ q) = qres ⟨c, d⟩ π ^ 3 * qres ⟨c, d⟩ (star π) := by
    rw [hs, e1, e2, ← pow_mul, ← pow_add]
    apply gi_pow_inj h h2
    rw [← map_pow, ← map_pow, ← hs, ← key, e1, e2, ← pow_mul, ← pow_add]
  have e4 : qres ⟨c, -d⟩ π = star (qres ⟨c, d⟩ (star π)) := by
    rw [← qres_star hcd hq2, star_star]
  have hX : star (qres ⟨c, d⟩ π ^ 3) = qres ⟨c, d⟩ π := by
    rw [e1, ← pow_mul, star_pow, hg, ← pow_mul, show 3 * (k * 3) = k + 8 * k by ring, pow_add,
      pow_mul, show gi ^ 8 = 1 by decide, one_pow, mul_one]
  rw [e4, ← star_star (χ q), e3, star_mul, hX, mul_comm]

end Split

end Reciprocity
