module

public import Reciprocity.Frobenius

@[expose] public section

/-!
# The quartic character at the prime factors of `a`

For `π = a + bi` with `a² + b² = p` prime, `b` even, `χ` induced by `(·/π)₄`, and an odd prime `q`
dividing `a`: in a field of characteristic `q` containing `i` and the `p`-th roots of unity,
`h(π) = h(b) h(i)` and `p = h(b)²`, so the Frobenius identities give

* `χ(q) = (-1)^((q-1)/4)` for `q ≡ 1 (mod 4)`;
* `χ(q) χ(-1) = (-1)^((q+1)/4)` for `q ≡ 3 (mod 4)`.
-/

noncomputable section

namespace Reciprocity

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

/-- The field used for the Frobenius argument in characteristic `q`. -/
abbrev FrobField (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :=
  CyclotomicField (AddChar.FiniteField.primitiveChar (ZMod p) (GaloisField q 2)
    (by rw [ringChar_galoisField, ZMod.ringChar_zmod_n]; exact hqp)).n (GaloisField q 2)

instance instCharPFrobField (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :
    CharP (FrobField p q hqp) q :=
  (Algebra.charP_iff (GaloisField q 2) (FrobField p q hqp) q).mp inferInstance

/-- The primitive additive character of `ZMod p` with values in `FrobField p q`. -/
def frobChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :
    AddChar (ZMod p) (FrobField p q hqp) :=
  (AddChar.FiniteField.primitiveChar (ZMod p) (GaloisField q 2)
    (by rw [ringChar_galoisField, ZMod.ringChar_zmod_n]; exact hqp)).char

theorem frobChar_isPrimitive (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :
    (frobChar p q hqp).IsPrimitive :=
  (AddChar.FiniteField.primitiveChar (ZMod p) (GaloisField q 2)
    (by rw [ringChar_galoisField, ZMod.ringChar_zmod_n]; exact hqp)).prim

/-- `ℤ[i] → FrobField p q`, through `GaloisField q 2`. -/
def frobHom (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) (hq2 : q ≠ 2) :
    GaussianInt →+* FrobField p q hqp :=
  (algebraMap (GaloisField q 2) (FrobField p q hqp)).comp (phiQ q hq2)

theorem q_ne_p_of_dvd (hab : a ^ 2 + b ^ 2 = p) {q : ℕ} [hq : Fact q.Prime] (hqa : (q : ℤ) ∣ a) :
    q ≠ p := by
  intro hqp
  subst hqp
  have hqb : (q : ℤ) ∣ b ^ 2 := by
    have : b ^ 2 = q - a ^ 2 := by linear_combination hab
    rw [this]
    exact dvd_sub dvd_rfl (dvd_pow hqa two_ne_zero)
  have hqb' : (q : ℤ) ∣ b := Int.Prime.dvd_pow' hq.out hqb
  obtain ⟨a', rfl⟩ := hqa
  obtain ⟨b', rfl⟩ := hqb'
  have : (q : ℤ) * (q * (a' ^ 2 + b' ^ 2)) = q * 1 := by linear_combination hab
  have h1 : (q : ℤ) * (a' ^ 2 + b' ^ 2) = 1 := mul_left_cancel₀ (by exact_mod_cast hq.out.ne_zero) this
  have : (q : ℤ) ∣ 1 := ⟨_, h1.symm⟩
  have := Int.le_of_dvd one_pos this
  have := hq.out.two_le
  omega

theorem not_dvd_b (hab : a ^ 2 + b ^ 2 = p) {q : ℕ} [hq : Fact q.Prime] (hqa : (q : ℤ) ∣ a) :
    ¬ (q : ℤ) ∣ b := by
  intro hqb
  have : (q : ℤ) ∣ p := by rw [← hab]; exact dvd_add (dvd_pow hqa two_ne_zero) (dvd_pow hqb two_ne_zero)
  have h' : q ∣ p := by exact_mod_cast this
  exact q_ne_p_of_dvd hab hqa ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h')

omit hp in
/-- In characteristic `q ∣ a`: `h(π)² p = -h(b)⁴`. -/
theorem frob_value (hab : a ^ 2 + b ^ 2 = p) {q : ℕ} {R : Type*} [Field R] [CharP R q]
    (h : GaussianInt →+* R) (hi : h gi * h gi = -1) (hqa : (q : ℤ) ∣ a) :
    h ⟨a, b⟩ ^ 2 * p = -(h b) ^ 4 := by
  have ha : (a : R) = 0 := (CharP.intCast_eq_zero_iff R q a).mpr hqa
  have hπ : h ⟨a, b⟩ = h b * h gi := by
    rw [show (⟨a, b⟩ : GaussianInt) = a + b * gi by ext <;> simp [gi], map_add, map_mul,
      map_intCast, map_intCast, ha, zero_add]
  have hpR : (p : R) = (b : R) ^ 2 := by
    have : ((p : ℤ) : R) = ((a ^ 2 + b ^ 2 : ℤ) : R) := by rw [hab]
    push_cast at this
    rw [this, ha]; ring
  rw [hπ, hpR, map_intCast]
  linear_combination (b : R) ^ 4 * hi

omit hp in
theorem p_cast_eq (hab : a ^ 2 + b ^ 2 = p) {q : ℕ} {R : Type*} [Field R] [CharP R q]
    (hqa : (q : ℤ) ∣ a) : (p : R) = (b : R) ^ 2 := by
  have ha : (a : R) = 0 := (CharP.intCast_eq_zero_iff R q a).mpr hqa
  have : ((p : ℤ) : R) = ((a ^ 2 + b ^ 2 : ℤ) : R) := by rw [hab]
  push_cast at this
  rw [this, ha]; ring

omit hp in
theorem cast_pow_sub_one {q : ℕ} [hq : Fact q.Prime] {R : Type*} [Field R] [CharP R q] {b : ℤ}
    (hqb : ¬ (q : ℤ) ∣ b) : (b : R) ^ (q - 1) = 1 := by
  have hb0 : (b : ZMod q) ≠ 0 := fun h0 => hqb ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp h0)
  have := ZMod.pow_card_sub_one_eq_one hb0
  have h2 := congrArg (ZMod.castHom (dvd_refl q) R) this
  rwa [map_pow, map_intCast, map_one] at h2

theorem natCast_ne_zero_of_dvd (hab : a ^ 2 + b ^ 2 = p) {q : ℕ} [hq : Fact q.Prime]
    (hqa : (q : ℤ) ∣ a) : (q : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact q_ne_p_of_dvd hab hqa ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h0).symm

section AtFactors

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

/-- **`χ(q)` for a prime `q ≡ 1 (mod 4)` dividing `a`.** -/
theorem chi_prime_one {q : ℕ} [hq : Fact q.Prime] (hq1 : q % 4 = 1) (hqa : (q : ℤ) ∣ a) :
    χ q = (-1) ^ ((q - 1) / 4) := by
  have hqp := q_ne_p_of_dvd hab hqa
  have hq2 : q ≠ 2 := by omega
  set R := FrobField p q hqp
  set h := frobHom p q hqp hq2
  have hi : h gi * h gi = -1 := map_gi_sq h
  have hqp' : (q : ZMod p) ≠ 0 := natCast_ne_zero_of_dvd hab hqa
  have key := frob_one hab hp2 hχ h q hb hq1 hqp' (frobChar_isPrimitive p q hqp)
  rw [frob_value hab h hi hqa, neg_pow, ← pow_mul,
    show 4 * ((q - 1) / 4) = q - 1 by omega, map_intCast, cast_pow_sub_one (not_dvd_b hab hqa),
    mul_one] at key
  have h2 : (2 : R) ≠ 0 := two_ne_zero_R (R := R) q hq2
  have hq0 : (q : ZMod p) ≠ 0 := hqp'
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ hq0
  have hstar : star (χ q) = gi ^ (3 * k) := by
    rw [hk, star_pow, pow_mul]; congr 1
  have hm : ((-1 : GaussianInt)) ^ ((q - 1) / 4) = gi ^ (2 * ((q - 1) / 4)) := by
    rw [pow_mul, pow_two, gi_mul_gi]
  have e : gi ^ (3 * k) = gi ^ (2 * ((q - 1) / 4)) := by
    apply gi_pow_inj h h2
    rw [← map_pow, ← map_pow, ← hstar, ← hm, ← key, map_pow, map_neg, map_one]
  have hs2 : star (χ q) = (-1) ^ ((q - 1) / 4) := by rw [hstar, e, ← hm]
  rw [← star_star (χ q), hs2, star_pow, star_neg, star_one]

/-- **`χ(q) χ(-1)` for a prime `q ≡ 3 (mod 4)` dividing `a`.** -/
theorem chi_prime_three {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 4 = 3) (hqa : (q : ℤ) ∣ a) :
    χ q * χ (-1) = (-1) ^ ((q + 1) / 4) := by
  have hqp := q_ne_p_of_dvd hab hqa
  have hq2 : q ≠ 2 := by omega
  set R := FrobField p q hqp
  set h := frobHom p q hqp hq2
  have hi : h gi * h gi = -1 := map_gi_sq h
  have hqp' : (q : ZMod p) ≠ 0 := natCast_ne_zero_of_dvd hab hqa
  have key := frob_three hab hp2 hχ h q hb hq3 hqp' (frobChar_isPrimitive p q hqp)
  have hb1 : (b : R) ^ (q - 1) = 1 := cast_pow_sub_one (not_dvd_b hab hqa)
  have hbne : (b : R) ^ 2 ≠ 0 := by
    intro h0
    have : (b : R) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h0
    rw [this, zero_pow (by omega)] at hb1
    exact zero_ne_one hb1
  rw [frob_value hab h hi hqa, neg_pow, ← pow_mul, map_intCast, p_cast_eq hab (q := q) hqa,
    show 4 * ((q + 1) / 4) = 2 + (q - 1) by omega, pow_add, hb1, mul_one] at key
  have key' : ((-1 : R)) ^ ((q + 1) / 4) = h (χ q * χ (-1)) :=
    mul_right_cancel₀ hbne key
  have h2 : (2 : R) ≠ 0 := two_ne_zero_R (R := R) q hq2
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ hqp'
  have hc : χ q * χ (-1) = gi ^ (k + 2 * ((p - 1) / 4)) := by
    rw [hk, chi_neg_one hab hp2 hχ, pow_add, pow_mul, pow_two, gi_mul_gi]
  have hm : ((-1 : GaussianInt)) ^ ((q + 1) / 4) = gi ^ (2 * ((q + 1) / 4)) := by
    rw [pow_mul, pow_two, gi_mul_gi]
  rw [hc, hm]
  apply gi_pow_inj h h2
  rw [← map_pow, ← hc, ← key', ← map_pow, ← hm, map_pow, map_neg, map_one]

end AtFactors

end Reciprocity
