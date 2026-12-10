module

public import Reciprocity.Supplement
public import Reciprocity.LawArith

@[expose] public section

/-!
# Quartic reciprocity for two primes of degree one

For `π = a + bi` and `λ = c + di` primary, of distinct odd prime norms `p` and `q`:
`(λ/π)₄ = (π/λ)₄ (-1)^(((p-1)/4)((q-1)/4))`.

Modulo `π`, `a λ ≡ m = ac + bd`; modulo `λ`, `c π ≡ m`. So the law compares `χ_π(m)` with
`χ_λ(m)`. At a prime `q₀ ∣ m`, `π λ̄ = m + n i` gives `π ≡ r i λ (mod q₀)`, and the reductions of
`Congr.lean` with the rational laws for `λ` give `χ_π(±q₀) conj χ_λ(±q₀) = (-1)^((±q₀-1)/4)` at the
primary sign.
-/

noncomputable section

namespace Reciprocity

/-- `(i/q)₄ = i^Q` modulo an inert `q`. -/
theorem qres_gi_inert {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3) :
    qres (q : GaussianInt) gi = gi ^ qexp (q : GaussianInt) :=
  (isResidueField_phiQ (q := q) hq3).qres_eq_pow (map_gi_ne_zero _) rfl

theorem norm_identity (a b c d : ℤ) :
    (a * c + b * d) ^ 2 + (b * c - a * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

theorem not_dvd_m {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {a b c d : ℤ}
    (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = q) (hpq : p ≠ q) :
    ¬ (p : ℤ) ∣ a * c + b * d := by
  intro hm
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hn2 : (p : ℤ) ∣ (b * c - a * d) ^ 2 := by
    have e := norm_identity a b c d
    rw [hab, hcd] at e
    have : (b * c - a * d) ^ 2 = p * q - (a * c + b * d) ^ 2 := by linear_combination e
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) (dvd_pow hm two_ne_zero)
  have hn := hpi.dvd_of_dvd_pow hn2
  have h2 : (p : ℤ) * p ∣ (p : ℤ) * q := by
    have e := norm_identity a b c d
    rw [hab, hcd] at e
    rw [← e]
    obtain ⟨x, hx⟩ := hm
    obtain ⟨y, hy⟩ := hn
    exact ⟨x ^ 2 + y ^ 2, by rw [hx, hy]; ring⟩
  have h3 : (p : ℤ) ∣ q := (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).mp h2
  have h4 : p ∣ q := by exact_mod_cast h3
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h4)

/-- `χ_π(a) (λ/π)₄ = χ_π(ac + bd)`. -/
theorem chi_a_mul_qres {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p)
    (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt} (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n)
    (c d : ℤ) : χ a * qres ⟨a, b⟩ ⟨c, d⟩ = χ (a * c + b * d) := by
  have hf := isResidueField_phi hab hp2
  have e : qres ⟨a, b⟩ ((a : GaussianInt) * ⟨c, d⟩) = qres ⟨a, b⟩ ((a * c + b * d : ℤ) : GaussianInt) := by
    apply hf.qres_congr
    have hd : (⟨a, b⟩ : GaussianInt) ∣ (a : GaussianInt) * ⟨c, d⟩ - ((a * c + b * d : ℤ) : GaussianInt) :=
      ⟨⟨0, d⟩, by ext <;> simp⟩
    have := (hf.ker _).mp hd
    rwa [map_sub, sub_eq_zero] at this
  rw [hf.qres_mul, ← hχ, ← hχ] at e
  simpa using e

section TwoPrimes

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {a b c d : ℤ}
  (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
  {χ : MulChar (ZMod p) GaussianInt} (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n)
  {χ' : MulChar (ZMod q) GaussianInt} (hχ' : ∀ n : ℤ, χ' n = qres ⟨c, d⟩ n)
  (hb : 2 ∣ b) (hd : 2 ∣ d) (hpq : p ≠ q)
include hab hcd hp2 hq2 hχ hχ' hb hd hpq

/-- At a primary prime divisor `x = ±q₀` of `m = ac + bd`: `χ_π(x) conj χ_λ(x) = (-1)^((x-1)/4)`. -/
theorem F_prime (q₀ : ℕ) (hq₀ : q₀.Prime) (hm : (q₀ : ℤ) ∣ a * c + b * d) (x : ℤ)
    (hx : x = q₀ ∨ x = -q₀) (hx1 : x % 4 = 1) :
    χ x * star (χ' x) = ipow (2 * ((x - 1) / 4)) := by
  have : Fact q₀.Prime := ⟨hq₀⟩
  have hpi : Prime (q₀ : ℤ) := Nat.prime_iff_prime_int.mp hq₀
  have hq₀p : q₀ ≠ p := fun h => not_dvd_m hab hcd hpq (h ▸ hm)
  have hq₀q : q₀ ≠ q := fun h => not_dvd_m hcd hab (Ne.symm hpq)
    (by rw [show c * a + d * b = a * c + b * d by ring]; exact h ▸ hm)
  set m := a * c + b * d with hm_def
  set n := b * c - a * d with hn_def
  -- an inverse of `q` modulo `q₀`
  have hqz : (q : ZMod q₀) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hq₀q ((Nat.prime_dvd_prime_iff_eq hq₀ hq.out).mp h0)
  set s : ℤ := (((q : ZMod q₀)⁻¹).val : ℤ)
  have hs : (q₀ : ℤ) ∣ 1 - s * q := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [s]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hqz, sub_self]
  have hsn : ¬ (q₀ : ℤ) ∣ s := fun h => by
    have h1 : (q₀ : ℤ) ∣ 1 := by
      have := dvd_add hs (dvd_mul_of_dvd_left h (q : ℤ)); rwa [sub_add_cancel] at this
    exact hpi.not_dvd_one h1
  have hnn : ¬ (q₀ : ℤ) ∣ n := fun h => by
    have hpq' : (q₀ : ℤ) ∣ (p : ℤ) * q := by
      have e := norm_identity a b c d
      rw [hab, hcd] at e
      rw [← e]; exact dvd_add (dvd_pow hm two_ne_zero) (dvd_pow h two_ne_zero)
    rcases hpi.dvd_or_dvd hpq' with h1 | h1
    · have : q₀ ∣ p := by exact_mod_cast h1
      exact hq₀p ((Nat.prime_dvd_prime_iff_eq hq₀ hp.out).mp this)
    · have : q₀ ∣ q := by exact_mod_cast h1
      exact hq₀q ((Nat.prime_dvd_prime_iff_eq hq₀ hq.out).mp this)
  have hr : ¬ (q₀ : ℤ) ∣ s * n := fun h => (hpi.dvd_or_dvd h).elim hsn hnn
  have hc : (q₀ : GaussianInt) ∣ ⟨a, b⟩ - (s * n : ℤ) * (gi * ⟨c, d⟩) := by
    have e : (⟨a, b⟩ : GaussianInt) - (s * n : ℤ) * (gi * ⟨c, d⟩) =
        ⟨a, b⟩ * ((1 - s * q : ℤ) : GaussianInt) + (s : GaussianInt) * (m : GaussianInt) * ⟨c, d⟩ := by
      ext <;> simp [gi, m, n]
      · linear_combination (-s * a) * hcd
      · linear_combination (-s * b) * hcd
    rw [e]
    have c1 : (q₀ : GaussianInt) ∣ ((1 - s * q : ℤ) : GaussianInt) := by
      have := (Int.castRingHom GaussianInt).map_dvd hs; simpa using this
    have c2 : (q₀ : GaussianInt) ∣ (m : GaussianInt) := by
      have := (Int.castRingHom GaussianInt).map_dvd hm; simpa using this
    exact dvd_add (dvd_mul_of_dvd_right c1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right c2 _) _)
  have hq0' : (q₀ : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hq₀q ((Nat.prime_dvd_prime_iff_eq hq.out hq₀).mp h0).symm
  have hm1 : ((-1 : ℤ) : ZMod q) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
  rcases hx with rfl | rfl
  · -- split
    have hq1 : q₀ % 4 = 1 := by omega
    obtain ⟨e, f, hef⟩ := Nat.Prime.sq_add_sq (p := q₀) (by omega)
    have hef' : (e : ℤ) ^ 2 + (f : ℤ) ^ 2 = q₀ := by exact_mod_cast hef
    have hq02 : q₀ ≠ 2 := by omega
    have hf1 := isResidueField_phi hef' hq02
    have hf2 := isResidueField_phi (hab_star hef') hq02
    rw [Int.cast_natCast, Int.cast_natCast,
      chi_split_congr hab hp2 hχ hb hq1 hq₀p hef' hr hc, hf1.qres_mul, hf2.qres_mul,
      qres_gi_pi hef' hq02, qres_gi_pi (hab_star hef') hq02,
      show qres ⟨e, f⟩ ⟨c, d⟩ = qres ⟨(e : ℤ), (f : ℤ)⟩ ⟨c, d⟩ from rfl,
      show gi ^ ((q₀ - 1) / 4) * qres ⟨e, f⟩ ⟨c, d⟩ * (gi ^ ((q₀ - 1) / 4) * qres ⟨e, -f⟩ ⟨c, d⟩) =
        gi ^ ((q₀ - 1) / 4) * gi ^ ((q₀ - 1) / 4) * (qres ⟨e, f⟩ ⟨c, d⟩ * qres ⟨e, -f⟩ ⟨c, d⟩) by ring,
      ← chi_split hcd hq2 hχ' hd hq1 hq₀q hef', mul_assoc,
      chi_mul_star hcd hq2 hχ' hq0', mul_one, ← pow_add, ← ipow_natCast]
    apply ipow_congr; push_cast; omega
  · -- inert
    have hq3 : q₀ % 4 = 3 := by omega
    have hf0 := isResidueField_phiQ (q := q₀) hq3
    have hcard := hf0.card_four
    rw [card_galoisField_two] at hcard
    rw [chi_neg_cast, chi_neg_cast, mul_comm (χ (-1)),
      chi_inert_congr hab hp2 hχ hb hq3 hq₀p hr hc, hf0.qres_mul,
      ← chi_inert hcd hq2 hχ' hd hq3 hq₀q, star_mul, qres_gi_inert hq3,
      show gi ^ qexp (q₀ : GaussianInt) * (χ' q₀ * χ' (-1)) * (star (χ' ↑q₀) * star (χ' (-1))) =
        gi ^ qexp (q₀ : GaussianInt) * (χ' q₀ * star (χ' q₀)) * (χ' (-1) * star (χ' (-1))) by ring,
      chi_mul_star hcd hq2 hχ' hq0']
    have := chi_mul_star hcd hq2 hχ' hm1
    push_cast at this
    rw [this, mul_one, mul_one, ← ipow_natCast]
    apply ipow_congr
    obtain ⟨k, hk⟩ : ∃ k, q₀ = 4 * k + 3 := ⟨q₀ / 4, by omega⟩
    have hsq : q₀ ^ 2 = 16 * (k * k) + 24 * k + 9 := by rw [hk]; ring
    omega

omit hab hcd hp2 hq2 hχ hχ' hb hd hpq in
theorem Q_cast_eq {p : ℕ} {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp4 : p % 4 = 1) :
    4 * (((p - 1) / 4 : ℕ) : ℤ) = a ^ 2 + b ^ 2 - 1 := by
  rw [hab]; omega

/-- **Quartic reciprocity for two primes of degree one.** -/
theorem qres_law_split (hpa : (a + b) % 4 = 1) (hpc : (c + d) % 4 = 1) :
    qres ⟨a, b⟩ ⟨c, d⟩ = qres ⟨c, d⟩ ⟨a, b⟩ * (-1) ^ (((p - 1) / 4) * ((q - 1) / 4)) := by
  have hao := a_odd hab hp2 hb
  have hco := a_odd hcd hq2 hd
  set m := a * c + b * d with hm
  have hA : χ a * qres ⟨a, b⟩ ⟨c, d⟩ = χ ((m : ℤ) : ZMod p) := by
    rw [chi_a_mul_qres hab hp2 hχ c d]; simp [m]
  have hC : χ' c * qres ⟨c, d⟩ ⟨a, b⟩ = χ' ((m : ℤ) : ZMod q) := by
    rw [chi_a_mul_qres hcd hq2 hχ' a b]; simp [m]; ring_nf
  obtain ⟨Ka, hKa, hKa1, hKa3⟩ := chi_a_ipow hab hp2 hχ hb
  obtain ⟨Kc, hKc, hKc1, hKc3⟩ := chi_a_ipow hcd hq2 hχ' hd
  set A := qres ⟨a, b⟩ ⟨c, d⟩
  set C := qres ⟨c, d⟩ ⟨a, b⟩
  have hA' : A = χ m * ipow (-Ka) := by
    rw [← star_ipow, ← hKa, ← hA, mul_comm (χ a), mul_assoc, chi_mul_star hab hp2 hχ, mul_one]
    intro h0
    have h1 := ipow_mul_star Ka
    rw [← hKa, h0, MulChar.map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hmq : (m : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact not_dvd_m hcd hab (Ne.symm hpq) (by rw [show c * a + d * b = m by rw [hm]; ring]; exact h0)
  have hC' : C = χ' m * ipow (-Kc) := by
    rw [← star_ipow, ← hKc, ← hC, mul_comm (χ' c), mul_assoc, chi_mul_star hcd hq2 hχ', mul_one]
    intro h0
    have h1 := ipow_mul_star Kc
    rw [← hKc, h0, MulChar.map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hCC : C * star C = 1 := by
    rw [hC', star_mul, show χ' m * ipow (-Kc) * (star (ipow (-Kc)) * star (χ' m)) =
      (χ' m * star (χ' m)) * (ipow (-Kc) * star (ipow (-Kc))) by ring,
      chi_mul_star hcd hq2 hχ' hmq, ipow_mul_star, mul_one]
  -- the multiplicative function `F`
  set F : ℤ → GaussianInt := fun x => χ x * star (χ' x)
  have hF1 : F 1 = 1 := by simp [F]
  have hFmul : ∀ y z, F (y * z) = F y * F z := fun y z => by
    simp only [F, Int.cast_mul, map_mul, star_mul]; ring
  have hm0 : m ≠ 0 := by
    intro h0; have := not_dvd_m hab hcd hpq; rw [← hm, h0] at this; exact this (dvd_zero _)
  have hFm : ∀ x, x ∣ m → x % 4 = 1 → F x = ipow (2 * ((x - 1) / 4)) :=
    primary_divisor F hF1 hFmul (fun x => 2 * ((x - 1) / 4)) hm0
      (fun y z hy hz => by rw [div4_mul hy hz]; omega) (by norm_num)
      (fun q₀ hq₀ hqm x hx hx1 => F_prime hab hcd hp2 hq2 hχ hχ' hb hd hpq q₀ hq₀ hqm x hx hx1)
  set Q : ℤ := (((p - 1) / 4 : ℕ) : ℤ)
  set Q' : ℤ := (((q - 1) / 4 : ℕ) : ℤ)
  have hQ := Q_cast_eq hab (p_mod_four hab hp2)
  have hQ' := Q_cast_eq hcd (p_mod_four hcd hq2)
  have hFneg : F (-1) = ipow (2 * Q - 2 * Q') := by
    simp only [F]
    have e1 := chi_neg_one hab hp2 hχ
    have e2 := chi_neg_one hcd hq2 hχ'
    push_cast
    rw [e1, e2, neg_one_pow_eq_ipow, neg_one_pow_eq_ipow, star_ipow, ← ipow_add]
    apply ipow_congr; simp only [Q, Q']; ring_nf
  have hmodd : m % 2 = 1 := by
    have h1 : (a * c) % 2 = 1 := by rw [Int.mul_emod]; rw [hao, show c % 2 = 1 by omega]; norm_num
    have h2 : (b * d) % 2 = 0 := by rw [Int.mul_emod]; rw [show b % 2 = 0 by omega]; norm_num
    omega
  have hF : F m = ipow ((if m % 4 = 1 then 0 else 2 * Q - 2 * Q') +
      2 * (((if m % 4 = 1 then m else -m) - 1) / 4)) := by
    by_cases h4 : m % 4 = 1
    · simp only [h4, ite_true, zero_add]; exact hFm m dvd_rfl h4
    · simp only [h4, ite_false]
      rw [ipow_add, ← hFneg, ← hFm (-m) (neg_dvd.mpr dvd_rfl) (by omega), ← hFmul]
      congr 1; ring
  have key : A * star C = (-1) ^ (((p - 1) / 4) * ((q - 1) / 4)) := by
    rw [hA', hC', star_mul, star_ipow, neg_neg,
      show χ m * ipow (-Ka) * (ipow Kc * star (χ' m)) = F m * (ipow Kc * ipow (-Ka)) by
        simp only [F]; ring,
      hF, ← ipow_add, ← ipow_add, neg_one_pow_eq_ipow]
    apply ipow_congr
    have := law_arith a b c d Q Q' Ka Kc hao (by omega) hco (by omega) hpa hpc hQ hQ' hKa1 hKa3
      hKc1 hKc3 m hm
    have e : (2 : ℤ) * (((p - 1) / 4 * ((q - 1) / 4) : ℕ) : ℤ) = 2 * Q * Q' := by
      simp only [Q, Q']; push_cast; ring
    rw [e, ← this]; congr 1
  calc A = A * (star C * C) := by rw [mul_comm (star C), hCC, mul_one]
    _ = (A * star C) * C := by ring
    _ = C * (-1) ^ (((p - 1) / 4) * ((q - 1) / 4)) := by rw [key, mul_comm]

end TwoPrimes

end Reciprocity

namespace Reciprocity

/-- The symbol depends on the modulus only up to sign. -/
theorem qres_neg_left (c d : GaussianInt) : qres (-c) d = qres c d := by
  have hq : qexp (-c) = qexp c := by simp [qexp, Zsqrtd.norm_neg]
  classical
  simp only [qres, neg_dvd, hq]

section Conj

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
  (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) (hb : 2 ∣ b)
include hab hp2 hχ hb

/-- **The law for a prime and its conjugate.** -/
theorem qres_law_conj (hpa : (a + b) % 4 = 1) :
    qres ⟨a, b⟩ ⟨a, -b⟩ = qres ⟨a, -b⟩ ⟨a, b⟩ * (-1) ^ (((p - 1) / 4) * ((p - 1) / 4)) := by
  have hf := isResidueField_phi hab hp2
  have hao := a_odd hab hp2 hb
  have hX : qres ⟨a, b⟩ ⟨a, -b⟩ = qres ⟨a, b⟩ 2 * χ a := by
    rw [hχ, ← hf.qres_mul]
    apply hf.qres_congr
    have hd : (⟨a, b⟩ : GaussianInt) ∣ ⟨a, -b⟩ - 2 * (a : GaussianInt) := ⟨-1, by ext <;> (simp; try ring)⟩
    have := (hf.ker _).mp hd
    rwa [map_sub, sub_eq_zero] at this
  have hs : qres ⟨a, -b⟩ ⟨a, b⟩ = star (qres ⟨a, b⟩ ⟨a, -b⟩) := by
    rw [← qres_star hab hp2]; congr 1; ext <;> simp
  obtain ⟨Ka, hKa, hKa1, hKa3⟩ := chi_a_ipow hab hp2 hχ hb
  rw [hs, hX, qres_two_chi hab hp2 hχ hb hpa, hKa, ← ipow_add, star_ipow, neg_one_pow_eq_ipow,
    ← ipow_add]
  apply ipow_congr
  have hQ := Q_cast_eq hab (p_mod_four hab hp2)
  have h1 := primary_Q_parity a b _ hao (by omega) hpa hQ
  have h2 : (((p - 1) / 4 * ((p - 1) / 4) : ℕ) : ℤ) % 2 = (((p - 1) / 4 : ℕ) : ℤ) % 2 := by
    rw [Nat.cast_mul, Int.mul_emod]
    generalize (((p - 1) / 4 : ℕ) : ℤ) = Q
    rcases Int.emod_two_eq_zero_or_one Q with h | h <;> rw [h] <;> norm_num
  obtain ⟨w, rfl⟩ : ∃ w, b = 2 * w := ⟨b / 2, by omega⟩
  have h3 : (a * (2 * w) / 2) % 2 = w % 2 := by
    rw [show a * (2 * w) = 2 * (a * w) by ring, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_emod]
    rw [hao]; simp
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
  · rw [hKa1 h]; split_ifs at h1; omega
  · rw [hKa3 h]; split_ifs at h1 <;> omega

/-- **The law for a prime of degree one and an inert prime.** For `q ≡ 3 (mod 4)` prime, `-q` is
primary, and the symbols of `-q` modulo `π` and of `π` modulo `-q` agree; the sign `(-1)^{((p-1)/4)((q²-1)/4)}` is `1`. -/
theorem qres_law_inert {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3) (hqp : q ≠ p) :
    qres ⟨a, b⟩ (-(q : GaussianInt)) = qres (-(q : GaussianInt)) ⟨a, b⟩ := by
  rw [qres_neg_left, ← chi_inert hab hp2 hχ hb hq3 hqp, ← map_mul]
  have := hχ (-(q : ℤ))
  push_cast at this
  rw [← this]; congr 1; ring

end Conj

/-- **Two inert primes.** For distinct primes `q, r ≡ 3 (mod 4)`, both symbols between `-q` and `-r` are `1`. -/
theorem qres_law_inert_inert {q r : ℕ} [Fact q.Prime] [Fact r.Prime] (hq3 : q % 4 = 3)
    (hr3 : r % 4 = 3) (hqr : q ≠ r) :
    qres (-(q : GaussianInt)) (-(r : GaussianInt)) = qres (-(r : GaussianInt)) (-(q : GaussianInt)) := by
  have key : ∀ {q r : ℕ} [Fact q.Prime] [Fact r.Prime], q % 4 = 3 → q ≠ r →
      qres (-(q : GaussianInt)) (-(r : GaussianInt)) = 1 := by
    intro q r _ _ hq3 hqr
    rw [qres_neg_left]
    have h : ¬ (q : ℤ) ∣ -(r : ℤ) := by
      rw [dvd_neg]
      intro h
      have : q ∣ r := by exact_mod_cast h
      exact hqr ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp this)
    have := qres_intCast_inert hq3 h
    push_cast at this
    exact this
  rw [key hq3 hqr, key hr3 (Ne.symm hqr)]

end Reciprocity
