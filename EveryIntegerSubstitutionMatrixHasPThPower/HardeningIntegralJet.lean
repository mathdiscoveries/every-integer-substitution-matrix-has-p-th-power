/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.PIntegral
public import EveryIntegerSubstitutionMatrixHasPThPower.JetLift
public import EveryIntegerSubstitutionMatrixHasPThPower.PrimeTwo
public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzLinear
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open IsNilpotent

/-- Reduction modulo `p` on `p`-integral rationals: `num / den` in `ZMod p`. -/
def pMod (p : ℕ) (x : ℚ) : ZMod p := (x.num : ZMod p) * (x.den : ZMod p)⁻¹

theorem isPIntegral_iff_coprime_mul_int {p : ℕ} (hp : p.Prime) (x : ℚ) :
    IsPIntegral p x ↔ ∃ (b : ℕ) (a : ℤ), p.Coprime b ∧ (b : ℚ) * x = a := by
  constructor
  · intro hx
    refine ⟨x.den, x.num, hp.coprime_iff_not_dvd.mpr hx, ?_⟩
    rw [mul_comm, Rat.mul_den_eq_num]
  · rintro ⟨b, a, hb, hba⟩ hpdvd
    have hmul : (b : ℚ) * (x.num : ℚ) = (a : ℚ) * (x.den : ℚ) := by
      have h1 := congrArg (· * (x.den : ℚ)) hba
      rw [mul_assoc, Rat.mul_den_eq_num] at h1
      exact h1
    have hint : (b : ℤ) * x.num = a * (x.den : ℤ) := by exact_mod_cast hmul
    have hdvd_mul : x.den ∣ b * x.num.natAbs := by
      have h2 : (x.den : ℤ) ∣ (b : ℤ) * x.num := ⟨a, by linarith⟩
      have h3 : ((x.den : ℕ) : ℤ) ∣ ((b * x.num.natAbs : ℕ) : ℤ) := by
        rcases Int.natAbs_eq x.num with hpos | hneg
        · rw [Nat.cast_mul, ← hpos]; exact h2
        · have : ((b * x.num.natAbs : ℕ) : ℤ) = -((b : ℤ) * x.num) := by
            rw [Nat.cast_mul]
            conv_rhs => rw [hneg]
            ring
          rw [this]
          exact dvd_neg.mpr h2
      exact Int.ofNat_dvd.mp h3
    have hden_dvd_b : x.den ∣ b := (x.reduced.symm).dvd_of_dvd_mul_right hdvd_mul
    have hp_dvd_b : p ∣ b := hpdvd.trans hden_dvd_b
    exact (hp.coprime_iff_not_dvd.mp hb) hp_dvd_b

theorem isPIntegral_zero (p : ℕ) (hp : p.Prime) : IsPIntegral p 0 :=
  (isPIntegral_iff_coprime_mul_int hp 0).mpr ⟨1, 0, by simp, by simp⟩

theorem isPIntegral_one (p : ℕ) (hp : p.Prime) : IsPIntegral p 1 :=
  (isPIntegral_iff_coprime_mul_int hp 1).mpr ⟨1, 1, by simp, by simp⟩

theorem isPIntegral_intCast (p : ℕ) (hp : p.Prime) (a : ℤ) : IsPIntegral p (a : ℚ) :=
  (isPIntegral_iff_coprime_mul_int hp a).mpr ⟨1, a, by simp, by simp⟩

theorem isPIntegral_natCast (p : ℕ) (hp : p.Prime) (a : ℕ) : IsPIntegral p (a : ℚ) :=
  (isPIntegral_iff_coprime_mul_int hp a).mpr ⟨1, a, by simp, by simp⟩

theorem isPIntegral_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x + y) := by
  obtain ⟨bx, ax, hbx, eqx⟩ := (isPIntegral_iff_coprime_mul_int hp x).mp hx
  obtain ⟨by_, ay, hby, eqy⟩ := (isPIntegral_iff_coprime_mul_int hp y).mp hy
  refine (isPIntegral_iff_coprime_mul_int hp _).mpr ⟨bx * by_, (by_ : ℤ) * ax + (bx : ℤ) * ay,
    hbx.mul_right hby, ?_⟩
  push_cast
  linear_combination (by_ : ℚ) * eqx + (bx : ℚ) * eqy

theorem isPIntegral_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPIntegral p x) :
    IsPIntegral p (-x) := by
  obtain ⟨b, a, hb, hba⟩ := (isPIntegral_iff_coprime_mul_int hp x).mp hx
  refine (isPIntegral_iff_coprime_mul_int hp _).mpr ⟨b, -a, hb, ?_⟩
  push_cast
  linear_combination -hba

theorem isPIntegral_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPIntegral_add hp hx (isPIntegral_neg hp hy)

theorem isPIntegral_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x * y) := by
  obtain ⟨bx, ax, hbx, eqx⟩ := (isPIntegral_iff_coprime_mul_int hp x).mp hx
  obtain ⟨by_, ay, hby, eqy⟩ := (isPIntegral_iff_coprime_mul_int hp y).mp hy
  refine (isPIntegral_iff_coprime_mul_int hp _).mpr ⟨bx * by_, ax * ay,
    hbx.mul_right hby, ?_⟩
  push_cast
  calc
    (bx : ℚ) * (by_ : ℚ) * (x * y) = ((bx : ℚ) * x) * ((by_ : ℚ) * y) := by ring
    _ = (ax : ℚ) * (ay : ℚ) := by rw [eqx, eqy]

theorem isPIntegral_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPIntegral p x) (k : ℕ) :
    IsPIntegral p (x ^ k) := by
  induction k with
  | zero => simpa using isPIntegral_one p hp
  | succ k ih => rw [_root_.pow_succ]; exact isPIntegral_mul hp ih hx

theorem isPIntegral_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPIntegral_zero p hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPIntegral_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isPIntegral_iff_padicValRat {p : ℕ} (hp : p.Prime) (x : ℚ) :
    IsPIntegral p x ↔ x = 0 ∨ 0 ≤ padicValRat p x := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx; simp [isPIntegral_zero p hp]
  · simp only [hx, false_or]
    have hnum_ne : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hval : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
      conv_lhs => rw [← Rat.num_div_den x]
      rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
    rw [hval]
    constructor
    · intro h
      have hden0 : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd h
      rw [hden0, Nat.cast_zero, sub_zero]
      exact Int.natCast_nonneg _
    · intro hle hpdvd
      have hden_pos : 0 < padicValNat p x.den := one_le_padicValNat_of_dvd x.den_nz hpdvd
      have hnum_ge : padicValNat p x.den ≤ padicValInt p x.num := by omega
      have hnum_pos : 0 < padicValNat p x.num.natAbs := by
        simpa [padicValInt] using lt_of_lt_of_le hden_pos hnum_ge
      have hp_num : p ∣ x.num.natAbs := dvd_of_one_le_padicValNat hnum_pos
      have hg : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hp_num hpdvd
      rw [x.reduced] at hg
      exact hp.not_dvd_one hg

theorem pMod_eq_of_coprime_mul_int {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : IsPIntegral p x) (b : ℕ) (a : ℤ) (hb : p.Coprime b) (h : (b : ℚ) * x = a) :
    pMod p x = (a : ZMod p) * (b : ZMod p)⁻¹ := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hmul : (b : ℚ) * (x.num : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have h1 := congrArg (· * (x.den : ℚ)) h
    rw [mul_assoc, Rat.mul_den_eq_num] at h1
    exact h1
  have hint : (b : ℤ) * x.num = a * (x.den : ℤ) := by exact_mod_cast hmul
  have hz : (b : ZMod p) * (x.num : ZMod p) = (a : ZMod p) * (x.den : ZMod p) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hint
    simpa using hcast
  have hb_ne : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hb
  have hd_ne : (x.den : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hx
  unfold pMod
  field_simp [hb_ne, hd_ne]
  linear_combination hz

theorem pMod_intCast (p : ℕ) (a : ℤ) : pMod p (a : ℚ) = (a : ZMod p) := by
  simp [pMod]

theorem pMod_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) :
    pMod p (x + y) = pMod p x + pMod p y := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨bx, ax, hbx, eqx⟩ := (isPIntegral_iff_coprime_mul_int hp x).mp hx
  obtain ⟨by_, ay, hby, eqy⟩ := (isPIntegral_iff_coprime_mul_int hp y).mp hy
  have hxy := isPIntegral_add hp hx hy
  have heq : ((bx * by_ : ℕ) : ℚ) * (x + y) = ((by_ : ℤ) * ax + (bx : ℤ) * ay : ℤ) := by
    push_cast; linear_combination (by_ : ℚ) * eqx + (bx : ℚ) * eqy
  rw [pMod_eq_of_coprime_mul_int hp hxy _ _ (hbx.mul_right hby) heq,
    pMod_eq_of_coprime_mul_int hp hx bx ax hbx eqx,
    pMod_eq_of_coprime_mul_int hp hy by_ ay hby eqy]
  have hbx_ne : (bx : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp hbx
  have hby_ne : (by_ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp hby
  push_cast
  field_simp [hbx_ne, hby_ne]

theorem pMod_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) :
    pMod p (x - y) = pMod p x - pMod p y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hneg : pMod p (-y) = -pMod p y := by
    obtain ⟨b, a, hb, eqy⟩ := (isPIntegral_iff_coprime_mul_int hp y).mp hy
    rw [pMod_eq_of_coprime_mul_int hp (isPIntegral_neg hp hy) b (-a) hb
      (by push_cast; linear_combination -eqy),
      pMod_eq_of_coprime_mul_int hp hy b a hb eqy]
    simp
  rw [sub_eq_add_neg, pMod_add hp hx (isPIntegral_neg hp hy), hneg, sub_eq_add_neg]

theorem pMod_eq_zero_iff_div_pIntegral {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPIntegral p x) :
    pMod p x = 0 ↔ IsPIntegral p (x / (p : ℚ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd_ne : (x.den : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hx
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · intro h0
    have hnum0 : (x.num : ZMod p) = 0 := by
      unfold pMod at h0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd_ne)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num p).mp hnum0
    refine (isPIntegral_iff_coprime_mul_int hp _).mpr ⟨x.den, k, hp.coprime_iff_not_dvd.mpr hx, ?_⟩
    have h1 : (x.den : ℚ) * x = (x.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
    have h2 : (x.num : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
    field_simp [hp_ne]
    linarith
  · intro hdiv
    obtain ⟨b, a, hb, hba⟩ := (isPIntegral_iff_coprime_mul_int hp _).mp hdiv
    have hba' : (b : ℚ) * x = ((p : ℤ) * a : ℤ) := by
      push_cast
      have h1 := congrArg (· * (p : ℚ)) hba
      rw [mul_assoc, div_mul_cancel₀ _ hp_ne] at h1
      linarith
    rw [pMod_eq_of_coprime_mul_int hp hx b ((p : ℤ) * a) hb hba']
    simp

/-- For `p = 2` (`d = 3`), the square of any order-two `3 × 3` jet derivation matrix vanishes. -/
theorem jetDerivationMatrix_three_sq {R : Type*} [CommRing R] (v : ℕ → R)
    (v₀ : v 0 = 0) (v₁ : v 1 = 0) :
    jetDerivationMatrix v 3 ^ 2 = 0 := by
  have hcol0 : ∀ i : Fin 3, jetDerivationMatrix v 3 i 0 = 0 := by
    intro i; unfold jetDerivationMatrix; simp
  ext i j
  rw [pow_two, Matrix.mul_apply, Matrix.zero_apply]
  rw [Fin.sum_univ_three]
  have h0 : jetDerivationMatrix v 3 i 0 * jetDerivationMatrix v 3 0 j = 0 := by
    rw [hcol0, zero_mul]
  have h1 : jetDerivationMatrix v 3 i 1 * jetDerivationMatrix v 3 1 j = 0 := by
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h | h | h
    · have hj0 : j = 0 := Fin.ext h
      rw [hj0, hcol0, mul_zero]
    · rw [jetDerivationMatrix_strict v v₀ v₁ 3 1 j (by dsimp; omega), mul_zero]
    · rw [jetDerivationMatrix_strict v v₀ v₁ 3 1 j (by dsimp; omega), mul_zero]
  have h2 : jetDerivationMatrix v 3 i 2 * jetDerivationMatrix v 3 2 j = 0 := by
    rw [jetDerivationMatrix_strict v v₀ v₁ 3 i 2 (by omega), zero_mul]
  rw [h0, h1, h2, add_zero, add_zero]

/-- **Lemma 10 (Integral exponential, all primes `p` including `p = 2`).**
Let `p` be any prime, `d = C(p,2) + 2`, and `v : ℕ → ℚ` be `p`-integral of order at least `2`
(`v 0 = 0`, `v 1 = 0`). Then for every `k ≥ 0`, `D_d^k / k!` is entrywise `p`-integral, and
in particular `exp(D_d)` is entrywise `p`-integral. -/
theorem jet_divided_power_pIntegral (p : ℕ) (hp : p.Prime) (v : ℕ → ℚ)
    (v₀ : v 0 = 0) (v₁ : v 1 = 0) (hv : ∀ i, IsPIntegral p (v i)) :
    let d := p.choose 2 + 2
    let D := jetDerivationMatrix v d
    (∀ k : ℕ, ∀ i j : Fin d, IsPIntegral p (((k.factorial : ℚ)⁻¹) * (D ^ k) i j)) ∧
      (∀ i j : Fin d, IsPIntegral p (IsNilpotent.exp D i j)) := by
  intro d D
  have hnil : D ^ d = 0 := Matrix.ext fun i j =>
    matrix_pow_entry_zero_of_rank D Fin.val (jetDerivationMatrix_strict v v₀ v₁ d) d i j
      (by have := i.isLt; omega)
  suffices hpow : ∀ k : ℕ, ∀ i j : Fin d, IsPIntegral p (((k.factorial : ℚ)⁻¹) * (D ^ k) i j) by
    refine ⟨hpow, fun i j => ?_⟩
    rw [exp_eq_sum hnil, Matrix.sum_apply]
    exact isPIntegral_sum hp (Finset.range d) _ fun k _ => hpow k i j
  intro k i j
  rcases le_or_gt d k with hdk | hkd
  · have hz : D ^ k = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdk
      rw [pow_add, hnil, zero_mul]
    rw [hz, Matrix.zero_apply, mul_zero]
    exact isPIntegral_zero p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨h, hph⟩
  · have hd3 : d = 3 := rfl
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, Matrix.one_apply]
      split_ifs
      · exact isPIntegral_one 2 Nat.prime_two
      · exact isPIntegral_zero 2 Nat.prime_two
    · simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul]
      change IsPIntegral 2 (jetDerivationMatrix v 3 i j)
      unfold jetDerivationMatrix
      refine isPIntegral_sum Nat.prime_two _ _ fun ab _ => ?_
      split_ifs
      · exact isPIntegral_mul Nat.prime_two (isPIntegral_natCast 2 Nat.prime_two _) (hv ab.1)
      · exact isPIntegral_zero 2 Nat.prime_two
    · have hsq : D ^ 2 = 0 := jetDerivationMatrix_three_sq v v₀ v₁
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [pow_add, hsq, zero_mul, Matrix.zero_apply, mul_zero]
      exact isPIntegral_zero 2 Nat.prime_two
  · -- Odd prime `p = 2h + 1`: clear a single denominator `q` coprime to `p` on indices `< d`.
    let q : ℕ := ∏ t ∈ Finset.range d, (v t).den
    have hq_cop : p.Coprime q :=
      Nat.Coprime.prod_right fun t _ => hp.coprime_iff_not_dvd.mpr (hv t)
    let u : ℕ → ℤ := fun t =>
      if ht : t < d then (q / (v t).den : ℕ) * (v t).num else 0
    have hclear : ∀ t < d, (q : ℚ) * v t = (u t : ℚ) := by
      intro t ht
      simp only [u, ht, ↓reduceDIte, Int.cast_mul, Int.cast_natCast]
      have hdvd : (v t).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr ht)
      have hmul : ((q / (v t).den : ℕ) : ℚ) * ((v t).den : ℚ) = (q : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc
        (q : ℚ) * v t = ((q / (v t).den : ℕ) : ℚ) * ((v t).den : ℚ) * v t := by rw [hmul]
        _ = ((q / (v t).den : ℕ) : ℚ) * (v t * ((v t).den : ℚ)) := by ring
        _ = ((q / (v t).den : ℕ) : ℚ) * (v t).num := by rw [Rat.mul_den_eq_num]
    have hu0 : u 0 = 0 := by
      have h0 : 0 < d := by dsimp [d]; omega
      have hc := hclear 0 h0
      rw [v₀, mul_zero] at hc
      exact_mod_cast hc.symm
    have hu1 : u 1 = 0 := by
      have h1 : 1 < d := by dsimp [d]; omega
      have hc := hclear 1 h1
      rw [v₁, mul_zero] at hc
      exact_mod_cast hc.symm
    have hscale : (q : ℚ) • D = (jetDerivationMatrix u d).map (Int.castRingHom ℚ) := by
      rw [jetDerivationMatrix_map]
      ext r c
      change (q : ℚ) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r.val, _) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r.val, _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ab hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hlt : ab.1 < d := by have := r.isLt; omega
      split_ifs
      · simp only [Int.coe_castRingHom]
        rw [← hclear ab.1 hlt]; ring
      · simp
    have hdim : d ≤ h * p + 2 := (odd_corner_index p h hph).le
    have hbound : d < p ^ 2 := by
      simpa only [d, pow_two, Nat.succ_le_iff] using corner_size_le_prime_square p hp
    obtain ⟨c, hc_cop, hint⟩ := jet_divided_power_integral p h d d hp hph hdim hbound u hu0 hu1
    obtain ⟨B, hB⟩ := hint k hkd.le
    refine (isPIntegral_iff_coprime_mul_int hp _).mpr ⟨c * q ^ k, B i j,
      hc_cop.mul_right (hq_cop.pow_right k), ?_⟩
    have hpow_scale := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => (M ^ k) i j) hscale
    rw [smul_pow, ← Matrix.map_pow] at hpow_scale
    change (q : ℚ) ^ k * (D ^ k) i j = (((jetDerivationMatrix u d ^ k) i j : ℤ) : ℚ) at hpow_scale
    have hB_ij := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M i j) hB
    change c • (jetDerivationMatrix u d ^ k) i j = k.factorial • B i j at hB_ij
    simp only [nsmul_eq_mul] at hB_ij
    have hB_rat : (c : ℚ) * (((jetDerivationMatrix u d ^ k) i j : ℤ) : ℚ) =
        (k.factorial : ℚ) * (B i j : ℚ) := by exact_mod_cast hB_ij
    have hfact_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hfact_ne]
    linear_combination hB_rat + (c : ℚ) * hpow_scale

/-- **Lemma 11 (Integral jets below `d` are integral exponentials, all primes `p`).**
For every prime `p` and every integer sequence `a`, with `d = C(p,2) + 2`, there exists a
`p`-integral sequence `v : ℕ → ℚ` supported on `{2, …, d - 1}` such that
`exp(D_d) = J_d(a)` over `ℚ`. -/
theorem substMatrix_eq_exp_pIntegral (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    let d := p.choose 2 + 2
    ∃ v : ℕ → ℚ, v 0 = 0 ∧ v 1 = 0 ∧ (∀ i, d ≤ i → v i = 0) ∧ (∀ i, IsPIntegral p (v i)) ∧
      IsNilpotent.exp (jetDerivationMatrix v d) = (substMatrix a d).map (Int.castRingHom ℚ) := by
  intro d
  rcases hp.eq_two_or_odd' with rfl | ⟨h, hph⟩
  · -- Prime `p = 2`, `d = 3`: take `v 2 = a 2` and `0` elsewhere; `D_3^2 = 0`.
    let v : ℕ → ℚ := fun i => if i = 2 then (a 2 : ℚ) else 0
    have hv0 : v 0 = 0 := rfl
    have hv1 : v 1 = 0 := rfl
    have hsupp : ∀ i, 3 ≤ i → v i = 0 := fun i hi => ite_eq_right (by omega)
    have hv_int : ∀ i, IsPIntegral 2 (v i) := by
      intro i
      by_cases hi : i = 2
      · subst hi; exact isPIntegral_intCast 2 Nat.prime_two (a 2)
      · simp [v, hi, isPIntegral_zero 2 Nat.prime_two]
    refine ⟨v, hv0, hv1, hsupp, hv_int, ?_⟩
    change IsNilpotent.exp (jetDerivationMatrix v 3) = (substMatrix a 3).map (Int.castRingHom ℚ)
    have hsq : jetDerivationMatrix v 3 ^ 2 = 0 := jetDerivationMatrix_three_sq v hv0 hv1
    rw [exp_eq_sum hsq, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      one_smul]
    ext i j
    have h4 : substMatrix a 3 = (PrimeTwo.fourRows (a 2) (a 3)).submatrix
        (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc := by
      rw [← PrimeTwo.substMatrix_four a]; rfl
    rw [h4]
    have hanti0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
    have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    have hanti2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply,
        PrimeTwo.fourRows, jetDerivationMatrix, v, hanti0, hanti1, hanti2, Nat.choose]
  · -- Odd prime `p = 2h + 1`: use `jet_interpolate_column` + `jet_exponential_eq_of_column`.
    have hdim : d ≤ h * p + 2 := (odd_corner_index p h hph).le
    have hbound : d < p ^ 2 := by
      simpa only [d, pow_two, Nat.succ_le_iff] using corner_size_le_prime_square p hp
    have hone : 1 < d := by dsimp [d]; omega
    obtain ⟨v0, q, u, hq, v00, v01, hclear, hcol⟩ := jet_interpolate_column p h d hp hph
      hdim hbound hone (fun i => partialBell a i.val 1) rfl (partialBell_diag a 1)
    let v : ℕ → ℚ := fun i => if i < d then v0 i else 0
    have hD_eq : jetDerivationMatrix v d = jetDerivationMatrix v0 d := by
      ext r c
      unfold jetDerivationMatrix
      apply Finset.sum_congr rfl
      intro ab hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hlt : ab.1 < d := by have := r.isLt; omega
      simp [v, hlt]
    refine ⟨v, by simp [v, v00], by simp [v, v01], fun i hi => ite_eq_right (by omega), ?_, ?_⟩
    · intro i
      by_cases hi : i < d
      · simp only [v, hi, ↓reduceIte]
        exact (isPIntegral_iff_coprime_mul_int hp _).mpr ⟨q, u i, hq, hclear i⟩
      · simp only [v, hi, ↓reduceIte]
        exact isPIntegral_zero p hp
    · rw [hD_eq]
      exact jet_exponential_eq_of_column d hone a v0 v00 v01 hcol

end EveryIntegerSubstitutionMatrixHasPThPower
