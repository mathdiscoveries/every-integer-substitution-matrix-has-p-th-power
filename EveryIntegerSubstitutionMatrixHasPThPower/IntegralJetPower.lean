/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.JetDerivation
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

theorem jetDerivationMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : ℕ → R) (n : ℕ) :
    (jetDerivationMatrix v n).map φ = jetDerivationMatrix (fun i => φ (v i)) n := by
  ext i j
  simp only [Matrix.map_apply, jetDerivationMatrix, map_sum]
  apply Finset.sum_congr rfl
  intro ab _
  split_ifs <;> simp

/-- The p-th power over the integers is p times an integer matrix. -/
theorem jetDerivationMatrix_pow_dvd (p h n : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n ≤ h*p+2) (v : ℕ → ℤ) (v₀ : v 0=0) (v₁ : v 1=0) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, (jetDerivationMatrix v n)^p = p • B := by
  let D := jetDerivationMatrix v n
  let φ := Int.castRingHom (ZMod p)
  have zero : (D^p).map φ = 0 := by
    rw [Matrix.map_pow, show D.map φ = _ from jetDerivationMatrix_map φ v n]
    exact jetDerivationMatrix_pow_eq_zero p h n hp ph hn _ (by simp [v₀]) (by simp [v₁])
  have dvd (i j : Fin n) : (p : ℤ) ∣ (D^p) i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod p) => M i j) zero
  choose B e using dvd
  exact ⟨B, Matrix.ext fun i j => (e i j).trans (nsmul_eq_mul _ _).symm⟩

private theorem factorial_prime_part (p k : ℕ) (hp : p.Prime) (bound : k<p^2) :
    k.factorial.factorization p=k/p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp,
    padicValNat_factorial (Nat.log_lt_of_lt_pow' (by decide : 2≠0) bound)]
  simp [show Finset.Ico 1 2 = {1} by decide]

/-- A common denominator prime to p clears all divided powers D^k/k! for
k through N. The equation is in the original matrix ring over the integers. -/
theorem jet_divided_power_integral (p h n N : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n ≤ h*p+2) (bound : N<p^2) (v : ℕ → ℤ) (v₀ : v 0=0) (v₁ : v 1=0) :
    ∃ c : ℕ, p.Coprime c ∧ ∀ k ≤ N, ∃ B : Matrix (Fin n) (Fin n) ℤ,
      c • (jetDerivationMatrix v n)^k = k.factorial • B := by
  let D := jetDerivationMatrix v n
  obtain ⟨P,hP⟩ := jetDerivationMatrix_pow_dvd p h n hp ph hn v v₀ v₁
  change D^p = p • P at hP
  refine ⟨ordCompl[p] N.factorial,Nat.coprime_ordCompl hp (Nat.factorial_ne_zero N),?_⟩
  intro k hk
  obtain ⟨b,hb⟩ := Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial hk) p
  let Q := P^(k/p) * D^(k%p)
  have factor : D^k = p^(k/p) • Q := by
    conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hP, smul_pow]
    exact smul_mul_assoc _ _ _
  have eq : p^(k/p) * (ordCompl[p] k.factorial) = k.factorial := by
    simpa only [← factorial_prime_part p k hp (lt_of_le_of_lt hk bound)] using
      Nat.ordProj_mul_ordCompl_eq_self k.factorial p
  refine ⟨b • Q, ?_⟩
  change (ordCompl[p] N.factorial) • D^k = _
  rw [factor, smul_smul, smul_smul, hb]
  congr 1
  calc
    _ = (p^(k/p) * (ordCompl[p] k.factorial)) * b := by ac_rfl
    _ = k.factorial * b := congrArg (· * b) eq

end EveryIntegerSubstitutionMatrixHasPThPower
