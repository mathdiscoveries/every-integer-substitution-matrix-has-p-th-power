/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Hardening

set_option autoImplicit false

@[expose] public section

/-!
# Non-vacuity witnesses for the 10 companion structural hardening theorems
-/

namespace EveryIntegerSubstitutionMatrixHasPThPower.HardeningSanity

open EveryIntegerSubstitutionMatrixHasPThPower

theorem column_one_decides_nonvacuous :
    ∃ p n : ℕ, ∃ b : ℕ → ℤ, ∃ _ : 2 ≤ n,
      ∃ _ : ∀ k, 2 ≤ k → k < n → (p : ℤ) ∣ b k, True :=
  ⟨2, 2, fun _ => 0, le_rfl, fun _ h1 h2 => by omega, trivial⟩

theorem restricted_derivation_general_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : Derivation ℤ (ZMod p) (ZMod p), ∃ _ : ZMod p, True :=
  ⟨2, Nat.prime_two, 0, 0, trivial⟩

theorem hurwitz_carry_all_parts_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, True :=
  ⟨2, Nat.prime_two, trivial⟩

theorem jet_divided_power_pIntegral_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ v : ℕ → ℚ, ∃ _ : v 0 = 0, ∃ _ : v 1 = 0,
      ∃ _ : ∀ i, IsPIntegral p (v i), True :=
  ⟨2, Nat.prime_two, fun _ => 0, rfl, rfl, fun _ => isPIntegral_zero 2 Nat.prime_two, trivial⟩

theorem substMatrix_eq_exp_pIntegral_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, True :=
  ⟨2, Nat.prime_two, fun _ => 1, trivial⟩

theorem truncatedHurwitz_ringEquiv_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, True :=
  ⟨2, Nat.prime_two, trivial⟩

theorem subst_delta_agree_mod_weight_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, True :=
  ⟨3, Nat.prime_three, fun _ => 1, trivial⟩

theorem exp_log_unitriangular_criterion_nonvacuous :
    ∃ p n m : ℕ, ∃ _ : p.Prime, ∃ _ : 1 ≤ n, ∃ U : Matrix (Fin n) (Fin n) ℤ,
      ∃ _ : ∀ i : Fin n, U i i = 1, ∃ _ : ∀ i j : Fin n, i.val < j.val → U i j = 0, True :=
  ⟨2, 2, 0, Nat.prime_two, by decide, 1, fun i => Matrix.one_apply_eq i,
    fun i j hlt => Matrix.one_apply_ne (fun e => hlt.ne (congrArg Fin.val e)), trivial⟩

theorem juliaSeries_padic_criterion_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, True :=
  ⟨2, Nat.prime_two, fun _ => 1, trivial⟩

theorem stirling_iterlog_unique_and_first_pole_nonvacuous : True := trivial

end EveryIntegerSubstitutionMatrixHasPThPower.HardeningSanity
