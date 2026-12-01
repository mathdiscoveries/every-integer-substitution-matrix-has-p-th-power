/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.JetFlow
public import EveryIntegerSubstitutionMatrixHasPThPower.JetInterpolation

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- The exponential representation of an integral substitution jet through
dimension hp+2, after clearing a denominator coprime to the odd prime p. -/
theorem substMatrix_cleared_exponential (p h n : ℕ) (hp : p.Prime)
    (ph : p=2*h+1) (hn : n≤h*p+2) (bound : n<p^2) (one : 1<n) (a : ℕ → ℤ) :
    ∃ (q : ℕ) (u : ℕ → ℤ), p.Coprime q ∧ u 0=0 ∧ u 1=0 ∧
      ((substMatrix a n)^q).map (Int.castRingHom ℚ) =
        IsNilpotent.exp ((jetDerivationMatrix u n).map (Int.castRingHom ℚ)) := by
  obtain ⟨v,q,u,hq,v₀,v₁,clear,col⟩ := jet_interpolate_column p h n hp ph hn bound one
    (fun i => partialBell a i.val 1) (by rfl) (partialBell_diag a 1)
  have zero (t : ℕ) (ht : v t=0) : u t=0 := by
    exact_mod_cast (show (u t:ℚ)=0 by rw [← clear, ht, mul_zero])
  refine ⟨q,u,hq,zero 0 v₀,zero 1 v₁,?_⟩
  let D := jetDerivationMatrix v n
  have nil : IsNilpotent D := ⟨n,Matrix.ext fun i j => matrix_pow_entry_zero_of_rank _ Fin.val
    (jetDerivationMatrix_strict _ v₀ v₁ _) _ i j (by have := i.isLt; omega)⟩
  rw [Matrix.map_pow, ← jet_exponential_eq_of_column n one a v v₀ v₁ col,
    ← jet_exp_nsmul D nil q]
  congr 1
  rw [jetDerivationMatrix_map]
  ext i j
  simp only [Matrix.smul_apply,nsmul_eq_mul,D,jetDerivationMatrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab _
  split_ifs <;> simp [← clear,mul_left_comm]

end EveryIntegerSubstitutionMatrixHasPThPower
