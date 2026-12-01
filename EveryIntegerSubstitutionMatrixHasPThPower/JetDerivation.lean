/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzDerivation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open Matrix

/-- The matrix of v∂ on the leading n divided-power coefficients. Keeping the
antidiagonal in the definition makes the truncation valid over every ring. -/
def jetDerivationMatrix {R : Type*} [CommRing R] (v : ℕ → R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => ∑ ab ∈ Finset.antidiagonal i.val,
    if ab.2+1=j.val then (i.val.choose ab.1 : R)*v ab.1 else 0

theorem jetDerivationMatrix_mulVec {R : Type*} [CommRing R] (v f : ℕ → R) (v₀ : v 0=0)
    (n : ℕ) (i : Fin n) :
    ((jetDerivationMatrix v n) *ᵥ (fun j => f j.val)) i =
      ∑ ab ∈ Finset.antidiagonal i.val, (i.val.choose ab.1 : R)*v ab.1*f (ab.2+1) := by
  simp only [Matrix.mulVec, dotProduct, jetDerivationMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab hab
  have e := Finset.mem_antidiagonal.mp hab
  by_cases inside : ab.2+1<n
  · let j : Fin n := ⟨ab.2+1,inside⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro t _ ne
      have h : ab.2+1≠t.val := fun eq => ne (Fin.ext eq.symm)
      simp [h]
    · simp
  · have z : ab.1=0 := by have := i.isLt; omega
    simp [z,v₀]

theorem jetDerivationMatrix_strict {R : Type*} [CommRing R] (v : ℕ → R)
    (v₀ : v 0=0) (v₁ : v 1=0) (n : ℕ) (i j : Fin n) (le : i.val ≤ j.val) :
    jetDerivationMatrix v n i j=0 := by
  apply Finset.sum_eq_zero
  intro ab hab
  have e := Finset.mem_antidiagonal.mp hab
  split_ifs with col
  · rcases (by omega : ab.1=0 ∨ ab.1=1) with z | z <;> simp [z,v₀,v₁]
  · rfl

theorem jetDerivationMatrix_pow_mulVec (p : ℕ) (v f : Hurwitz p) (v₀ : v.coeff 0=0)
    (n k : ℕ) (i : Fin n) :
    ((jetDerivationMatrix v.coeff n)^k *ᵥ (fun j => f.coeff j.val)) i =
      (((v • Hurwitz.derivative : Derivation ℤ _ _)^[k] f).coeff i.val) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Function.iterate_succ_apply']
    let g := (v • Hurwitz.derivative : Derivation ℤ _ _)^[k] f
    rw [show (jetDerivationMatrix v.coeff n)^k *ᵥ (fun j => f.coeff j.val) =
        (fun j : Fin n => g.coeff j.val) from funext ih]
    exact jetDerivationMatrix_mulVec v.coeff g.coeff v₀ n i

/-- The entire p-th power of the truncated derivation matrix vanishes through
block size hp+2, for every vector field with zero constant and linear terms. -/
theorem jetDerivationMatrix_pow_eq_zero (p h n : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n ≤ h*p+2) (v : ℕ → ZMod p) (v₀ : v 0=0) (v₁ : v 1=0) :
    (jetDerivationMatrix v n)^p = 0 := by
  ext i j
  let f : Hurwitz p := ⟨fun k => if k=j.val then 1 else 0⟩
  have vec : (fun k : Fin n => f.coeff k.val) = Pi.single j 1 := by
    funext k
    by_cases eq : k=j
    · subst k; simp [f]
    · have ne : k.val≠j.val := fun h => eq (Fin.ext h)
      simp [f,ne,Pi.single_eq_of_ne eq]
  have entry := jetDerivationMatrix_pow_mulVec p ⟨v⟩ f v₀ n p i
  rw [vec, Matrix.mulVec_single_one] at entry
  exact entry.trans (Hurwitz.weighted_derivative_pow_order p h hp ph ⟨v⟩ f v₀ v₁ i.val
    (lt_of_lt_of_le i.isLt hn))

end EveryIntegerSubstitutionMatrixHasPThPower
