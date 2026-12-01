/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.JetExponential
public import EveryIntegerSubstitutionMatrixHasPThPower.BellSeries
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open PowerSeries IsNilpotent TensorProduct Matrix Module.End
open scoped TensorProduct

private abbrev Vec (n : ℕ) := Fin n → ℚ

private def jet (n : ℕ) : PowerSeries ℚ →ₗ[ℚ] Vec n where
  toFun f i := coeff i.val f * i.val.factorial
  map_add' f g := by ext; simp [add_mul]
  map_smul' c f := by ext; simp [mul_assoc]

private def series (n : ℕ) : Vec n →ₗ[ℚ] PowerSeries ℚ where
  toFun x := PowerSeries.mk fun t => if h : t<n then x ⟨t,h⟩ / t.factorial else 0
  map_add' f g := by ext t; by_cases h : t<n <;> simp [h,add_div]
  map_smul' c f := by ext t; by_cases h : t<n <;> simp [h,mul_div_assoc]

private theorem retract (n : ℕ) (v : Vec n) : jet n (series n v) = v := by
  funext i
  simp [jet,series,i.isLt, Nat.factorial_ne_zero]

private theorem jet_mul_congr {n : ℕ} {f g u v : PowerSeries ℚ}
    (a : jet n f=jet n u) (b : jet n g=jet n v) : jet n (f*g)=jet n (u*v) := by
  have eq {x y : PowerSeries ℚ} (e : jet n x=jet n y) (i : ℕ) (hi : i<n) :
      coeff i x=coeff i y := by
    have h := congrFun e ⟨i,hi⟩
    exact mul_right_cancel₀ (by positivity : (i.factorial:ℚ)≠0) h
  funext i
  change coeff i.val (f*g)*_ = coeff i.val (u*v)*_
  rw [coeff_mul,coeff_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have := Finset.mem_antidiagonal.mp ht
  have := i.isLt
  rw [eq a t.1 (by omega),eq b t.2 (by omega)]

private def jetMul (n : ℕ) : Vec n →ₗ[ℚ] Vec n →ₗ[ℚ] Vec n :=
  (((LinearMap.mul ℚ (PowerSeries ℚ)).compl₁₂ (series n) (series n)).compr₂ (jet n))

private theorem jet_mul (n : ℕ) (f g : PowerSeries ℚ) :
    jetMul n (jet n f) (jet n g)=jet n (f*g) :=
  jet_mul_congr (retract n _) (retract n _)

private def vectorSeries (v : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun t => v t / t.factorial

private theorem jet_action (n : ℕ) (v : ℕ → ℚ) (v₀ : v 0=0) (f : PowerSeries ℚ) :
    (jetDerivationMatrix v n) *ᵥ jet n f = jet n (vectorSeries v * derivative f) := by
  funext i
  rw [show jet n f=(fun j : Fin n => coeff j.val f * j.val.factorial) from rfl,
    jetDerivationMatrix_mulVec v (fun t => coeff t f * t.factorial) v₀]
  change _ = coeff i.val (vectorSeries v * derivative f) * i.val.factorial
  rw [coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have e := Finset.mem_antidiagonal.mp hab
  have bin := Nat.choose_mul_factorial_mul_factorial (show ab.1 ≤ i.val by omega)
  rw [show i.val-ab.1=ab.2 by omega] at bin
  have rat : (i.val.choose ab.1:ℚ) * ab.1.factorial * ab.2.factorial=i.val.factorial := by
    exact_mod_cast bin
  rw [coeff_derivative,vectorSeries,coeff_mk,Nat.factorial_succ]
  push_cast
  field_simp
  rw [← rat]
  ring

private theorem exp_bilinear {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] V) (D : Module.End ℚ V) (nil : IsNilpotent D)
    (leibniz : ∀ x y, D (B x y) = B x (D y) + B (D x) y) (x y : V) :
    exp D (B x y) = B (exp D x) (exp D y) := by
  let L : Module.End ℚ (V ⊗[ℚ] V) := D.lTensor V
  let R : Module.End ℚ (V ⊗[ℚ] V) := D.rTensor V
  have nilL : IsNilpotent L := nil.map (lTensorAlgHom ℚ V V)
  have nilR : IsNilpotent R := nil.map (rTensorAlgHom ℚ V V)
  have comm : Commute L R := by ext; simp [L,R]
  let m : V ⊗[ℚ] V →ₗ[ℚ] V := TensorProduct.lift B
  have intertwine : D ∘ₗ m = m ∘ₗ (L+R) := by
    ext; simp [m,L,R,leibniz]
  have flow := Module.End.commute_exp_left_of_commute (comm.isNilpotent_add nilL nilR) nil intertwine
  have atxy := LinearMap.congr_fun flow (x ⊗ₜ[ℚ] y)
  have el : exp L = (exp D).lTensor V := (nil.map_exp (lTensorAlgHom ℚ V V)).symm
  have er : exp R = (exp D).rTensor V := (nil.map_exp (rTensorAlgHom ℚ V V)).symm
  simpa [m,exp_add_of_commute comm nilL nilR,el,er] using atxy

private theorem jet_flow_mul (n : ℕ) (v : ℕ → ℚ) (v₀ : v 0=0) (v₁ : v 1=0)
    (f g : PowerSeries ℚ) :
    exp (jetDerivationMatrix v n) *ᵥ jet n (f*g) =
      jetMul n (exp (jetDerivationMatrix v n) *ᵥ jet n f)
        (exp (jetDerivationMatrix v n) *ᵥ jet n g) := by
  let D := jetDerivationMatrix v n
  let A := (Matrix.toLinAlgEquiv' D : Module.End ℚ (Vec n))
  have nil : IsNilpotent D := ⟨n, Matrix.ext fun i j =>
    matrix_pow_entry_zero_of_rank _ Fin.val (jetDerivationMatrix_strict _ v₀ v₁ _) _ i j
      (by have := i.isLt; omega)⟩
  have rule (x y : Vec n) : A (jetMul n x y) = jetMul n x (A y) + jetMul n (A x) y := by
    let f := series n x
    let g := series n y
    conv => lhs; rw [← retract n x, ← retract n y]
    conv => rhs; rw [← retract n x, ← retract n y]
    change D *ᵥ jetMul n _ _ = jetMul n _ (D *ᵥ _) + jetMul n (D *ᵥ _) _
    rw [jet_mul,jet_action _ _ v₀,jet_action _ _ v₀,jet_action _ _ v₀,jet_mul,jet_mul,← map_add]
    congr 1
    rw [Derivation.leibniz]
    ring
  have mul := exp_bilinear (jetMul n) A (nil.map Matrix.toLinAlgEquiv') rule (jet n f) (jet n g)
  have e : exp A=Matrix.toLinAlgEquiv' (exp D) := (nil.map_exp Matrix.toLinAlgEquiv').symm
  rw [e,jet_mul] at mul
  exact mul

private theorem jet_flow_one (n : ℕ) (v : ℕ → ℚ) (v₀ : v 0=0) (v₁ : v 1=0) :
    exp (jetDerivationMatrix v n) *ᵥ jet n 1 = jet n 1 := by
  let D := jetDerivationMatrix v n
  have kills : D *ᵥ jet n 1=0 := by simp [D,jet_action _ _ v₀]
  have nil : D^(n+1)=0 := Matrix.ext fun i j =>
    matrix_pow_entry_zero_of_rank _ Fin.val (jetDerivationMatrix_strict _ v₀ v₁ _) _ i j
      (by have := i.isLt; omega)
  change exp D *ᵥ _ = _
  rw [exp_eq_sum nil,Finset.sum_range_succ', Matrix.add_mulVec]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,Matrix.one_mulVec,add_eq_right]
  rw [Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.smul_mulVec, _root_.pow_succ, ← Matrix.mulVec_mulVec, kills, Matrix.mulVec_zero, smul_zero]

private theorem jet_X_pow (n : ℕ) (j : Fin n) :
    jet n (PowerSeries.X ^ j.val) = (j.val.factorial:ℚ) • Pi.single j 1 := by
  funext i
  simp only [jet,LinearMap.coe_mk,AddHom.coe_mk,coeff_X_pow,Pi.smul_apply,smul_eq_mul]
  by_cases eq : i=j
  · subst i; simp
  · simp [Pi.single_eq_of_ne eq,show i.val≠j.val from fun e => eq (Fin.ext e)]

private theorem jet_bell (a : ℕ → ℤ) (n j : ℕ) (i : Fin n) :
    jet n (bellColumn a j) i=(partialBell a i.val j:ℚ) := by
  simp [jet,bellColumn,Nat.factorial_ne_zero]

/-- An exponential of an order-two derivation is completely determined by
column one. When that column is the integral Bell column of a, all columns
agree with the substitution matrix. -/
theorem jet_exponential_eq_of_column (n : ℕ) (one : 1<n) (a : ℕ → ℤ) (v : ℕ → ℚ)
    (v₀ : v 0=0) (v₁ : v 1=0)
    (matchCol : ∀ i : Fin n, exp (jetDerivationMatrix v n) i ⟨1,one⟩ =
      (partialBell a i.val 1:ℚ)) :
    exp (jetDerivationMatrix v n) = (substMatrix a n).map (Int.castRingHom ℚ) := by
  let E := exp (jetDerivationMatrix v n)
  have xcol : E *ᵥ jet n PowerSeries.X = jet n (bellColumn a 1) := by
    have x := jet_X_pow n (⟨1,one⟩ : Fin n)
    change jet n (PowerSeries.X^1)=((1:ℕ).factorial:ℚ) • Pi.single (⟨1,one⟩ : Fin n) 1 at x
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_smul] at x
    rw [x,Matrix.mulVec_single_one]
    exact funext fun i => (matchCol i).trans (jet_bell a n 1 i).symm
  have powers (k : ℕ) :
      E *ᵥ jet n (PowerSeries.X^k)=jet n (bellColumn a 1 ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using jet_flow_one n v v₀ v₁
    | succ k ih =>
      rw [_root_.pow_succ, _root_.pow_succ (bellColumn a 1),jet_flow_mul _ v v₀ v₁]
      change jetMul n (E *ᵥ _) (E *ᵥ _) = _
      rw [ih,xcol,jet_mul]
  ext i j
  have h := congrFun (powers j.val) i
  rw [jet_X_pow,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    ← bellColumn_mul_factorial] at h
  change (j.val.factorial:ℚ)*E i j = coeff i.val (bellColumn a j.val * PowerSeries.C _) * _ at h
  rw [coeff_mul_C] at h
  have b := jet_bell a n j.val i
  change coeff i.val (bellColumn a j.val)*_ = _ at b
  change E i j=(partialBell a i.val j.val:ℚ)
  apply mul_left_cancel₀ (by positivity : (j.val.factorial:ℚ)≠0)
  rw [h,← b]
  ring

end EveryIntegerSubstitutionMatrixHasPThPower
