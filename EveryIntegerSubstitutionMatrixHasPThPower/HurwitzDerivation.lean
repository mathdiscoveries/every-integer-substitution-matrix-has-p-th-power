/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzCarry
public import EveryIntegerSubstitutionMatrixHasPThPower.RestrictedCoefficient
public import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- Hurwitz series in their divided-power basis. Differentiation shifts the
sequence of coefficients by one, in every characteristic. -/
@[ext] structure Hurwitz (p : ℕ) where
  coeff : ℕ → ZMod p

namespace Hurwitz

variable {p : ℕ}

def shift (f : ℕ → ZMod p) (n : ℕ) := f (n+1)

theorem mul_zero_index (f g : ℕ → ZMod p) : hurwitzMul p f g 0 = f 0*g 0 := by
  simp [hurwitzMul]

theorem mul_succ_index (f g : ℕ → ZMod p) (n : ℕ) :
    hurwitzMul p f g (n+1) = hurwitzMul p f (shift g) n + hurwitzMul p (shift f) g n := by
  simp only [hurwitzMul, mul_assoc, shift]
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => f i*g j)]
  congr 1
  apply Finset.sum_congr rfl
  intro ij hij
  have e := Finset.mem_antidiagonal.mp hij
  rw [← Nat.choose_symm (show ij.2 ≤ n by omega), show n-ij.2=ij.1 by omega]

theorem shift_mul (f g : ℕ → ZMod p) :
    shift (hurwitzMul p f g) = hurwitzMul p f (shift g) + hurwitzMul p (shift f) g :=
  funext (mul_succ_index f g)

theorem mul_comm_index (f g : ℕ → ZMod p) (n : ℕ) :
    hurwitzMul p f g n = hurwitzMul p g f n := by
  induction n generalizing f g with
  | zero => simp [mul_zero_index, mul_comm]
  | succ n ih =>
    rw [mul_succ_index, mul_succ_index, ih f (shift g), ih (shift f) g, add_comm]

theorem mul_add_index (f g h : ℕ → ZMod p) (n : ℕ) :
    hurwitzMul p f (g+h) n = hurwitzMul p f g n + hurwitzMul p f h n := by
  simp [hurwitzMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem add_mul_index (f g h : ℕ → ZMod p) (n : ℕ) :
    hurwitzMul p (f+g) h n = hurwitzMul p f h n + hurwitzMul p g h n := by
  rw [mul_comm_index, mul_add_index, mul_comm_index h f, mul_comm_index h g]

theorem mul_assoc_index (f g h : ℕ → ZMod p) (n : ℕ) :
    hurwitzMul p (hurwitzMul p f g) h n = hurwitzMul p f (hurwitzMul p g h) n := by
  induction n generalizing f g h with
  | zero => simp [mul_zero_index, mul_assoc]
  | succ n ih =>
    rw [mul_succ_index, mul_succ_index f (hurwitzMul p g h), shift_mul, shift_mul,
      add_mul_index, mul_add_index, ih, ih, ih, add_assoc]

def scalar (c : ZMod p) (n : ℕ) : ZMod p := if n=0 then c else 0

theorem scalar_mul_index (c : ZMod p) (f : ℕ → ZMod p) (n : ℕ) :
    hurwitzMul p (scalar c) f n = c*f n := by
  unfold hurwitzMul
  rw [Finset.sum_eq_single (0,n)]
  · simp [scalar]
  · intro ij h ne
    have e := Finset.mem_antidiagonal.mp h
    have nz : ij.1 ≠ 0 := fun z => ne (Prod.ext z (by omega))
    simp [scalar,nz]
  · simp

instance : Zero (Hurwitz p) := ⟨⟨0⟩⟩
instance : One (Hurwitz p) := ⟨⟨scalar 1⟩⟩
instance : Add (Hurwitz p) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
instance : Neg (Hurwitz p) := ⟨fun f => ⟨-f.coeff⟩⟩
instance : Mul (Hurwitz p) := ⟨fun f g => ⟨hurwitzMul p f.coeff g.coeff⟩⟩

instance : CommRing (Hurwitz p) := CommRing.ofMinimalAxioms
  (fun f g h => Hurwitz.ext (add_assoc f.coeff g.coeff h.coeff))
  (fun f => Hurwitz.ext (zero_add f.coeff))
  (fun f => Hurwitz.ext (neg_add_cancel f.coeff))
  (fun f g h => Hurwitz.ext (funext (mul_assoc_index f.coeff g.coeff h.coeff)))
  (fun f g => Hurwitz.ext (funext (mul_comm_index f.coeff g.coeff)))
  (fun f => Hurwitz.ext (funext fun n => (scalar_mul_index 1 f.coeff n).trans (one_mul _)))
  (fun f g h => Hurwitz.ext (funext (mul_add_index f.coeff g.coeff h.coeff)))

def constants : ZMod p →+* Hurwitz p where
  toFun c := ⟨scalar c⟩
  map_one' := rfl
  map_zero' := Hurwitz.ext (funext fun n => by change scalar (0:ZMod p) n=0; simp [scalar])
  map_add' c b := Hurwitz.ext (funext fun n => by
    change scalar (c+b) n = scalar c n + scalar b n
    by_cases h : n=0 <;> simp [scalar,h])
  map_mul' c b := Hurwitz.ext (funext fun n => by
    change scalar (c*b) n = hurwitzMul p (scalar c) (scalar b) n
    rw [scalar_mul_index]
    by_cases h : n=0 <;> simp [scalar,h])

instance : Algebra (ZMod p) (Hurwitz p) := constants.toAlgebra

instance : CharP (Hurwitz p) p where
  cast_eq_zero_iff n := by
    have inject : Function.Injective (constants (p := p)) := fun a b h => by
      simpa [constants,scalar] using congrArg (fun f : Hurwitz p => f.coeff 0) h
    rw [← map_natCast (constants (p := p)), ← map_zero (constants (p := p)), inject.eq_iff]
    exact ZMod.natCast_eq_zero_iff _ _

/-- The coefficient shift is the derivation on Hurwitz series. -/
def derivative : Derivation ℤ (Hurwitz p) (Hurwitz p) where
  toLinearMap := (show Hurwitz p →+ Hurwitz p from {
    toFun := fun f => ⟨shift f.coeff⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }).toIntLinearMap
  map_one_eq_zero' := Hurwitz.ext (funext fun n => by change scalar 1 (n+1)=0; simp [scalar])
  leibniz' f g := Hurwitz.ext (funext fun n => by
    change hurwitzMul p f.coeff g.coeff (n+1) =
      hurwitzMul p f.coeff (shift g.coeff) n + hurwitzMul p g.coeff (shift f.coeff) n
    rw [mul_succ_index, mul_comm_index g.coeff (shift f.coeff)])

theorem derivative_surjective : Function.Surjective (derivative (p := p)) :=
  fun f => ⟨⟨fun n => Nat.casesOn n 0 f.coeff⟩,rfl⟩

theorem pow_coeff (v : Hurwitz p) (k i : ℕ) :
    (v^k).coeff i = hurwitzPow p v.coeff k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change hurwitzMul p v.coeff (v^k).coeff i = hurwitzMul p v.coeff (hurwitzPow p v.coeff k) i
    rw [show (v^k).coeff = hurwitzPow p v.coeff k from funext ih]

theorem derivative_iter_coeff (v : Hurwitz p) (k i : ℕ) :
    (derivative^[k] v).coeff i = v.coeff (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (derivative^[k] v).coeff (i+1) = _
    rw [ih, show i+1+k=i+(k+1) by omega]

/-- Frobenius kills every Hurwitz series of zero constant coefficient. -/
theorem pow_prime_eq_zero (v : Hurwitz p) (v₀ : v.coeff 0=0) (hp : p.Prime) : v^p=0 := by
  have flat : derivative (v^p)=0 := by
    simp [Derivation.leibniz_pow, nsmul_eq_mul]
  apply Hurwitz.ext
  funext n
  cases n with
  | zero =>
    have c (k : ℕ) : (v^k).coeff 0=(v.coeff 0)^k := by
      induction k with
      | zero => simp only [pow_zero]; change (if (0:ℕ)=0 then (1:ZMod p) else 0)=1; simp
      | succ k ih =>
        rw [pow_succ', pow_succ' (v.coeff 0)]
        exact (mul_zero_index v.coeff (v^k).coeff).trans (congrArg _ ih)
    change (v^p).coeff 0=0
    simp [c,v₀,hp.ne_zero]
  | succ n => exact congrArg (fun f : Hurwitz p => f.coeff n) flat

/-- All columns of the p-th iterate of v∂ vanish in rows below hp+2
when v starts in degree two and p=2h+1. -/
theorem weighted_derivative_pow_order (p h : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (v f : Hurwitz p) (v₀ : v.coeff 0=0) (v₁ : v.coeff 1=0)
    (i : ℕ) (hi : i<h*p+2) : (((v • derivative : Derivation ℤ _ _)^[p] f).coeff i)=0 := by
  obtain ⟨x,dx⟩ := derivative_surjective (1 : Hurwitz p)
  rw [restricted_derivation derivative v x dx p hp f,
    restricted_derivation_coefficient derivative derivative_surjective v p hp,
    pow_prime_eq_zero v v₀ hp, zero_mul, zero_add, neg_mul]
  change -hurwitzMul p (v*(derivative^[p-1] (v^(p-1)))).coeff (derivative f).coeff i = 0
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  have order := hurwitz_differential_product_order p h hp ph v.coeff v₀ v₁ ij.1 (by omega)
  have E : (derivative^[p-1] (v^(p-1))).coeff =
      fun j => hurwitzPow p v.coeff (p-1) (j+(p-1)) := by
    funext j
    rw [derivative_iter_coeff, pow_coeff]
  change _ * hurwitzMul p v.coeff (derivative^[p-1] (v^(p-1))).coeff ij.1 * _ = 0
  rw [E, order, mul_zero, zero_mul]

end Hurwitz
end EveryIntegerSubstitutionMatrixHasPThPower
