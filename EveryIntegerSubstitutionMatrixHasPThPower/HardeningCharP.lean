/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.RestrictedCoefficient
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- Hurwitz (divided-power) series over an arbitrary commutative ring `A`, used to embed
any differential `𝔽_p`-algebra into one with a surjective derivation via the Taylor map. -/
@[ext] structure HurwitzOver (A : Type*) where
  coeff : ℕ → A

namespace HurwitzOver

variable {A : Type*} [CommRing A]

def hmul (f g : ℕ → A) (n : ℕ) : A :=
  ∑ uv ∈ Finset.antidiagonal n, (n.choose uv.1 : A) * f uv.1 * g uv.2

def hshift (f : ℕ → A) (n : ℕ) : A := f (n + 1)

def hscalar (c : A) (n : ℕ) : A := if n = 0 then c else 0

theorem hmul_zero (f g : ℕ → A) : hmul f g 0 = f 0 * g 0 := by
  simp [hmul]

theorem hmul_succ (f g : ℕ → A) (n : ℕ) :
    hmul f g (n + 1) = hmul f (hshift g) n + hmul (hshift f) g n := by
  simp only [hmul, mul_assoc, hshift]
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => f i * g j)]
  congr 1
  apply Finset.sum_congr rfl
  intro ij hij
  have e := Finset.mem_antidiagonal.mp hij
  rw [← Nat.choose_symm (show ij.2 ≤ n by omega), show n - ij.2 = ij.1 by omega]

theorem hshift_hmul (f g : ℕ → A) :
    hshift (hmul f g) = hmul f (hshift g) + hmul (hshift f) g :=
  funext (hmul_succ f g)

theorem hmul_comm (f g : ℕ → A) (n : ℕ) : hmul f g n = hmul g f n := by
  induction n generalizing f g with
  | zero => simp [hmul_zero, mul_comm]
  | succ n ih =>
    rw [hmul_succ, hmul_succ, ih f (hshift g), ih (hshift f) g, add_comm]

theorem hmul_add (f g h : ℕ → A) (n : ℕ) :
    hmul f (g + h) n = hmul f g n + hmul f h n := by
  simp [hmul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem hadd_mul (f g h : ℕ → A) (n : ℕ) :
    hmul (f + g) h n = hmul f h n + hmul g h n := by
  rw [hmul_comm, hmul_add, hmul_comm h f, hmul_comm h g]

theorem hmul_assoc (f g h : ℕ → A) (n : ℕ) :
    hmul (hmul f g) h n = hmul f (hmul g h) n := by
  induction n generalizing f g h with
  | zero => simp [hmul_zero, mul_assoc]
  | succ n ih =>
    rw [hmul_succ, hmul_succ f (hmul g h), hshift_hmul, hshift_hmul,
      hadd_mul, hmul_add, ih, ih, ih, add_assoc]

theorem hscalar_mul (c : A) (f : ℕ → A) (n : ℕ) : hmul (hscalar c) f n = c * f n := by
  unfold hmul
  rw [Finset.sum_eq_single (0, n)]
  · simp [hscalar]
  · intro ij h ne
    have e := Finset.mem_antidiagonal.mp h
    have nz : ij.1 ≠ 0 := fun z => ne (Prod.ext z (by omega))
    simp [hscalar, nz]
  · simp

instance : Zero (HurwitzOver A) := ⟨⟨0⟩⟩
instance : One (HurwitzOver A) := ⟨⟨hscalar 1⟩⟩
instance : Add (HurwitzOver A) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
instance : Neg (HurwitzOver A) := ⟨fun f => ⟨-f.coeff⟩⟩
instance : Mul (HurwitzOver A) := ⟨fun f g => ⟨hmul f.coeff g.coeff⟩⟩

instance : CommRing (HurwitzOver A) := CommRing.ofMinimalAxioms
  (fun f g h => HurwitzOver.ext (add_assoc f.coeff g.coeff h.coeff))
  (fun f => HurwitzOver.ext (zero_add f.coeff))
  (fun f => HurwitzOver.ext (neg_add_cancel f.coeff))
  (fun f g h => HurwitzOver.ext (funext (hmul_assoc f.coeff g.coeff h.coeff)))
  (fun f g => HurwitzOver.ext (funext (hmul_comm f.coeff g.coeff)))
  (fun f => HurwitzOver.ext (funext fun n => (hscalar_mul 1 f.coeff n).trans (one_mul _)))
  (fun f g h => HurwitzOver.ext (funext (hmul_add f.coeff g.coeff h.coeff)))

def scalarHom : A →+* HurwitzOver A where
  toFun c := ⟨hscalar c⟩
  map_one' := rfl
  map_zero' := HurwitzOver.ext (funext fun n => by
    change hscalar (0 : A) n = 0; simp [hscalar])
  map_add' c b := HurwitzOver.ext (funext fun n => by
    change hscalar (c + b) n = hscalar c n + hscalar b n
    by_cases h : n = 0 <;> simp [hscalar, h])
  map_mul' c b := HurwitzOver.ext (funext fun n => by
    change hscalar (c * b) n = hmul (hscalar c) (hscalar b) n
    rw [hscalar_mul]
    by_cases h : n = 0 <;> simp [hscalar, h])

instance (p : ℕ) [Algebra (ZMod p) A] : Algebra (ZMod p) (HurwitzOver A) :=
  (scalarHom.comp (algebraMap (ZMod p) A)).toAlgebra

instance (p : ℕ) [CharP A p] : CharP (HurwitzOver A) p where
  cast_eq_zero_iff n := by
    have hinj : Function.Injective (scalarHom (A := A)) := fun a b h => by
      simpa [scalarHom, hscalar] using congrArg (fun f : HurwitzOver A => f.coeff 0) h
    rw [← map_natCast (scalarHom (A := A)), ← map_zero (scalarHom (A := A)), hinj.eq_iff]
    exact CharP.cast_eq_zero_iff A p n

/-- The coefficient-shift derivation on `HurwitzOver A`. -/
def shiftDeriv : Derivation ℤ (HurwitzOver A) (HurwitzOver A) where
  toLinearMap := (show HurwitzOver A →+ HurwitzOver A from {
    toFun := fun f => ⟨hshift f.coeff⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }).toIntLinearMap
  map_one_eq_zero' := HurwitzOver.ext (funext fun n => by
    change hscalar (1 : A) (n + 1) = 0; simp [hscalar])
  leibniz' f g := HurwitzOver.ext (funext fun n => by
    change hmul f.coeff g.coeff (n + 1) =
      hmul f.coeff (hshift g.coeff) n + hmul g.coeff (hshift f.coeff) n
    rw [hmul_succ, hmul_comm g.coeff (hshift f.coeff)])

theorem shiftDeriv_surjective : Function.Surjective (shiftDeriv (A := A)) :=
  fun f => ⟨⟨fun n => Nat.casesOn n 0 f.coeff⟩, rfl⟩

/-- Iterated Leibniz rule for an arbitrary derivation. -/
theorem iter_leibniz (d : Derivation ℤ A A) (n : ℕ) (a b : A) :
    d^[n] (a * b) =
      ∑ uv ∈ Finset.antidiagonal n, (n.choose uv.1 : A) * d^[uv.1] a * d^[uv.2] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [mul_assoc]
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => d^[i] a * d^[j] b)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro uv huv
    have hsum := Finset.mem_antidiagonal.mp huv
    have hsymm : n.choose uv.2 = n.choose uv.1 := by
      rw [← Nat.choose_symm (show uv.1 ≤ n by omega)]
      congr 1; omega
    rw [show d ((n.choose uv.1 : A) * (d^[uv.1] a * d^[uv.2] b)) =
        (n.choose uv.1 : A) * d (d^[uv.1] a * d^[uv.2] b) by
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]]
    rw [Derivation.leibniz, hsymm]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem iter_add (d : Derivation ℤ A A) (n : ℕ) (a b : A) :
    d^[n] (a + b) = d^[n] a + d^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem iter_zero (d : Derivation ℤ A A) (n : ℕ) : d^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem iter_one (d : Derivation ℤ A A) (n : ℕ) :
    d^[n] 1 = hscalar (1 : A) n := by
  cases n with
  | zero => simp [hscalar]
  | succ n =>
    simp [hscalar, Function.iterate_succ_apply, Derivation.map_one_eq_zero]

/-- The Taylor embedding `a ↦ (d^[n] a)_{n ≥ 0}` from `(A, d)` into `(HurwitzOver A, shiftDeriv)`. -/
def taylorHom (d : Derivation ℤ A A) : A →+* HurwitzOver A where
  toFun a := ⟨fun n => d^[n] a⟩
  map_one' := HurwitzOver.ext (funext (iter_one d))
  map_zero' := HurwitzOver.ext (funext (iter_zero d))
  map_add' a b := HurwitzOver.ext (funext fun n => iter_add d n a b)
  map_mul' a b := HurwitzOver.ext (funext fun n => iter_leibniz d n a b)

theorem shiftDeriv_taylor (d : Derivation ℤ A A) (a : A) :
    shiftDeriv (taylorHom d a) = taylorHom d (d a) := by
  apply HurwitzOver.ext
  funext n
  exact Function.iterate_succ_apply d n a

theorem shiftDeriv_iter_taylor (d : Derivation ℤ A A) (k : ℕ) (a : A) :
    shiftDeriv^[k] (taylorHom d a) = taylorHom d (d^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shiftDeriv_taylor, Function.iterate_succ_apply']

theorem weighted_iter_taylor (d : Derivation ℤ A A) (v : A) (k : ℕ) (a : A) :
    ((taylorHom d v • shiftDeriv : Derivation ℤ (HurwitzOver A) (HurwitzOver A))^[k])
      (taylorHom d a) = taylorHom d ((v • d : Derivation ℤ A A)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    change taylorHom d v * shiftDeriv (taylorHom d _) = taylorHom d (v * d _)
    rw [shiftDeriv_taylor, map_mul]

end HurwitzOver

/-- **Lemma 8 (`p`-th powers of `v ∂`, general commutative `𝔽_p`-algebra).**
Let `A` be any commutative `𝔽_p`-algebra (nilpotents allowed) with an arbitrary derivation `d`,
and let `v ∈ A`, `D = v • d`. Then for every `f ∈ A`:
(1) `D^[p] f = v^p * d^[p] f + (D^[p-1] v) * d f`, and
(2) `D^[p-1] v = ((p - 1)! : ZMod p)⁻¹ • (v * d^[p-1] (v^(p-1)))`
(equivalently `-(v * d^[p-1] (v^(p-1)))` by Wilson's theorem). -/
theorem restricted_derivation_general {A : Type*} [CommRing A]
    (p : ℕ) (hp : p.Prime) [CharP A p] [Algebra (ZMod p) A]
    (d : Derivation ℤ A A) (v : A) :
    (∀ f : A,
      (v • d : Derivation ℤ A A)^[p] f =
        v ^ p * d^[p] f + (v • d : Derivation ℤ A A)^[p - 1] v * d f) ∧
    (v • d : Derivation ℤ A A)^[p - 1] v =
      (((p - 1).factorial : ZMod p)⁻¹) • (v * d^[p - 1] (v ^ (p - 1))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let τ := HurwitzOver.taylorHom d
  let D_H : Derivation ℤ (HurwitzOver A) (HurwitzOver A) := HurwitzOver.shiftDeriv
  obtain ⟨x, hx⟩ := HurwitzOver.shiftDeriv_surjective (A := A) 1
  constructor
  · intro f
    have hpow := restricted_derivation D_H (τ v) x hx p hp (τ f)
    have h0 := congrArg (fun g : HurwitzOver A => g.coeff 0) hpow
    rw [HurwitzOver.weighted_iter_taylor, HurwitzOver.shiftDeriv_iter_taylor,
      HurwitzOver.weighted_iter_taylor, HurwitzOver.shiftDeriv_taylor,
      ← map_pow, ← map_mul, ← map_mul, ← map_add] at h0
    exact h0
  · have hcoeff := restricted_derivation_coefficient D_H
      HurwitzOver.shiftDeriv_surjective (τ v) p hp
    have h0 := congrArg (fun g : HurwitzOver A => g.coeff 0) hcoeff
    rw [HurwitzOver.weighted_iter_taylor, ← map_pow, HurwitzOver.shiftDeriv_iter_taylor,
      ← map_mul, ← map_neg] at h0
    have hneg : (v • d : Derivation ℤ A A)^[p - 1] v = -(v * d^[p - 1] (v ^ (p - 1))) := h0
    rw [hneg, ZMod.wilsons_lemma p, inv_neg, inv_one, neg_smul, one_smul]

end EveryIntegerSubstitutionMatrixHasPThPower
