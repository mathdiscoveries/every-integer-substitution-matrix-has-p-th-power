/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzDerivation
public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzLinear
public import EveryIntegerSubstitutionMatrixHasPThPower.QuadraticDerivation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open MvPolynomial

/-- Truncated Hurwitz algebra `Ā_{< p^2} = H_ℤ / (p H_ℤ + I_{p^2})`, represented on the
divided-power basis `ē_0, …, ē_{p^2 - 1}` over `ZMod p`. -/
@[ext] structure TruncHurwitz (p : ℕ) where
  coeff : Fin (p * p) → ZMod p

namespace TruncHurwitz

variable {p : ℕ}

def proj (f : Hurwitz p) : TruncHurwitz p :=
  ⟨fun i => f.coeff i.val⟩

def lift (f : TruncHurwitz p) : Hurwitz p :=
  ⟨fun n => if h : n < p * p then f.coeff ⟨n, h⟩ else 0⟩

theorem proj_lift (f : TruncHurwitz p) : proj (lift f) = f := by
  ext i
  simp [proj, lift]

theorem proj_mul_congr (f₁ f₂ g₁ g₂ : Hurwitz p)
    (hf : proj f₁ = proj f₂) (hg : proj g₁ = proj g₂) :
    proj (f₁ * g₁) = proj (f₂ * g₂) := by
  ext i
  change hurwitzMul p f₁.coeff g₁.coeff i.val = hurwitzMul p f₂.coeff g₂.coeff i.val
  unfold hurwitzMul
  apply Finset.sum_congr rfl
  intro uv huv
  have hsum := Finset.mem_antidiagonal.mp huv
  have h1 : uv.1 < p * p := by have := i.isLt; omega
  have h2 : uv.2 < p * p := by have := i.isLt; omega
  have hf1 : f₁.coeff uv.1 = f₂.coeff uv.1 := congrArg (fun x => x.coeff ⟨uv.1, h1⟩) hf
  have hg2 : g₁.coeff uv.2 = g₂.coeff uv.2 := congrArg (fun x => x.coeff ⟨uv.2, h2⟩) hg
  rw [hf1, hg2]

instance : Zero (TruncHurwitz p) := ⟨proj 0⟩
instance : One (TruncHurwitz p) := ⟨proj 1⟩
instance : Add (TruncHurwitz p) := ⟨fun f g => proj (lift f + lift g)⟩
instance : Neg (TruncHurwitz p) := ⟨fun f => proj (-lift f)⟩
instance : Mul (TruncHurwitz p) := ⟨fun f g => proj (lift f * lift g)⟩

theorem proj_zero : proj (0 : Hurwitz p) = 0 := rfl
theorem proj_one : proj (1 : Hurwitz p) = 1 := rfl

theorem proj_add (f g : Hurwitz p) : proj (f + g) = proj f + proj g := by
  ext i
  change f.coeff i.val + g.coeff i.val = (lift (proj f)).coeff i.val + (lift (proj g)).coeff i.val
  simp [proj, lift]

theorem proj_neg (f : Hurwitz p) : proj (-f) = -proj f := by
  ext i
  change -(f.coeff i.val) = -((lift (proj f)).coeff i.val)
  simp [proj, lift]

theorem proj_mul (f g : Hurwitz p) : proj (f * g) = proj f * proj g :=
  proj_mul_congr f (lift (proj f)) g (lift (proj g))
    (proj_lift (proj f)).symm (proj_lift (proj g)).symm

instance : CommRing (TruncHurwitz p) := CommRing.ofMinimalAxioms
  (fun a b c => by
    rw [← proj_lift a, ← proj_lift b, ← proj_lift c, ← proj_add, ← proj_add, ← proj_add,
      ← proj_add, add_assoc])
  (fun a => by rw [← proj_lift a, ← proj_zero, ← proj_add, zero_add])
  (fun a => by rw [← proj_lift a, ← proj_neg, ← proj_add, neg_add_cancel, proj_zero])
  (fun a b c => by
    rw [← proj_lift a, ← proj_lift b, ← proj_lift c, ← proj_mul, ← proj_mul, ← proj_mul,
      ← proj_mul, mul_assoc])
  (fun a b => by
    rw [← proj_lift a, ← proj_lift b, ← proj_mul, ← proj_mul, mul_comm])
  (fun a => by rw [← proj_lift a, ← proj_one, ← proj_mul, one_mul])
  (fun a b c => by
    rw [← proj_lift a, ← proj_lift b, ← proj_lift c, ← proj_add, ← proj_mul, ← proj_mul,
      ← proj_mul, ← proj_add, mul_add])

/-- Projection ring homomorphism `Hurwitz p →+* TruncHurwitz p`. -/
def projHom : Hurwitz p →+* TruncHurwitz p where
  toFun := proj
  map_one' := proj_one
  map_zero' := proj_zero
  map_add' := proj_add
  map_mul' := proj_mul

instance : Algebra (ZMod p) (TruncHurwitz p) :=
  (projHom.comp (Hurwitz.constants (p := p))).toAlgebra

theorem add_coeff (u v : TruncHurwitz p) (i : Fin (p * p)) :
    (u + v).coeff i = u.coeff i + v.coeff i := by
  change (lift u).coeff i.val + (lift v).coeff i.val = u.coeff i + v.coeff i
  simp [lift]

theorem smul_coeff (c : ZMod p) (u : TruncHurwitz p) (i : Fin (p * p)) :
    (c • u).coeff i = c * u.coeff i := by
  rw [Algebra.smul_def]
  have h : algebraMap (ZMod p) (TruncHurwitz p) c * u =
      proj (Hurwitz.constants c * lift u) := by
    rw [proj_mul, proj_lift]; rfl
  rw [h]
  change hurwitzMul p (Hurwitz.scalar c) (lift u).coeff i.val = c * u.coeff i
  rw [Hurwitz.scalar_mul_index]
  simp [lift]

/-- Basis vector `ē_k` in `TruncHurwitz p` for `k < p^2`. -/
def eBar (k : Fin (p * p)) : TruncHurwitz p :=
  ⟨fun i => if i = k then 1 else 0⟩

theorem eBar_eq_proj (k : Fin (p * p)) :
    eBar k = projHom ⟨fun n => if n = k.val then 1 else 0⟩ := by
  ext i
  simp only [eBar, projHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, proj]
  by_cases h : i = k
  · subst h; simp
  · have hne : i.val ≠ k.val := fun e => h (Fin.ext e)
    simp [h, hne]

theorem eBar_mul (_hp : p.Prime) (a b : Fin (p * p)) (hab : a.val + b.val < p * p) :
    eBar a * eBar b = ((a.val + b.val).choose a.val : ZMod p) • eBar ⟨a.val + b.val, hab⟩ := by
  rw [eBar_eq_proj, eBar_eq_proj, ← map_mul]
  ext i
  rw [smul_coeff]
  change hurwitzMul p (fun n => if n = a.val then 1 else 0)
    (fun n => if n = b.val then 1 else 0) i.val =
    ((a.val + b.val).choose a.val : ZMod p) * (if i = ⟨a.val + b.val, hab⟩ then 1 else 0)
  unfold hurwitzMul
  by_cases hi : i = ⟨a.val + b.val, hab⟩
  · subst hi
    rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (a.val, b.val)]
    · simp
    · intro uv huv hne
      have hs := Finset.mem_antidiagonal.mp huv
      by_cases ha : uv.1 = a.val
      · have hb : uv.2 ≠ b.val := fun e => hne (Prod.ext ha e)
        simp [ha, hb]
      · simp [ha]
    · simp
  · rw [ite_eq_right hi, mul_zero]
    apply Finset.sum_eq_zero
    intro uv huv
    have hs := Finset.mem_antidiagonal.mp huv
    by_cases ha : uv.1 = a.val
    · have hb : uv.2 ≠ b.val := by
        intro hb; exact hi (Fin.ext (by dsimp; omega))
      simp [ha, hb]
    · simp [ha]

theorem eBar_one_pow (hp : p.Prime) (r : ℕ) (hr : r < p) :
    eBar (p := p) ⟨1, by have := hp.two_le; nlinarith⟩ ^ r =
      (r.factorial : ZMod p) • eBar (p := p) ⟨r, by have := hp.two_le; nlinarith⟩ := by
  induction r with
  | zero =>
    ext i
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul, eBar]
    change (if i.val = 0 then (1 : ZMod p) else 0) = if i = ⟨0, _⟩ then 1 else 0
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (congrArg Fin.val e))]
  | succ r ih =>
    have hrp : r < p := by omega
    rw [pow_succ, ih hrp, smul_mul_assoc,
      eBar_mul hp ⟨r, by have := hp.two_le; nlinarith⟩ ⟨1, by have := hp.two_le; nlinarith⟩
        (by have := hp.two_le; nlinarith),
      smul_smul, Nat.choose_symm_add, Nat.choose_one_right]
    congr 1
    simp only [Nat.factorial_succ, Nat.cast_mul, mul_comm]

theorem eBar_prime_pow (hp : p.Prime) (t : ℕ) (ht : t < p) :
    eBar (p := p) ⟨p, by have := hp.two_le; nlinarith⟩ ^ t =
      (t.factorial : ZMod p) • eBar (p := p) ⟨t * p, by nlinarith⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction t with
  | zero =>
    ext i
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul, eBar, zero_mul]
    change (if i.val = 0 then (1 : ZMod p) else 0) = if i = ⟨0, _⟩ then 1 else 0
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (congrArg Fin.val e))]
  | succ t ih =>
    have htp : t < p := by omega
    have hsum_eq : t * p + p = (t + 1) * p := by ring
    rw [pow_succ, ih htp, smul_mul_assoc,
      eBar_mul hp ⟨t * p, by nlinarith⟩ ⟨p, by have := hp.two_le; nlinarith⟩ (by nlinarith),
      smul_smul]
    have hchoose : ((t * p + p).choose (t * p) : ZMod p) = ((t + 1 : ℕ) : ZMod p) := by
      rw [hsum_eq, ← Nat.choose_symm (by nlinarith : t * p ≤ (t + 1) * p),
        show (t + 1) * p - t * p = p by omega]
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := (t + 1) * p) (k := p)
      rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hp.pos, Nat.mod_self, Nat.div_self hp.pos,
        Nat.choose_zero_right, Nat.choose_one_right, one_mul] at hluc
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hluc
    rw [hchoose]
    congr 1
    · rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    · exact congrArg eBar (Fin.ext hsum_eq)

theorem eBar_monomial (hp : p.Prime) (t r : ℕ) (ht : t < p) (hr : r < p) :
    eBar (p := p) ⟨1, by have := hp.two_le; nlinarith⟩ ^ r *
      eBar (p := p) ⟨p, by have := hp.two_le; nlinarith⟩ ^ t =
      ((r.factorial * t.factorial : ℕ) : ZMod p) • eBar (p := p) ⟨t * p + r, by nlinarith⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [eBar_one_pow hp r hr, eBar_prime_pow hp t ht, smul_mul_smul_comm,
    eBar_mul hp ⟨r, by have := hp.two_le; nlinarith⟩ ⟨t * p, by nlinarith⟩ (by nlinarith),
    smul_smul]
  have hluc : ((r + t * p).choose r : ZMod p) = 1 := by
    rw [add_comm]
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := t * p + r) (k := r)
    rw [Nat.mul_comm t p, Nat.mul_add_mod, Nat.mul_add_div hp.pos, Nat.mod_eq_of_lt hr,
      Nat.div_eq_of_lt hr, Nat.choose_self, Nat.choose_zero_right, mul_one] at hl
    simpa [Nat.mul_comm] using (ZMod.natCast_eq_natCast_iff _ 1 p).mpr hl
  rw [hluc, mul_one]
  congr 1
  · rw [Nat.cast_mul]
  · exact congrArg eBar (Fin.ext (add_comm r (t * p)))

theorem eBar_pow_prime_zero (hp : p.Prime) (k : Fin (p * p)) (hk : 0 < k.val) :
    eBar k ^ p = 0 := by
  rw [eBar_eq_proj, ← map_pow]
  have h0 : (⟨fun n => if n = k.val then (1 : ZMod p) else 0⟩ : Hurwitz p).coeff 0 = 0 := by
    simp [hk.ne]
  rw [Hurwitz.pow_prime_eq_zero _ h0 hp, map_zero]

end TruncHurwitz

/-- Quotient polynomial ring `B = 𝔽_p[X, Y] / (X^p, Y^p)`. -/
abbrev TruncPoly2 (p : ℕ) :=
  MvPolynomial (Fin 2) (ZMod p) ⧸
    Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ p, MvPolynomial.X (1 : Fin 2) ^ p} :
      Set (MvPolynomial (Fin 2) (ZMod p)))

/-- **Lemma 12 (Truncated model).** For every prime `p`, there is a ring isomorphism
`B := 𝔽_p[X, Y] / (X^p, Y^p) ≃+* Ā_{< p^2}` sending `X ↦ ē_1`, `Y ↦ ē_p`, and
`(r! t!)⁻¹ X^r Y^t ↦ ē_{t p + r}` for `0 ≤ r, t < p`. -/
theorem truncatedHurwitz_ringEquiv (p : ℕ) (hp : p.Prime) :
    ∃ Φ : TruncPoly2 p ≃+* TruncHurwitz p,
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
        TruncHurwitz.eBar ⟨1, by have := hp.two_le; nlinarith⟩ ∧
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
        TruncHurwitz.eBar ⟨p, by have := hp.two_le; nlinarith⟩ ∧
      ∀ (t r : ℕ) (ht : t < p) (hr : r < p),
        Φ (Ideal.Quotient.mk _
          (MvPolynomial.C (((r.factorial * t.factorial : ℕ) : ZMod p)⁻¹) *
            MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t)) =
          TruncHurwitz.eBar ⟨t * p + r, by nlinarith⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) :=
    Ideal.span {MvPolynomial.X 0 ^ p, MvPolynomial.X 1 ^ p}
  let x1 : TruncHurwitz p := TruncHurwitz.eBar ⟨1, by have := hp.two_le; nlinarith⟩
  let xp : TruncHurwitz p := TruncHurwitz.eBar ⟨p, by have := hp.two_le; nlinarith⟩
  let ev : MvPolynomial (Fin 2) (ZMod p) →+* TruncHurwitz p :=
    MvPolynomial.eval₂Hom (algebraMap (ZMod p) (TruncHurwitz p))
      (fun i => if i = 0 then x1 else xp)
  have hker : I ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · change ev (MvPolynomial.X 0 ^ p) = 0
      simp only [ev, map_pow, eval₂Hom_X', ↓reduceIte]
      exact TruncHurwitz.eBar_pow_prime_zero hp ⟨1, by have := hp.two_le; nlinarith⟩ Nat.one_pos
    · change ev (MvPolynomial.X 1 ^ p) = 0
      simp only [ev, map_pow, eval₂Hom_X', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact TruncHurwitz.eBar_pow_prime_zero hp ⟨p, by have := hp.two_le; nlinarith⟩ hp.pos
  let fbar : TruncPoly2 p →+* TruncHurwitz p := Ideal.Quotient.lift I ev hker
  have hfX : fbar (Ideal.Quotient.mk I (MvPolynomial.X 0)) = x1 := by
    change ev (MvPolynomial.X 0) = x1
    simp [ev]
  have hfY : fbar (Ideal.Quotient.mk I (MvPolynomial.X 1)) = xp := by
    change ev (MvPolynomial.X 1) = xp
    simp [ev, show (1 : Fin 2) ≠ 0 by decide]
  have hmon : ∀ (t r : ℕ) (ht : t < p) (hr : r < p),
      fbar (Ideal.Quotient.mk I
        (MvPolynomial.C (((r.factorial * t.factorial : ℕ) : ZMod p)⁻¹) *
          MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t)) =
        TruncHurwitz.eBar ⟨t * p + r, by nlinarith⟩ := by
    intro t r ht hr
    have hfac_ne : ((r.factorial * t.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_mul, hp.dvd_factorial, hp.dvd_factorial]
      omega
    change ev (MvPolynomial.C _ * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t) = _
    simp only [ev, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    rw [mul_assoc, TruncHurwitz.eBar_monomial hp t r ht hr, ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ hfac_ne, one_smul]
  -- Construct the two-sided inverse explicitly as a map `TruncHurwitz p → TruncPoly2 p`.
  let gfun : TruncHurwitz p → TruncPoly2 p := fun u =>
    ∑ i : Fin (p * p),
      Ideal.Quotient.mk I
        (MvPolynomial.C (u.coeff i * (((i.val % p).factorial * (i.val / p).factorial : ℕ) : ZMod p)⁻¹) *
          MvPolynomial.X 0 ^ (i.val % p) * MvPolynomial.X 1 ^ (i.val / p))
  have hright : Function.RightInverse gfun fbar := by
    intro u
    dsimp only [gfun]
    rw [map_sum]
    ext j
    have hterm : ∀ i : Fin (p * p),
        fbar (Ideal.Quotient.mk I
          (MvPolynomial.C (u.coeff i *
            (((i.val % p).factorial * (i.val / p).factorial : ℕ) : ZMod p)⁻¹) *
            MvPolynomial.X 0 ^ (i.val % p) * MvPolynomial.X 1 ^ (i.val / p))) =
          u.coeff i • TruncHurwitz.eBar i := by
      intro i
      have hdiv : i.val / p < p := Nat.div_lt_of_lt_mul i.isLt
      have hmod : i.val % p < p := Nat.mod_lt _ hp.pos
      have hre : (i.val / p) * p + i.val % p = i.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i.val p
      have hsplit : (MvPolynomial.C (u.coeff i *
          (((i.val % p).factorial * (i.val / p).factorial : ℕ) : ZMod p)⁻¹) *
          MvPolynomial.X (0 : Fin 2) ^ (i.val % p) * MvPolynomial.X (1 : Fin 2) ^ (i.val / p)) =
          MvPolynomial.C (u.coeff i) *
            (MvPolynomial.C (((i.val % p).factorial * (i.val / p).factorial : ℕ) : ZMod p)⁻¹ *
              MvPolynomial.X (0 : Fin 2) ^ (i.val % p) * MvPolynomial.X (1 : Fin 2) ^ (i.val / p)) := by
        rw [map_mul]; ring
      rw [hsplit, map_mul, map_mul, hmon (i.val / p) (i.val % p) hdiv hmod]
      have hC : fbar (Ideal.Quotient.mk I (MvPolynomial.C (u.coeff i))) =
          algebraMap (ZMod p) (TruncHurwitz p) (u.coeff i) := by
        change ev (MvPolynomial.C (u.coeff i)) = _
        simp [ev]
      rw [hC, ← Algebra.smul_def, show (⟨(i.val / p) * p + i.val % p, _⟩ : Fin (p * p)) = i from
        Fin.ext hre]
    simp_rw [hterm]
    have hcoeff_sum : (∑ i : Fin (p * p), u.coeff i • TruncHurwitz.eBar i).coeff j =
        ∑ i : Fin (p * p), (u.coeff i • TruncHurwitz.eBar i).coeff j := by
      have : ∀ s : Finset (Fin (p * p)), (∑ i ∈ s, u.coeff i • TruncHurwitz.eBar i).coeff j =
          ∑ i ∈ s, (u.coeff i • TruncHurwitz.eBar i).coeff j := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, TruncHurwitz.add_coeff, ih]
      exact this Finset.univ
    rw [hcoeff_sum, Finset.sum_eq_single j]
    · rw [TruncHurwitz.smul_coeff]; simp [TruncHurwitz.eBar]
    · intro i _ hij
      rw [TruncHurwitz.smul_coeff]; simp [TruncHurwitz.eBar, Ne.symm hij]
    · simp
  have hleft : Function.LeftInverse gfun fbar := by
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction P using MvPolynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, map_add]
      have hgadd : ∀ u v : TruncHurwitz p, gfun (u + v) = gfun u + gfun v := by
        intro u v
        dsimp only [gfun]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change Ideal.Quotient.mk I _ = _
        rw [← map_add]
        congr 1
        rw [TruncHurwitz.add_coeff, add_mul, map_add]
        ring
      rw [hgadd, h₁, h₂]
    | monomial d c =>
      let r := d 0
      let t := d 1
      have hmon_eq : MvPolynomial.monomial d c =
          MvPolynomial.C c * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        ring
      rw [hmon_eq]
      by_cases hrt : r < p ∧ t < p
      · rcases hrt with ⟨hr, ht⟩
        have hval : fbar (Ideal.Quotient.mk I
            (MvPolynomial.C c * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t)) =
            (c * ((r.factorial * t.factorial : ℕ) : ZMod p)) •
              TruncHurwitz.eBar ⟨t * p + r, by nlinarith⟩ := by
          change ev _ = _
          simp only [ev, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide]
          rw [mul_assoc, TruncHurwitz.eBar_monomial hp t r ht hr, ← Algebra.smul_def, smul_smul]
        rw [hval]
        let idx : Fin (p * p) := ⟨t * p + r, by nlinarith⟩
        dsimp only [gfun]
        rw [Finset.sum_eq_single idx]
        · have hfac_ne : ((r.factorial * t.factorial : ℕ) : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_mul, hp.dvd_factorial, hp.dvd_factorial]
            omega
          have hc_idx : ((c * ((r.factorial * t.factorial : ℕ) : ZMod p)) •
              TruncHurwitz.eBar idx).coeff idx =
              c * ((r.factorial * t.factorial : ℕ) : ZMod p) := by
            rw [TruncHurwitz.smul_coeff]; simp [TruncHurwitz.eBar]
          have hmod : idx.val % p = r := by
            dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          have hdiv : idx.val / p = t := by
            dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]
          rw [hc_idx, hmod, hdiv, mul_inv_cancel_right₀ hfac_ne]
        · intro i _ hi
          have hc_i : ((c * ((r.factorial * t.factorial : ℕ) : ZMod p)) •
              TruncHurwitz.eBar idx).coeff i = 0 := by
            rw [TruncHurwitz.smul_coeff]; simp [TruncHurwitz.eBar, hi]
          rw [hc_i, zero_mul, map_zero, zero_mul, zero_mul, map_zero]
        · simp
      · -- Either `r ≥ p` or `t ≥ p`, so the monomial lies in `I = (X^p, Y^p)`.
        have hmem : MvPolynomial.C c * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t ∈ I := by
          rcases not_and_or.mp hrt with hr | ht
          · push Not at hr
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
            rw [hk, pow_add]
            have hX : MvPolynomial.X (0 : Fin 2) ^ p ∈ I := Ideal.subset_span (Or.inl rfl)
            have hmul : (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ k *
                MvPolynomial.X (1 : Fin 2) ^ t) * MvPolynomial.X (0 : Fin 2) ^ p ∈ I :=
              Ideal.mul_mem_left I _ hX
            convert hmul using 1
            ring
          · push Not at ht
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
            rw [hk, pow_add]
            have hY : MvPolynomial.X (1 : Fin 2) ^ p ∈ I := Ideal.subset_span (Or.inr rfl)
            have hmul : (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ r *
                MvPolynomial.X (1 : Fin 2) ^ k) * MvPolynomial.X (1 : Fin 2) ^ p ∈ I :=
              Ideal.mul_mem_left I _ hY
            convert hmul using 1
            ring
        have hq0 : Ideal.Quotient.mk I
            (MvPolynomial.C c * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [hq0, map_zero]
        dsimp only [gfun]
        apply Finset.sum_eq_zero
        intro i _
        have h0 : (0 : TruncHurwitz p).coeff i = 0 := rfl
        rw [h0, zero_mul, map_zero, zero_mul, zero_mul, map_zero]
  refine ⟨RingEquiv.ofBijective fbar ⟨hleft.injective, hright.surjective⟩, hfX, hfY, hmon⟩

/-- Weight filtration `F_w` on `Fin (p*p) → ZMod p`: elements supported on rows of Hurwitz
weight at least `w`. -/
def weightFiltration (p w : ℕ) : AddSubgroup (Fin (p * p) → ZMod p) where
  carrier := {u | ∀ i : Fin (p * p), hurwitzWeight p i.val < w → u i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  neg_mem' ha i hi := by simp [ha i hi]

/-- **Lemma 13 (Leading term of `δ = φ̄ - id` and its powers).**
On `Ā_{< p^2}` (rows `< p^2`), let `δ = (J_{p^2} mod p) - I` be the displacement of the
substitution endomorphism and `E = hurwitzLeading p (p^2) (a 2) (a p)` be the weight-`+1`
derivation `G ∂_X` in the divided-power basis. Then for every `w`, every `u ∈ F_w`, and every
`k ≥ 0`:
(1) `δ(u) - E(u) ∈ F_{w+2}`, and
(2) `δ^[k](u) - E^[k](u) ∈ F_{w+k+1}`. -/
theorem subst_delta_agree_mod_weight (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    let M : Matrix (Fin (p * p)) (Fin (p * p)) (ZMod p) :=
      (substMatrix a (p * p)).map (Int.cast : ℤ → ZMod p)
    let δMat : Matrix (Fin (p * p)) (Fin (p * p)) (ZMod p) := M - 1
    let EMat : Matrix (Fin (p * p)) (Fin (p * p)) (ZMod p) :=
      hurwitzLeading p (p * p) (a 2) (a p)
    let δ : (Fin (p * p) → ZMod p) →+ (Fin (p * p) → ZMod p) :=
      (Matrix.mulVecLin δMat).toAddMonoidHom
    let E : (Fin (p * p) → ZMod p) →+ (Fin (p * p) → ZMod p) :=
      (Matrix.mulVecLin EMat).toAddMonoidHom
    (∀ w u, u ∈ weightFiltration p w → δ u - E u ∈ weightFiltration p (w + 2)) ∧
    (∀ w k u, u ∈ weightFiltration p w → δ^[k] u - E^[k] u ∈ weightFiltration p (w + k + 1)) := by
  intro M δMat EMat δ E
  have hstrictδ : ∀ i j : Fin (p * p), hurwitzWeight p i.val ≤ hurwitzWeight p j.val →
      δMat i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; simp [δMat, M, substMatrix, partialBell_diag]
    · have hz := partialBell_zero_of_weight p hp a j.val j.isLt i.val
        (fun e => heq (Fin.ext e)) hij
      simpa [δMat, M, Matrix.one_apply_ne heq, substMatrix] using hz
  have hstrictE : ∀ i j : Fin (p * p), hurwitzWeight p i.val ≤ hurwitzWeight p j.val →
      EMat i j = 0 := by
    intro i j hij
    have hne : hurwitzWeight p i.val ≠ hurwitzWeight p j.val + 1 := by omega
    simp [EMat, hurwitzLeading, hne]
  have hagree_mat : ∀ i j : Fin (p * p), hurwitzWeight p i.val = hurwitzWeight p j.val + 1 →
      δMat i j = EMat i j := by
    intro i j hw
    have hne : i ≠ j := fun e => by simp [e] at hw
    by_cases hpos : 0 < j.val
    · simp only [δMat, M, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply_ne hne, sub_zero,
        substMatrix, Matrix.of_apply, EMat, hurwitzLeading, hpos, true_and, hw, ↓reduceIte]
      by_cases hlt : j.val < i.val
      · rw [partialBell_linear_of_weight p hp a j.val j.isLt i.val hlt hw.le hpos]
        by_cases h0 : (i.val.choose (j.val - 1) : ZMod p) = 0
        · simp [h0]
        rcases first_weight_block_size p i.val j.val hp hpos hlt hw.le h0 with h2 | hp'
        · simp [show i.val = j.val + 1 by omega]
        · by_cases heq : i.val = j.val + 1
          · simp [heq]
          · rw [ite_eq_right heq, ite_eq_left (show i.val = j.val + (p - 1) by omega), hp']
      · have hlt' : i.val < j.val := by have := fun e => hne (Fin.ext e); omega
        rw [partialBell_zero_of_lt a _ _ hlt']
        simp [show i.val ≠ j.val + 1 by omega, show i.val ≠ j.val + (p - 1) by
          have := hp.two_le; omega]
    · have hj0 : j.val = 0 := by omega
      have hi_ne : i.val ≠ 0 := fun e => hne (Fin.ext (e.trans hj0.symm))
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
      simp [δMat, M, Matrix.one_apply_ne hne, substMatrix, EMat, hurwitzLeading, hj0, hs,
        partialBell]
  have hraisesδ : ∀ w u, u ∈ weightFiltration p w → δ u ∈ weightFiltration p (w + 1) := by
    intro w u hu i hi
    change Matrix.mulVec δMat u i = 0
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : hurwitzWeight p j.val < w
    · rw [hu j hj, mul_zero]
    · rw [hstrictδ i j (by omega), zero_mul]
  have hraisesE : ∀ w u, u ∈ weightFiltration p w → E u ∈ weightFiltration p (w + 1) := by
    intro w u hu i hi
    change Matrix.mulVec EMat u i = 0
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : hurwitzWeight p j.val < w
    · rw [hu j hj, mul_zero]
    · rw [hstrictE i j (by omega), zero_mul]
  have hagree : ∀ w u, u ∈ weightFiltration p w → δ u - E u ∈ weightFiltration p (w + 2) := by
    intro w u hu i hi
    change Matrix.mulVec δMat u i - Matrix.mulVec EMat u i = 0
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : hurwitzWeight p j.val < w
    · rw [hu j hj, mul_zero, mul_zero, sub_self]
    · rcases lt_or_eq_of_le (show hurwitzWeight p i.val ≤ hurwitzWeight p j.val + 1 by omega) with
        hlt | heq
      · rw [hstrictδ i j (by omega), hstrictE i j (by omega), zero_mul, sub_self]
      · rw [hagree_mat i j heq, sub_self]
  exact ⟨hagree, fun w k u hu =>
    iterate_agree_mod_weight (weightFiltration p) δ E hraisesδ hraisesE hagree w k u hu⟩

end EveryIntegerSubstitutionMatrixHasPThPower
