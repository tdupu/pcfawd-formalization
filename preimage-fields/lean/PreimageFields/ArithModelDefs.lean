/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithDefs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Ring-level objects of the arithmetic model (`latex/preimage-fields.tex` l.457–536)

The arithmetic part of the proof of `thm:ramification` is formalized at ring level. `Wₙ` is
affine (finite over the affine `V ∖ {a} = Spec C[1/t]`), so it is recorded by its ring of
global sections `curveWRing φ j t n = Γ(Wₙ)`, a `C`-algebra; `Ṽₙ` is `Spec` of the integral
closure of `C` in `Γ(Wₙ)` (`Scheme.Hom.normalizationObjIso`).

For a subring `O ⊆ K` (in the proof `O = R_S = R[1/s]`):

* `CurveModel O C t` — the data `A`, `𝒱 = Spec A`, `𝒟 = Spec A/tA` of "One arithmetic model"
  (l.474–481): a finitely generated `O`-subalgebra `A ⊆ C` containing `t`, with `K·A = C` (in
  the form: `C` is the localization of `A` at `O ∖ {0}`), and `B = A/tA` finite étale over `O`.
* `CurveModel.EtaleModel M E` — a finite étale model over `𝒱 ∖ 𝒟 = Spec A[1/t]` of an
  algebra `E` over `C`: a finite étale `A[1/t]`-algebra `F` with `E = F ⊗_O K` (in the form:
  `E` is the localization of `F` at `O ∖ {0}`), compatibly with `A → C → E`.
* `primeResidueAlgebra` — the `K`-algebra structure of the residue field of a prime of the
  integral closure of `C` in `E`, through `C`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

/-! ### `Γ(Wₙ)` -/

section CurveWRing

variable {X : Scheme.{u}} {C : Type u} [CommRing C]

/-- `Γ(Wₙ)`, the ring of global sections of `Wₙ = X ×_{φⁿ,X,j} (V ∖ {a})`. -/
noncomputable def curveWRing (φ : X ⟶ X) (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) : Type u :=
  Γ(curveW φ j t n, ⊤)

noncomputable instance (φ : X ⟶ X) (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) :
    CommRing (curveWRing φ j t n) :=
  inferInstanceAs (CommRing Γ(curveW φ j t n, ⊤))

/-- `Γ(Wₙ)` as a `C`-algebra, through `curveWHom : Wₙ → V = Spec C`. -/
noncomputable instance curveWRing.algebra (φ : X ⟶ X) (j : Spec (.of C) ⟶ X) (t : C)
    (n : ℕ) : Algebra C (curveWRing φ j t n) :=
  ((curveWHom φ j t n).appTop.hom.comp (Scheme.ΓSpecIso (.of C)).inv.hom).toAlgebra

end CurveWRing

/-! ### Models over a subring `O` of `K` -/

section Model

variable (O : Type u) {K : Type u} (C : Type u) [CommRing O] [Field K] [CommRing C]
  [Algebra O K] [Algebra K C] [Algebra O C] [IsScalarTower O K C]

/-- **The relative curve `𝒱 = Spec A` with divisor `𝒟 = V(t)`** (l.474–481): a finitely
generated `O`-subalgebra `A ⊆ C` containing `t`, whose localization at `O ∖ {0}` is `C`
(`𝒱 ×_O K = V`), such that `B = A/tA` is finite étale over `O`. -/
structure CurveModel (t : C) where
  /-- The ring `A` of the model `𝒱 = Spec A`. -/
  A : Subalgebra O C
  t_mem : t ∈ A
  fg : A.FG
  isLocalization : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors O)) C
  finite : Module.Finite O (A ⧸ Ideal.span {(⟨t, t_mem⟩ : A)})
  etale : Algebra.Etale O (A ⧸ Ideal.span {(⟨t, t_mem⟩ : A)})

variable {O C} {t : C}

/-- `t` as an element of `A`. -/
abbrev CurveModel.t' (M : CurveModel O C t) : M.A := ⟨t, M.t_mem⟩

/-- **A finite étale model over `𝒱 ∖ 𝒟`** (l.483–496) of a `C`-algebra `E`: a finite étale
`A[1/t]`-algebra `F` and a ring map `ι : F → E` compatible with `A → C → E`, exhibiting `E` as
the localization of `F` at (the image of) `O ∖ {0}`, i.e. `E = F ⊗_O K`. -/
structure CurveModel.EtaleModel (M : CurveModel O C t) (E : Type u) [CommRing E]
    [Algebra C E] where
  /-- The ring of the model. -/
  F : Type u
  [commRing : CommRing F]
  [algebra : Algebra (Localization.Away M.t') F]
  finite : Module.Finite (Localization.Away M.t') F
  etale : Algebra.Etale (Localization.Away M.t') F
  /-- The map to `E` (generic fibre). -/
  ι : F →+* E
  compat : (ι.comp (algebraMap (Localization.Away M.t') F)).comp
      (algebraMap M.A (Localization.Away M.t')) = (algebraMap C E).comp (algebraMap M.A C)
  isLocalization : letI := ι.toAlgebra
    IsLocalization ((nonZeroDivisors O).map ((algebraMap (Localization.Away M.t') F).comp
      ((algebraMap M.A (Localization.Away M.t')).comp (algebraMap O M.A)))) E

attribute [instance] CurveModel.EtaleModel.commRing CurveModel.EtaleModel.algebra

end Model

/-! ### Residue fields of primes of the integral closure -/

section Residue

variable (K : Type u) {C E : Type u} [Field K] [CommRing C] [CommRing E] [Algebra K C]
  [Algebra C E]

/-- The `K`-algebra structure on the residue field of a prime `P` of the integral closure of
`C` in `E`, through `K → C → integralClosure C E → κ(P)`. -/
@[instance_reducible]
noncomputable def primeResidueAlgebra (P : Ideal (integralClosure C E)) [P.IsPrime] :
    Algebra K P.ResidueField :=
  (((algebraMap (integralClosure C E) P.ResidueField).comp
    (algebraMap C (integralClosure C E))).comp (algebraMap K C)).toAlgebra

end Residue

end PreimageFields
