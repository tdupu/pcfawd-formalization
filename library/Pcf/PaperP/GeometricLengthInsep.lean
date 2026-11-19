/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.GeometricLengthLocal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The geometric length of a residue extension is its inseparable degree

The paragraph following `def:geometric-length` in `paper-p.tex` reads
`[κ(D) : κ(E)]₍insep₎` as a length after base change to a perfect closure of
`κ(E)`. This module proves the residue-field case. Let `L/K` be a finite field
extension and `Ω/K` a purely inseparable extension with `Ω` perfect (for
instance a perfect closure of `K`). Then `R = Ω ⊗[K] L` is a local ring
(`GeometricLengthLocal`) and

* its residue field has degree `[L : K]₍sep₎` over `Ω`
  (`finrank_residueField_eq_finSepDegree`), and
* its length as a module over itself is `[L : K]₍insep₎`
  (`length_self_eq_finInsepDegree`).

The proof counts `Ω`-embeddings into an algebraic closure of `Ω`, then divides
`ℓ_Ω(R) = [L : K]` by the residue degree using
`IsLocalRing.length_restrictScalars`. Perfection of `Ω` is necessary: for
`Ω = K` the self-length is `1`.

The ramification index `e` of the source formula, and the identification of
the fibre `O_{A,D}/m_E O_{A,D}` with an `e`-step extension of `κ(D)`, are not
treated here.
-/

@[expose] public section

open scoped TensorProduct
open IsLocalRing

namespace Pcf.PaperP.GeometricLengthInsep

universe u

variable (K L Ω : Type u) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [IsPurelyInseparable K Ω]

/-- Each element of `Ω ⊗[K] L` is nilpotent or a unit. -/
theorem isNilpotent_or_isUnit (x : Ω ⊗[K] L) : IsNilpotent x ∨ IsUnit x := by
  let e := (Algebra.TensorProduct.comm K Ω L).toRingEquiv
  rcases GeometricLengthLocal.isNilpotent_or_isUnit K L Ω (e x) with h | h
  · left; simpa using h.map e.symm
  · right; simpa using h.map e.symm

instance isLocalRing : IsLocalRing (Ω ⊗[K] L) := by
  have : Nontrivial (Ω ⊗[K] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K Ω L
      (algebraMap K Ω).injective (algebraMap K L).injective
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have hna : IsNilpotent a := (isNilpotent_or_isUnit K L Ω a).resolve_right ha
  have hnb : IsNilpotent b := (isNilpotent_or_isUnit K L Ω b).resolve_right hb
  exact ((Commute.all a b).isNilpotent_add hna hnb).not_isUnit

instance isLocalHom : IsLocalHom (algebraMap Ω (Ω ⊗[K] L)) :=
  ⟨fun x hx => by
    by_contra h
    rw [isUnit_iff_ne_zero, not_not] at h
    subst h
    simp at hx⟩

/-- An `Ω`-algebra map from `Ω ⊗[K] L` to a field kills the maximal ideal. -/
noncomputable def residueAlgHomEquiv (E : Type u) [Field E] [Algebra Ω E] :
    (ResidueField (Ω ⊗[K] L) →ₐ[Ω] E) ≃ (Ω ⊗[K] L →ₐ[Ω] E) where
  toFun g := g.comp (Ideal.Quotient.mkₐ Ω (maximalIdeal (Ω ⊗[K] L)))
  invFun f := Ideal.Quotient.liftₐ (maximalIdeal (Ω ⊗[K] L)) f fun x hx => by
    have hn : IsNilpotent x := (isNilpotent_or_isUnit K L Ω x).resolve_right
      ((mem_maximalIdeal x).mp hx)
    exact (hn.map f).eq_zero
  left_inv g := Ideal.Quotient.algHom_ext Ω (by ext; rfl)
  right_inv f := by ext; rfl

variable [Module.Finite K L]

/-- After perfect base change the residue field has degree `[L : K]₍sep₎`. -/
theorem finrank_residueField_eq_finSepDegree [PerfectField Ω] :
    Module.finrank Ω (ResidueField (Ω ⊗[K] L)) = Field.finSepDegree K L := by
  let E := AlgebraicClosure Ω
  have : Module.Finite Ω (Ω ⊗[K] L) := Module.Finite.base_change K Ω L
  have : Module.Finite Ω (ResidueField (Ω ⊗[K] L)) :=
    .of_surjective (Ideal.Quotient.mkₐ Ω (maximalIdeal (Ω ⊗[K] L))).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable Ω (ResidueField (Ω ⊗[K] L)) := inferInstance
  rw [← AlgHom.card Ω (ResidueField (Ω ⊗[K] L)) E, Fintype.card_eq_nat_card,
    Nat.card_congr ((residueAlgHomEquiv K L Ω E).trans (AlgHom.liftEquiv K Ω L E).symm),
    Field.finSepDegree_eq_of_isAlgClosed K L E]

/-- Source reading of `def:geometric-length` for a residue extension: after
base change to a perfect `Ω` purely inseparable over `K`, the local ring
`Ω ⊗[K] L` has length `[L : K]₍insep₎` over itself. -/
theorem length_self_eq_finInsepDegree [PerfectField Ω] :
    Module.length (Ω ⊗[K] L) (Ω ⊗[K] L) = (Field.finInsepDegree K L : ℕ∞) := by
  have : Module.Finite Ω (Ω ⊗[K] L) := Module.Finite.base_change K Ω L
  have : IsArtinianRing (Ω ⊗[K] L) := IsArtinianRing.of_finite Ω (Ω ⊗[K] L)
  have : IsNoetherian (Ω ⊗[K] L) (Ω ⊗[K] L) := isNoetherian_of_tower Ω inferInstance
  have h1 := IsLocalRing.length_restrictScalars Ω (Ω ⊗[K] L) (Ω ⊗[K] L)
  rw [Module.length_eq_finrank Ω (Ω ⊗[K] L), Module.finrank_baseChange,
    ← (Module.length_eq_of_surjective (S := Ω) (R := ResidueField Ω)
      (M := ResidueField (Ω ⊗[K] L)) (residue_surjective)),
    Module.length_eq_finrank, finrank_residueField_eq_finSepDegree,
    ← Field.finSepDegree_mul_finInsepDegree] at h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Module.length_ne_top (R := Ω ⊗[K] L) (M := Ω ⊗[K] L))
  rw [← hn] at h1 ⊢
  have h1' : Field.finSepDegree K L * Field.finInsepDegree K L = n * Field.finSepDegree K L := by
    exact_mod_cast h1
  have hpos : 0 < Field.finSepDegree K L := Nat.pos_of_ne_zero (NeZero.ne _)
  have : n = Field.finInsepDegree K L := by
    rw [mul_comm] at h1'
    exact (Nat.eq_of_mul_eq_mul_right hpos h1').symm
  rw [this]

end Pcf.PaperP.GeometricLengthInsep
