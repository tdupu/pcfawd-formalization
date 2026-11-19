/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianProperDouble
public import Pcf.PaperP.EtalePCF
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Product morphisms over a field

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, the ambient map
is doubling on a product of proper group schemes. This module transfers
properness to the product and finite or étale properties of factor
endomorphisms to their product map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace

namespace Pcf.PaperP.AbelianProductMorphisms

set_option linter.style.haveILetI false

universe u

variable {S : Scheme.{u}} (A B : Over S)

/-- A product of proper schemes over the same base is proper over that base. -/
theorem isProper_product [IsProper A.hom] [IsProper B.hom] :
    IsProper (A ⊗ B).hom := by
  change IsProper (pullback.fst A.hom B.hom ≫ A.hom)
  infer_instance

variable {A B} (f : A ⟶ B) (C : Over S)

/-- The first-factor product map is the base change of its factor map. -/
theorem isPullback_whiskerRight :
    IsPullback (pullback.fst A.hom C.hom) (f ▷ C).left f.left
      (pullback.fst B.hom C.hom) := by
  let e : pullback A.hom C.hom ≅
      pullback f.left (pullback.fst B.hom C.hom) :=
    ((pullbackRightPullbackFstIso B.hom C.hom f.left).trans
      (pullback.congrHom f.w rfl)).symm
  apply IsPullback.of_iso_pullback (CommSq.mk (by simp)) e
  · simp [e]
  · apply pullback.hom_ext
    · simp [e]
    · simp [e]

/-- The second-factor product map is the base change of its factor map. -/
theorem isPullback_whiskerLeft :
    IsPullback (pullback.snd C.hom A.hom) (C ◁ f).left f.left
      (pullback.snd C.hom B.hom) := by
  let e : pullback C.hom A.hom ≅
      pullback f.left (pullback.snd C.hom B.hom) :=
    ((pullbackSymmetry _ _).trans
      ((pullbackLeftPullbackSndIso C.hom B.hom f.left).trans
        (pullback.congrHom rfl f.w))).symm
  apply IsPullback.of_iso_pullback (CommSq.mk (by simp)) e
  · simp [e]
  · apply pullback.hom_ext
    · simp [e]
    · simp [e]

/-- Any morphism property stable under composition and base change passes
from two over-base maps to their product map. -/
theorem property_tensorHom (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    {C D : Over S} (f : A ⟶ B) (g : C ⟶ D)
    (hf : P f.left) (hg : P g.left) : P (f ⊗ₘ g).left := by
  have hf' : P (f ▷ C).left :=
    P.of_isPullback (isPullback_whiskerRight f C) hf
  have hg' : P (B ◁ g).left :=
    P.of_isPullback (isPullback_whiskerLeft g B) hg
  rw [tensorHom_def, Over.comp_left]
  exact P.comp_mem _ _ hf' hg'

/-- The product of two finite over-base morphisms is finite. -/
theorem isFinite_tensorHom {C D : Over S} (f : A ⟶ B) (g : C ⟶ D)
    [IsFinite f.left] [IsFinite g.left] : IsFinite (f ⊗ₘ g).left :=
  property_tensorHom (P := @IsFinite) f g inferInstance inferInstance

/-- The product of two étale over-base morphisms is étale. -/
theorem etale_tensorHom {C D : Over S} (f : A ⟶ B) (g : C ⟶ D)
    [Etale f.left] [Etale g.left] : Etale (f ⊗ₘ g).left := by
  haveI : Etale (f ▷ C).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Etale) (isPullback_whiskerRight f C) inferInstance
  haveI : Etale (B ◁ g).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Etale) (isPullback_whiskerLeft g B) inferInstance
  rw [tensorHom_def, Over.comp_left]
  infer_instance

/-- The product of two surjective over-base morphisms is surjective. -/
theorem surjective_tensorHom {C D : Over S} (f : A ⟶ B) (g : C ⟶ D)
    [Surjective f.left] [Surjective g.left] : Surjective (f ⊗ₘ g).left := by
  haveI : Surjective (f ▷ C).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Surjective) (isPullback_whiskerRight f C) inferInstance
  haveI : Surjective (B ◁ g).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Surjective) (isPullback_whiskerLeft g B) inferInstance
  rw [tensorHom_def, Over.comp_left]
  infer_instance

variable (k : Type u) [Field k]
variable (G H : Over (Spec (.of k))) [GrpObj G] [GrpObj H]

/-- Doubling of a product is finite if doubling is finite on each factor. -/
theorem isFinite_doubleMap_product
    [IsFinite (AbelianDouble.doubleMap k G).left]
    [IsFinite (AbelianDouble.doubleMap k H).left] :
    IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left := by
  rw [AbelianDouble.doubleMap_prod]
  exact isFinite_tensorHom (AbelianDouble.doubleMap k G) (AbelianDouble.doubleMap k H)

/-- Doubling of a product is étale if doubling is étale on each factor. -/
theorem etale_doubleMap_product
    [Etale (AbelianDouble.doubleMap k G).left]
    [Etale (AbelianDouble.doubleMap k H).left] :
    Etale (AbelianDouble.doubleMap k (G ⊗ H)).left := by
  rw [AbelianDouble.doubleMap_prod]
  exact etale_tensorHom (AbelianDouble.doubleMap k G) (AbelianDouble.doubleMap k H)

/-- Surjectivity of factor doubling maps transfers to product doubling. -/
theorem surjective_doubleMap_product
    [Surjective (AbelianDouble.doubleMap k G).left]
    [Surjective (AbelianDouble.doubleMap k H).left] :
    Surjective (AbelianDouble.doubleMap k (G ⊗ H)).left := by
  rw [AbelianDouble.doubleMap_prod]
  exact surjective_tensorHom (AbelianDouble.doubleMap k G) (AbelianDouble.doubleMap k H)

/-- Finite étaleness of factor doubling maps transfers to the actual
product doubling morphism. -/
theorem finite_etale_doubleMap_product
    [IsFinite (AbelianDouble.doubleMap k G).left]
    [IsFinite (AbelianDouble.doubleMap k H).left]
    [Etale (AbelianDouble.doubleMap k G).left]
    [Etale (AbelianDouble.doubleMap k H).left] :
    IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left ∧
      Etale (AbelianDouble.doubleMap k (G ⊗ H)).left :=
  ⟨isFinite_doubleMap_product k G H, etale_doubleMap_product k G H⟩

/-- The product of two commutative group objects is commutative. -/
theorem isCommMonObj_product [IsCommMonObj G] [IsCommMonObj H] :
    IsCommMonObj (G ⊗ H) := by
  constructor
  apply CartesianMonoidalCategory.hom_ext
  · simp only [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.mul_comp,
      braiding_hom_fst, braiding_hom_snd]
    rw [mul_comm]
  · simp only [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.mul_comp,
      braiding_hom_fst, braiding_hom_snd]
    rw [mul_comm]

instance (priority := 900) [IsCommMonObj G] [IsCommMonObj H] :
    IsCommMonObj (G ⊗ H) := isCommMonObj_product k G H

/-- If doubling is étale on both factors, every doubling iterate on their
product is étale. -/
theorem etale_doubleIter_product
    [Etale (AbelianDouble.doubleMap k G).left]
    [Etale (AbelianDouble.doubleMap k H).left] (r : ℕ) :
    Etale (AbelianTranslationIterate.doubleIter k (G ⊗ H) r).left := by
  letI : Etale (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    etale_doubleMap_product k G H
  induction r with
  | zero =>
      simp only [AbelianTranslationIterate.doubleIter_zero, Over.id_left]
      infer_instance
  | succ r ih =>
      letI : Etale (AbelianTranslationIterate.doubleIter k (G ⊗ H) r).left := ih
      rw [AbelianTranslationIterate.doubleIter_succ, Over.comp_left]
      infer_instance

/-- Finite étaleness of both factor doubling maps passes to every product
doubling iterate. This does not calculate its degree. -/
theorem finite_etale_doubleIter_product
    [IsFinite (AbelianDouble.doubleMap k G).left]
    [IsFinite (AbelianDouble.doubleMap k H).left]
    [Etale (AbelianDouble.doubleMap k G).left]
    [Etale (AbelianDouble.doubleMap k H).left] (r : ℕ) :
    IsFinite (AbelianTranslationIterate.doubleIter k (G ⊗ H) r).left ∧
      Etale (AbelianTranslationIterate.doubleIter k (G ⊗ H) r).left := by
  letI : IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    isFinite_doubleMap_product k G H
  exact ⟨AbelianTorsionFinite.isFinite_doubleIter k (G ⊗ H) r,
    etale_doubleIter_product k G H r⟩

/-- The product doubling map is PCF in the manuscript's normalized sense
when the factor doubling maps are finite, étale, and surjective and the
product meets the usual normality and Noetherian hypotheses. -/
theorem isSeparableNormalizedPCF_doubleMap_product
    [CharZero k] [IsIntegral (G ⊗ H).left] [IsNormalScheme (G ⊗ H).left]
    [IsLocallyNoetherian (G ⊗ H).left] [NoetherianSpace (G ⊗ H).left]
    [LocallyOfFiniteType (G ⊗ H).hom]
    [IsFinite (AbelianDouble.doubleMap k G).left]
    [IsFinite (AbelianDouble.doubleMap k H).left]
    [Etale (AbelianDouble.doubleMap k G).left]
    [Etale (AbelianDouble.doubleMap k H).left]
    [Surjective (AbelianDouble.doubleMap k G).left]
    [Surjective (AbelianDouble.doubleMap k H).left] :
    letI : IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left :=
      isFinite_doubleMap_product k G H
    letI : Surjective (AbelianDouble.doubleMap k (G ⊗ H)).left :=
      surjective_doubleMap_product k G H
    Pcf.IsSeparableNormalizedPCF k (G ⊗ H).hom
      (AbelianDouble.doubleMap k (G ⊗ H)).left := by
  letI : IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    isFinite_doubleMap_product k G H
  letI : Etale (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    etale_doubleMap_product k G H
  letI : Surjective (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    surjective_doubleMap_product k G H
  exact Pcf.PaperP.isSeparableNormalizedPCF_of_etale_charZero k (G ⊗ H).hom _

variable [IsAlgClosed k] [IsCommMonObj G] [IsCommMonObj H]
variable [IsProper G.hom] [IsProper H.hom]
variable [IsFinite (AbelianDouble.doubleMap k G).left]
variable [IsFinite (AbelianDouble.doubleMap k H).left]

/-- Finite doubling on proper commutative factors gives finite rational
`2^r`-torsion on their product. -/
theorem finite_torsion_product (r : ℕ) :
    Finite (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ H) (2 ^ r)).ker := by
  letI : IsProper (G ⊗ H).hom := isProper_product G H
  letI : IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    isFinite_doubleMap_product k G H
  exact AbelianTorsionFinite.finite_torsion_of_finite_double k (G ⊗ H) r

/-- Under finite factor doubling, the inverse image of a periodic integral
effective divisor support on the product is the union of its rational
torsion translates, as an equality of underlying scheme-point sets. -/
theorem periodic_divisor_support_product_preimage_eq_iUnion
    (r : ℕ) (P : Pcf.SchemeDivisorPoint (G ⊗ H).left)
    (hP : (AbelianTranslationIterate.doubleIter k (G ⊗ H) r).left ''
        closure ({P.1} : Set (G ⊗ H).left) =
          closure ({P.1} : Set (G ⊗ H).left)) :
    (AbelianTranslationIterate.doubleIter k (G ⊗ H) r).left ⁻¹'
        closure ({P.1} : Set (G ⊗ H).left) =
      ⋃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ H) (2 ^ r)).ker,
        (AbelianTranslation.translate k (G ⊗ H) (a : _)).hom.left ''
          closure ({P.1} : Set (G ⊗ H).left) := by
  letI : IsProper (G ⊗ H).hom := isProper_product G H
  letI : IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    isFinite_doubleMap_product k G H
  exact AbelianClosedPointDecomposition.periodic_divisor_support_preimage_eq_iUnion
    k (G ⊗ H) r P hP

end Pcf.PaperP.AbelianProductMorphisms
