/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianTorsionFinite
public import Mathlib.Topology.JacobsonSpace

/-!
# Closed-point descent for torsion-translate sets

This module prepares the closed-point route from the rational-point
decomposition to the underlying scheme-point equality in `paper-p.tex`,
Example `ex:periodic-curve-no-divisor`. A locally finite-type scheme over an
algebraically closed field has rational representatives of closed points;
closed subsets of a Jacobson scheme are determined by those points.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace

namespace Pcf.PaperP.AbelianClosedPointDecomposition

set_option linter.style.haveILetI false

/-- Two closed subsets of a Jacobson space agree if they agree on closed
points. -/
theorem closed_eq_of_closed_points {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∩ closedPoints X = B ∩ closedPoints X) : A = B := by
  calc
    A = closure (A ∩ closedPoints X) := (JacobsonSpace.closure_inter_closedPoints hA).symm
    _ = closure (B ∩ closedPoints X) := by rw [h]
    _ = B := JacobsonSpace.closure_inter_closedPoints hB

/-- In a locally quasi-finite scheme morphism, every point over a closed
point is closed: the fibre is discrete and closed. -/
theorem closed_point_of_locallyQuasiFinite_fiber
    {X Y : Scheme} (f : X ⟶ Y) [LocallyQuasiFinite f]
    (x : X) (hy : IsClosed {f x}) : IsClosed {x} := by
  apply isClosed_of_subset_discrete_closed
    (s := {x}) (t := f ⁻¹' {f x})
  · intro y hyx
    change f y = f x
    exact congrArg f (by simpa only [Set.mem_singleton_iff] using hyx)
  · exact f.isDiscrete_preimage_singleton (f x)
  · exact hy.preimage f.continuous

universe u

variable (k : Type u) [Field k] [IsAlgClosed k]
variable (G : Over (Spec (.of k))) [LocallyOfFiniteType G.hom]

/-- A closed point of a locally finite-type group scheme over an
algebraically closed field comes from a rational section. -/
theorem closed_point_has_section (x : G.left) (hx : IsClosed {x}) :
    ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      p.left (IsLocalRing.closedPoint k) = x := by
  let q := (pointEquivClosedPoint G.hom).symm ⟨x, hx⟩
  refine ⟨Over.homMk q.1 q.2, ?_⟩
  have h := (pointEquivClosedPoint G.hom).apply_symm_apply ⟨x, hx⟩
  exact congrArg Subtype.val h

/-- Rational sections whose closed point lies in a chosen set of scheme
points. -/
def rationalSupport (D : Set G.left) :
    Set (𝟙_ (Over (Spec (.of k))) ⟶ G) :=
  {p | p.left (IsLocalRing.closedPoint k) ∈ D}

variable [GrpObj G] [IsCommMonObj G]

/-- For a finite multiplication map over an algebraically closed field,
periodicity of a scheme-point set implies periodicity of its rational
points. Finiteness makes every lift of a closed point closed. -/
theorem rationalSupport_image_eq_of_scheme_periodic
    [IsFinite (AbelianDouble.doubleMap k G).left]
    (r : ℕ) (D : Set G.left)
    (hD : (AbelianTranslationIterate.doubleIter k G r).left '' D = D) :
    (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)) ''
        rationalSupport k G D = rationalSupport k G D := by
  let F := (AbelianTranslationIterate.doubleIter k G r).left
  letI : IsFinite F := AbelianTorsionFinite.isFinite_doubleIter k G r
  ext p
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hqD : q.left (IsLocalRing.closedPoint k) ∈ D := hq
    have hFq : F (q.left (IsLocalRing.closedPoint k)) =
        p.left (IsLocalRing.closedPoint k) := by
      calc
        F (q.left (IsLocalRing.closedPoint k)) =
            (q ≫ AbelianTranslationIterate.doubleIter k G r).left
              (IsLocalRing.closedPoint k) :=
                (Scheme.Hom.comp_apply q.left F _).symm
        _ = (q ^ (2 ^ r)).left (IsLocalRing.closedPoint k) := by
          rw [AbelianTranslationIterate.point_doubleIter]
        _ = p.left (IsLocalRing.closedPoint k) :=
          congrArg (fun z : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦
            z.left (IsLocalRing.closedPoint k)) hqp
    have himage : F (q.left (IsLocalRing.closedPoint k)) ∈ F '' D :=
      ⟨_, hqD, rfl⟩
    rw [hD] at himage
    change p.left (IsLocalRing.closedPoint k) ∈ D
    rw [← hFq]
    exact himage
  · intro hp
    have hpclosed : IsClosed {p.left (IsLocalRing.closedPoint k)} :=
      ((pointEquivClosedPoint G.hom) ⟨p.left, p.w⟩).2
    have hpimage : p.left (IsLocalRing.closedPoint k) ∈ F '' D := by
      rw [hD]
      exact hp
    obtain ⟨d, hd, hdeq⟩ := hpimage
    have hdclosed : IsClosed {d} :=
      closed_point_of_locallyQuasiFinite_fiber F d (by simpa only [hdeq] using hpclosed)
    obtain ⟨q, hq⟩ := closed_point_has_section k G d hdclosed
    have hqpoint : (q ≫ AbelianTranslationIterate.doubleIter k G r).left
        (IsLocalRing.closedPoint k) = p.left (IsLocalRing.closedPoint k) := by
      calc
        (q ≫ AbelianTranslationIterate.doubleIter k G r).left
            (IsLocalRing.closedPoint k) =
          F (q.left (IsLocalRing.closedPoint k)) :=
            Scheme.Hom.comp_apply q.left F _
        _ = F d := congrArg F hq
        _ = p.left (IsLocalRing.closedPoint k) := hdeq
    have hqeq : q ≫ AbelianTranslationIterate.doubleIter k G r = p := by
      apply Over.OverMorphism.ext
      exact ext_of_apply_closedPoint_eq G.hom (q ≫ AbelianTranslationIterate.doubleIter k G r).w
        p.w hqpoint
    refine ⟨q, ?_, ?_⟩
    · change q.left (IsLocalRing.closedPoint k) ∈ D
      rw [hq]
      exact hd
    · change q ^ (2 ^ r) = p
      rw [← AbelianTranslationIterate.point_doubleIter]
      exact hqeq

/-- The rational-point torsion decomposition descends to underlying scheme
points when the divisor support is closed, periodic both as a scheme-point
image and as a rational-point image, and doubling is finite. -/
theorem scheme_point_preimage_eq_iUnion_of_closed_points
    [IsFinite (AbelianDouble.doubleMap k G).left]
    (r : ℕ) (D : Set G.left) (hclosed : IsClosed D)
    (hD : (AbelianTranslationIterate.doubleIter k G r).left '' D = D)
    (hDrat : (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)) ''
        rationalSupport k G D = rationalSupport k G D) :
    (AbelianTranslationIterate.doubleIter k G r).left ⁻¹' D =
      ⋃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (AbelianTranslation.translate k G (a : _)).hom.left '' D := by
  let F := (AbelianTranslationIterate.doubleIter k G r).left
  let K := (powMonoidHom
    (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
  letI : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  letI : Finite K := AbelianTorsionFinite.finite_torsion_of_finite_double k G r
  have hAclosed : IsClosed (F ⁻¹' D) := hclosed.preimage F.continuous
  have hBclosed : IsClosed
      (⋃ a : K, (AbelianTranslation.translate k G (a : _)).hom.left '' D) := by
    apply isClosed_iUnion_of_finite
    intro a
    exact (AbelianTranslation.translate k G (a : _)).hom.left.isClosedMap D hclosed
  apply closed_eq_of_closed_points _ _ hAclosed hBclosed
  ext x
  constructor
  · rintro ⟨hxA, hxclosed⟩
    obtain ⟨p, hp⟩ := closed_point_has_section k G x hxclosed
    have hpx : p ≫ AbelianTranslationIterate.doubleIter k G r ∈
        rationalSupport k G D := by
      change (p ≫ AbelianTranslationIterate.doubleIter k G r).left
        (IsLocalRing.closedPoint k) ∈ D
      have hcomp : (p ≫ AbelianTranslationIterate.doubleIter k G r).left
          (IsLocalRing.closedPoint k) = F x := by
        calc
          (p ≫ AbelianTranslationIterate.doubleIter k G r).left
              (IsLocalRing.closedPoint k) =
            F (p.left (IsLocalRing.closedPoint k)) :=
              Scheme.Hom.comp_apply p.left F _
          _ = F x := congrArg F hp
      rw [hcomp]
      exact hxA
    have hrat := AbelianTorsionDecomposition.rational_point_preimage_eq_iUnion_torsion_translates
      k G r (rationalSupport k G D) hDrat
    have hpxR : p ∈
        ⋃ a : K, (fun q : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦
          q ≫ (AbelianTranslation.translate k G (a : _)).hom) ''
          rationalSupport k G D := by
      rw [← hrat]
      exact hpx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hpxR
    obtain ⟨q, hq, hqp⟩ := ha
    have hqD : q.left (IsLocalRing.closedPoint k) ∈ D := hq
    have hqp' := congrArg
      (fun z : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦
        z.left (IsLocalRing.closedPoint k)) hqp
    have htrans :
        (AbelianTranslation.translate k G (a : _)).hom.left
          (q.left (IsLocalRing.closedPoint k)) = x := by
      calc
        (AbelianTranslation.translate k G (a : _)).hom.left
            (q.left (IsLocalRing.closedPoint k)) =
          (q ≫ (AbelianTranslation.translate k G (a : _)).hom).left
            (IsLocalRing.closedPoint k) :=
              (Scheme.Hom.comp_apply q.left _ _).symm
        _ = p.left (IsLocalRing.closedPoint k) := hqp'
        _ = x := hp
    exact ⟨Set.mem_iUnion.mpr ⟨a, ⟨_, hqD, htrans⟩⟩, hxclosed⟩
  · rintro ⟨hxB, hxclosed⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxB
    obtain ⟨d, hd, hdx⟩ := ha
    have htor : (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) ^ (2 ^ r) = 1 :=
      MonoidHom.mem_ker.mp a.property
    have hfd : d ∈ F ⁻¹' D := by
      have : F d ∈ F '' D := ⟨d, hd, rfl⟩
      change F d ∈ D
      rw [← hD]
      exact this
    have hinv := AbelianTranslationIterate.torsion_preimage_invariant
      k G (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) r htor D
    have htd : d ∈
        (AbelianTranslation.translate k G (a : _)).hom.left ⁻¹' (F ⁻¹' D) := by
      rw [hinv]
      exact hfd
    exact ⟨by rw [← hdx]; exact htd, hxclosed⟩

/-- The underlying point-set decomposition of a periodic closed subset
under finite iterated doubling. Over an algebraically closed field, the
periodicity assumption for rational points follows from scheme-point
periodicity, so no fibre-transitivity hypothesis is needed. -/
theorem scheme_point_preimage_eq_iUnion_of_periodic_closed
    [IsFinite (AbelianDouble.doubleMap k G).left]
    (r : ℕ) (D : Set G.left) (hclosed : IsClosed D)
    (hD : (AbelianTranslationIterate.doubleIter k G r).left '' D = D) :
    (AbelianTranslationIterate.doubleIter k G r).left ⁻¹' D =
      ⋃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (AbelianTranslation.translate k G (a : _)).hom.left '' D :=
  scheme_point_preimage_eq_iUnion_of_closed_points k G r D hclosed hD
    (rationalSupport_image_eq_of_scheme_periodic k G r D hD)

/-- The torsion-translate equality for the support of an actual periodic
integral effective divisor, conditional only on finite doubling for the
ambient group scheme. Equality is of underlying scheme-point sets. -/
theorem periodic_divisor_support_preimage_eq_iUnion
    [IsFinite (AbelianDouble.doubleMap k G).left]
    (r : ℕ) (P : Pcf.SchemeDivisorPoint G.left)
    (hP : (AbelianTranslationIterate.doubleIter k G r).left ''
        closure ({P.1} : Set G.left) = closure ({P.1} : Set G.left)) :
    (AbelianTranslationIterate.doubleIter k G r).left ⁻¹'
        closure ({P.1} : Set G.left) =
      ⋃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (AbelianTranslation.translate k G (a : _)).hom.left ''
          closure ({P.1} : Set G.left) :=
  scheme_point_preimage_eq_iUnion_of_periodic_closed k G r
    (closure ({P.1} : Set G.left)) isClosed_closure hP

end Pcf.PaperP.AbelianClosedPointDecomposition
