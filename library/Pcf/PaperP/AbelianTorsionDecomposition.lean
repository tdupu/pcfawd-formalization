/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianTranslationIterate
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Fibres of a group homomorphism as torsion translates

The manuscript's periodic-divisor example uses the equality between an
iterated-doubling preimage and the union of torsion translates of a periodic
divisor. We prove the group-theoretic equality and apply it to rational
points of a commutative group scheme. The latter requires the image of the
chosen rational-point set to equal that set. A further conditional theorem
gives the underlying scheme-point equality from fibre transitivity of the
rational torsion action. That geometric property is still unproved for the
manuscript's abelian product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Pcf.PaperP.AbelianTorsionDecomposition

/-- The full inverse image of an image under a group homomorphism is the
union of the right translates by elements of its kernel. -/
theorem preimage_image_eq_iUnion_ker_right {A B : Type*} [Group A] [Group B]
    (φ : A →* B) (D : Set A) :
    φ ⁻¹' (φ '' D) =
      ⋃ a : φ.ker, (fun d : A ↦ d * (a : A)) '' D := by
  ext x
  constructor
  · rintro ⟨d, hd, hdx⟩
    let a : φ.ker := ⟨d⁻¹ * x, by
      change φ (d⁻¹ * x) = 1
      rw [map_mul, map_inv, hdx, inv_mul_cancel]⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    exact ⟨d, hd, by simp [a]⟩
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨d, hd, hdx⟩ := ha
    change d * (a : A) = x at hdx
    rw [← hdx]
    refine ⟨d, hd, ?_⟩
    have ha : φ (a : A) = 1 := MonoidHom.mem_ker.mp a.property
    simp [map_mul, ha]

/-- If a subset maps onto itself, its inverse image is precisely the union
of its kernel translates. -/
theorem preimage_eq_iUnion_ker_right {A : Type*} [Group A]
    (φ : A →* A) (D : Set A) (hD : φ '' D = D) :
    φ ⁻¹' D = ⋃ a : φ.ker, (fun d : A ↦ d * (a : A)) '' D := by
  calc
    φ ⁻¹' D = φ ⁻¹' (φ '' D) := congrArg (φ ⁻¹' ·) hD.symm
    _ = ⋃ a : φ.ker, (fun d : A ↦ d * (a : A)) '' D :=
      preimage_image_eq_iUnion_ker_right φ D

universe u

variable (k : Type u) [Field k]
variable (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]

/-- A subset of rational points invariant as an image under `2^r` has a
preimage equal to the union of its rational torsion translates. -/
theorem rational_point_preimage_eq_iUnion_torsion_translates
    (r : ℕ) (D : Set (𝟙_ (Over (Spec (.of k))) ⟶ G))
    (hD : (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)) '' D = D) :
    {p | p ≫ AbelianTranslationIterate.doubleIter k G r ∈ D} =
      ⋃ a : (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (fun p : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦
          p ≫ (AbelianTranslation.translate k G (a : _)).hom) '' D := by
  let φ : (𝟙_ (Over (Spec (.of k))) ⟶ G) →*
      (𝟙_ (Over (Spec (.of k))) ⟶ G) := powMonoidHom (2 ^ r)
  have hperiodic : φ '' D = D := hD
  calc
    {p | p ≫ AbelianTranslationIterate.doubleIter k G r ∈ D} = φ ⁻¹' D := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, φ,
        AbelianTranslationIterate.point_doubleIter]
      rfl
    _ = ⋃ a : φ.ker,
        (fun p : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦ p * (a : _)) '' D :=
      preimage_eq_iUnion_ker_right φ D hperiodic
    _ = ⋃ a : φ.ker,
        (fun p : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦
          p ≫ (AbelianTranslation.translate k G (a : _)).hom) '' D := by
      congr 1
      funext a
      congr 1
      funext p
      rw [AbelianTranslation.point_translate]
      simp

/-- The scheme-point version of the torsion-translate equality, conditional
on transitivity of the rational torsion action on every fibre of `[2^r]`.
This is the precise geometric input still needed for the manuscript's
abelian-variety cover. -/
theorem scheme_point_preimage_eq_iUnion_torsion_translates
    (r : ℕ) (D : Set G.left)
    (hD : (AbelianTranslationIterate.doubleIter k G r).left '' D = D)
    (hfiber : ∀ x y : G.left,
      (AbelianTranslationIterate.doubleIter k G r).left x =
        (AbelianTranslationIterate.doubleIter k G r).left y →
      ∃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (AbelianTranslation.translate k G (a : _)).hom.left x = y) :
    (AbelianTranslationIterate.doubleIter k G r).left ⁻¹' D =
      ⋃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (AbelianTranslation.translate k G (a : _)).hom.left '' D := by
  let F := (AbelianTranslationIterate.doubleIter k G r).left
  ext x
  constructor
  · intro hx
    change F x ∈ D at hx
    have hximage : F x ∈ F '' D := by rw [hD]; exact hx
    obtain ⟨d, hd, hdx⟩ := hximage
    obtain ⟨a, ha⟩ := hfiber d x hdx
    exact Set.mem_iUnion.mpr ⟨a, ⟨d, hd, ha⟩⟩
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨d, hd, hdx⟩ := ha
    have htor : (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) ^ (2 ^ r) = 1 := by
      exact MonoidHom.mem_ker.mp a.property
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
    rw [← hdx]
    exact htd

end Pcf.PaperP.AbelianTorsionDecomposition
