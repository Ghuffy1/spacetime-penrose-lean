import JSPPenrose.EndPhysicalLaw

/-! Rigidity from the original surface equations and the first-order static end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space}

variable {R : Potentials d} {c : X → SpatialPoint} {ψ : SpatialPoint → X}

open EmbeddedSurface ContinuousLinearMap
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T} {ν : SpatialTangent (Y.map p)}

variable {n : ∀ p : T, SpatialTangent (Y.map p)} {σ : T → Bool}

variable [T2Space X] [T2Space T] [CompactSpace T]
  {a b : T → ℝ} {W : SurfaceVectorField T}

def FaceAtlas (Y : EmbeddedSurface X T) (n : ∀ p, SpatialTangent (Y.map p))
    (S : Slice P) (i : M → X) :=
  ∀ x ∉ (𝓡∂ 3).interior X, ∃ (D : Patch S) (c : X → SpatialPoint) (view : SpatialPoint → T),
    D.FaceView i x c Y n view

lemma FaceAtlas.trace (H : FaceAtlas Y n S i) (O : Restriction S R i)
    (L : SignedSurface Y R n σ m) (h : FaceTest.Tests Y d (R.u ∘ Y.map) a W b) :
    SignedFaces S i m := by
  intro x hx
  obtain ⟨D,c,v,hv⟩ := H x hx
  exact ⟨D,c,_,_,hv.placed,hv.boundary O L h⟩

end Patch

namespace Restriction
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {d : SmoothInitialData X}
variable {R : Potentials d} (O : Restriction S R i)

include O in
omit [T2Space X] in
lemma end_limit (E : Static.EndData P m (comap i (cocompact X)))
    (he : ∀ᶠ x in cocompact X, x ∈ Set.range i) :
    Tendsto R.N (cocompact X) (𝓝 1) := by
  have hh : map i (comap i (cocompact X)) = cocompact X :=
    (map_comap _ i).trans (inf_eq_left.mpr (le_principal_iff.mpr he))
  rw [← hh,tendsto_map'_iff]
  have ht := E.lapse.pow 2
  rw [one_pow] at ht
  exact ht.congr' (Eventually.of_forall fun y => (O.norm y).symm)

open EmbeddedSurface
variable [PreconnectedSpace X] [NoncompactSpace X]
  {T : Type*} [TopologicalSpace T] [T2Space T] [ChartedSpace SurfacePoint T]
  [IsManifold (𝓡 2) ∞ T] [CompactSpace T]
  {Y : EmbeddedSurface X T} {a b : T → ℝ} {W : SurfaceVectorField T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool}

include O in
theorem physical_rigidity (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (hn : ∀ x, 0 ≤ R.N x)
    (hi : Set.range i = (𝓡∂ 3).interior X ∩ {x | 0 < R.N x})
    (ht : S.twistFree) (E : Static.EndData P m (comap i (cocompact X)))
    (he : ∀ᶠ x in cocompact X, x ∈ Set.range i)
    (H : Patch.FaceAtlas Y n S i) (L : Patch.SignedSurface Y R n σ m)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a W b) :
    ∃ A, Patch.Realizes d m A := by
  have B : PositiveRegion S R i m :=
    ⟨O,hm,hu,hn,hi,O.end_limit E he,ht,H.trace O L h⟩
  exact B.end_rigidity E

end Restriction
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
