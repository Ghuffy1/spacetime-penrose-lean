import JSPPenrose.HorizonMinimum
import JSPPenrose.HorizonTraceChart

/-! Recover the original horizon atlas from the two signed boundary laws and the surface variation identity. -/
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

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

open EmbeddedSurface
variable {T : Type*} [TopologicalSpace T] [T2Space T] [ChartedSpace SurfacePoint T]
  [IsManifold (𝓡 2) ∞ T] [CompactSpace T]
  {Y : EmbeddedSurface X T} {a b U : T → ℝ} {V : SurfaceVectorField T}

def LapseTrace (D : Patch S) (U : T → ℝ) : Prop :=
  ∃ view : SpatialPoint → T, ContinuousAt view D.p ∧
    ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = U (view y)

theorem LapseTrace.alternative (h : D.LapseTrace U)
    (ht : FaceTest.Tests Y d U a V b) :
    0 < D.u D.p ∨ ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = 0 := by
  obtain ⟨view,hview,hu⟩ := h
  rcases ht.dichotomy (view D.p) with hh | hh
  · exact Or.inl ((hu.self_of_nhds D.face).symm ▸ hh)
  right
  filter_upwards [hu,hview.eventually hh] with y hy he hx
  exact (hy hx).trans he

def TestedAtlas (S : Slice P) (d : SmoothInitialData X) (m : ℝ) (i : M → X)
    (U : T → ℝ) : Prop :=
  ∀ x ∉ Set.range i, ∃ (D : Patch S) (c : X → SpatialPoint) (ψ : SpatialPoint → X)
    (future : Bool), D.Placed i x c ∧ D.FaceMap c i ψ ∧ D.LapseTrace U ∧
      ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → ∃ ν, D.HorizonLaw (localTensor d c ψ) m future y ν

theorem TestedAtlas.placed (L : TestedAtlas S d m i U) (O : Original S d i)
    (hm : 0 < m) (ht : FaceTest.Tests Y d U a V b) : PlacedAtlas S m i := by
  intro x hx
  obtain ⟨D,c,ψ,f,H,hψ,hl,hs⟩ := L x hx
  have hb : D.BoundaryLaws m f (localTensor d c ψ) :=
    ⟨H.traces O hψ,hs,hl.alternative ht⟩
  exact ⟨D,c,H,hb.branches hm⟩

end Patch

namespace Ambient
open EmbeddedSurface
variable {X T : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace T] [T2Space T] [ChartedSpace SurfacePoint T]
  [IsManifold (𝓡 2) ∞ T] [CompactSpace T]
  {Y : EmbeddedSurface X T} {a b U : T → ℝ} {V : SurfaceVectorField T}
  {d : SmoothInitialData X} [NoncompactSpace X] [SigmaCompactSpace M] [Nonempty M]
  (B : Ambient P X ((1 / (4*m))^2))

theorem tested_rigidity (hm : 0 < m) (J : (cone P (B.calibrate hm)).EuclideanEnd)
    (S : Slice P) (ht : S.twistFree) (O : Patch.Original S d B.j)
    (hv : FaceTest.Tests Y d U a V b) (L : Patch.TestedAtlas S d m B.j U) :
    ∃ A, Patch.Realizes d m A :=
  B.schwarzschild hm J S ht O (L.placed O hm hv)

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
