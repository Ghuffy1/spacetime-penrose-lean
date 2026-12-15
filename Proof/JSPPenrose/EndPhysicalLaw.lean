import JSPPenrose.EndPhysicalNormal

/-! Recover both signed chart laws from the shift and surface gravity equations on a mixed boundary. -/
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

structure SignedSurface (Y : EmbeddedSurface X T) (R : Potentials d)
    (n : ∀ p, SpatialTangent (Y.map p)) (σ : T → Bool) (m : ℝ) : Prop where
  normal : ∀ p, Y.IsUnitNormalAt d p (n p)
  locally : ∀ p, ∀ᶠ q in 𝓝 p, σ q = σ p
  shift : ∀ p, R.Y (Y.map p) = (sign (σ p) * R.u (Y.map p)) • n p
  gravity : ∀ p, R.force (Y.map p) (n p) = kappa m

structure FaceView (D : Patch S) (i : M → X) (x : X) (c : X → SpatialPoint)
    (Y : EmbeddedSurface X T) (n : ∀ p, SpatialTangent (Y.map p))
    (view : SpatialPoint → T) : Prop where
  placed : D.Placed i x c
  chart : D.FaceMap c i (Y.map ∘ view)
  cont : ContinuousAt view D.p
  face : D.FlatFace Y c (view D.p)
  inward : ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 →
    0 < D.A.t (diff c (Y.map (view z)) (n (view z)))

variable {view : SpatialPoint → T}

theorem FaceView.laws (V : D.FaceView i x c Y n view) (O : Restriction S R i)
    (L : SignedSurface Y R n σ m) :
    ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 → ∃ ν,
      D.HorizonLaw (localTensor d c (Y.map ∘ view)) m (σ (view D.p)) z ν := by
  have hf : ∀ᶠ z in 𝓝 D.p, D.FlatFace Y c (view z) :=
    V.cont.eventually (eventually_eventually_nhds.mpr V.face)
  filter_upwards [V.chart,V.inward,hf,V.cont.eventually (L.locally (view D.p)),
    V.placed.face_values O V.chart,V.placed.restricted_metric O V.chart]
    with z hc hv h hz he hg ht
  have hc' : Coordinate c (Y.map (view z)) := (hc ht).1
  obtain ⟨hu,hX,hd⟩ := he ht
  refine ⟨diff c (Y.map (view z)) (n (view z)),
    h.normal hc' (L.normal _) (hv ht) (hg ht),?_,?_⟩
  · rw [hX,Function.comp_apply,L.shift,map_smul,hz,hu,Function.comp_apply]
  have hj := L.gravity (view z)
  rw [Potentials.force,L.shift,map_smul,smul_apply,smul_eq_mul,hz] at hj
  rw [hd,hu,localTensor,Function.comp_apply,hc'.axes_left]
  exact hj

theorem FaceView.lapse (V : D.FaceView i x c Y n view) (O : Restriction S R i) :
    D.LapseTrace (R.u ∘ Y.map) := by
  refine ⟨view,V.cont,?_⟩
  filter_upwards [V.placed.face_values O V.chart] with z he ht
  exact (he ht).1

variable [T2Space T] [T2Space X] [CompactSpace T]
    {a b : T → ℝ} {W : SurfaceVectorField T}

theorem FaceView.boundary (V : D.FaceView i x c Y n view) (O : Restriction S R i)
    (L : SignedSurface Y R n σ m) (h : FaceTest.Tests Y d (R.u ∘ Y.map) a W b) :
    D.BoundaryLaws m (σ (view D.p)) (localTensor d c (Y.map ∘ view)) :=
  ⟨V.placed.restricted_traces O V.chart,V.laws O L,(V.lapse O).alternative h⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
