import JSPPenrose.KIDSeamSymmetric

/-! Boundary version of the tangent-extension bracket in SurfaceConnectionProjection, using smooth cutoff coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.KIDSeam
open SmoothFlow Twist Moments RestCorrection EmbeddedSurface SmoothInitialData FiberBundle
open scoped RealInnerProductSpace
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M} {x : M} {f : M → ℝ}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

theorem tangent_bracket (surface : EmbeddedSurface M S)
    (d : SmoothInitialData M) {point : S}
    (first second : SurfaceVectorField S) (ambientFirst ambientSecond : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other)) :
    VectorField.mlieBracket (𝓡∂ 3) ambientFirst ambientSecond (surface.map point) =
      surface.differential point (VectorField.mlieBracket (𝓡 2) first second point) := by
  obtain ⟨U⟩ := Moments.Local.window (surface.map point)
  have hU := U.near.self_of_nhds
  refine Eq.trans (hU.frame _).symm (Eq.trans ?_ (hU.frame _))
  refine Finset.sum_congr rfl fun index _ => ?_
  congr 1
  let coordinate := U.slot index
  have hcoordinate := U.slot_reg index (surface.map point)
  have hscalar := bracket (f:=coordinate) d (surface.map point) (U.slot_reg index)
    (hambientFirst.mdifferentiableAt (by simp)) (hambientSecond.mdifferentiableAt (by simp))
  rw [surface.secondScalarDerivative_of_tangent_extensions coordinate first second
      ambientFirst ambientSecond (hcoordinate.of_le (by simp)) hambientSecond hfirstEqual.self_of_nhds hsecondEqual,
    surface.secondScalarDerivative_of_tangent_extensions coordinate second first
      ambientSecond ambientFirst (hcoordinate.of_le (by simp)) hambientFirst hsecondEqual.self_of_nhds hfirstEqual]
    at hscalar
  have hsurface := surfaceScalarLieBracket_apply (coordinate ∘ surface.map) first second
    ((hcoordinate.comp point surface.smoothEmbedding.contMDiff.contMDiffAt).of_le (by simp)) hfirst hsecond
  have hchain := mvfderiv_comp_apply point (hcoordinate.mdifferentiableAt (by simp))
    (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (VectorField.mlieBracket (𝓡 2) first second point)
  have hequal : mvfderiv (I := 𝓡∂ 3) coordinate (surface.map point)
      (VectorField.mlieBracket (𝓡∂ 3) ambientFirst ambientSecond (surface.map point)) =
    mvfderiv (I := 𝓡∂ 3) coordinate (surface.map point)
      (surface.differential point (VectorField.mlieBracket (𝓡 2) first second point)) :=
    hscalar.trans (hsurface.symm.trans hchain)
  exact hequal

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
