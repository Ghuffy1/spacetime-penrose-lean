import JSPPenrose.FarFieldAdmissible
import JSPPenrose.LevelNormalAcceleration
import JSPPenrose.SurfaceHessianRestriction
import JSPPenrose.SurfaceStabilityGap

/-! Hessian symmetry and the action of the bracket at all points, including the boundary. -/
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

omit [T2Space M] in
lemma symmetric_fields (d : SmoothInitialData M) (hf : C∞ f)
    {V W : SpatialVectorField M} (hv : Regular V) (hw : Regular W) (x : M) :
    d.hessianTensor f x (V x) (W x) = d.hessianTensor f x (W x) (V x) := by
  have h (V W : SpatialVectorField M) (hi : Regular V) (hj : Regular W) :
      Continuous (fun y => d.hessianTensor f y (V y) (W y)) :=
    (show C∞ (fun y => d.hessianTensor f y (V y) (W y)) from
      fun y => d.hessianTensor_pairing_smooth (hf y) (hi y) (hj y)).continuous
  have hc := isClosed_eq (h _ _ hv hw) (h _ _ hw hv)
  apply hc.mem_of_frequently_of_tendsto _ tendsto_id
  have hi : ∃ᶠ z in 𝓝 x, z ∈ (𝓡∂ 3).interior M :=
    mem_closure_iff_frequently.mp (manifoldInterior_dense x)
  exact hi.mono fun y hy => d.hessianTensor_symmetric_in_chart (interiorSmoothCoordinateChart y)
    (mem_interiorSmoothCoordinateChart_source hy) (hf y) _ _

lemma symmetric (d : SmoothInitialData M) (hf : C∞ f) (x : M) (v w : SpatialTangent x) :
    d.hessianTensor f x v w = d.hessianTensor f x w v := by
  obtain ⟨V,hv,he⟩ := Parallel.extend d v
  obtain ⟨W,hw,he'⟩ := Parallel.extend d w
  rw [← he,← he']
  exact symmetric_fields d hf hv.reg hw.reg x

lemma bracket (d : SmoothInitialData M) (x : M) (hf : C∞ f)
    {V W : SpatialVectorField M}
    (hv : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (V y)) x)
    (hw : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (W y)) x) :
    δ f x (VectorField.mlieBracket (𝓡∂ 3) V W x) =
      δ (fun y => δ f y (W y)) x (V x) - δ (fun y => δ f y (V y)) x (W x) := by
  have h := symmetric d hf x (V x) (W x)
  rw [d.hessianTensor_apply_of_field (hf x) hw,d.hessianTensor_apply_of_field (hf x) hv] at h
  rw [← d.connection_torsion_free hv hw,map_sub]
  linarith

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
