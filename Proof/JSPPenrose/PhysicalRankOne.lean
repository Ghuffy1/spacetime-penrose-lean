import JSPPenrose.ExhaustionSmoothMetric
import JSPPenrose.FiniteBilinearSmoothness

/-! Smooth intrinsic square of the first differential on the spatial tangent bundle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

theorem smooth_spatial_form
    {form : (point : M) → SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ}
    {point : M}
    (heval : ∀ first second : (other : M) → SpatialTangent other,
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent (⊤:ℕ∞)
        (fun other => TotalSpace.mk' (SpatialPoint) other (first other)) point →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent (⊤:ℕ∞)
        (fun other => TotalSpace.mk' (SpatialPoint) other (second other)) point →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (⊤:ℕ∞) (fun other => form other (first other) (second other)) point) :
    ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, (SpatialPoint) →L[ℝ] (SpatialPoint) →L[ℝ] ℝ)) (⊤:ℕ∞)
      (fun other => TotalSpace.mk' ((SpatialPoint) →L[ℝ] (SpatialPoint) →L[ℝ] ℝ)
        other (form other)) point := by
  let trivialization := trivializationAt (SpatialPoint) (SpatialTangent : M → Type _) point
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro first second
  let firstField : (other : M) → SpatialTangent other := fun other => trivialization.symmL ℝ other first
  let secondField : (other : M) → SpatialTangent other := fun other => trivialization.symmL ℝ other second
  have hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent (⊤:ℕ∞)
      (fun other => TotalSpace.mk' (SpatialPoint) other (firstField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := firstField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (⊤:ℕ∞)
      (fun _ : M => first) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [firstField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother]
  have hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent (⊤:ℕ∞)
      (fun other => TotalSpace.mk' (SpatialPoint) other (secondField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := secondField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (⊤:ℕ∞)
      (fun _ : M => second) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [secondField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother]
  apply (heval firstField secondField hfirst hsecond).congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
  simpa +instances only [firstField, secondField, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    trivialization.symmL_apply hother] using!
    (inCoordinates_apply_eq₂ hother hother (by simp) :
      ContinuousLinearMap.inCoordinates (SpatialPoint) (SpatialTangent : M → Type _)
        ((SpatialPoint) →L[ℝ] ℝ) (fun x => SpatialTangent x →L[ℝ] ℝ)
        point other point other (form other) first second = _)


def firstSquare (F : M → ℝ) : IntrinsicTensorField M :=
  fun p => (mvfderiv (I:=𝓡∂ 3) F p).smulRight (mvfderiv (I:=𝓡∂ 3) F p)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem firstSquare_apply (F : M → ℝ) (x : M) (v w : SpatialTangent x) :
    firstSquare F x v w = mvfderiv (I:=𝓡∂ 3) F x v * mvfderiv (I:=𝓡∂ 3) F x w := rfl

theorem firstSquare_smooth (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) (⊤:ℕ∞)
      (fun x => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) x (firstSquare f x)) := by
  intro x
  apply smooth_spatial_form
  intro v w hv hw
  simpa only [firstSquare_apply] using! ((hf x).mvfderiv hv (by simp)).mul ((hf x).mvfderiv hw (by simp))

end JSPPenrose.FixedProfileJet.ExhaustionData
