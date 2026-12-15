import UnnormalizedPhysicalHeight
import PhysicalZeroTensor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OriginalHalfPatch
open Bundle FiberBundle Filter Manifold Set CoupledWarp IntrinsicFixedProfileSecondMap
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem vectorLoad_eq_zero_of_tensor_zero (data : SmoothInitialData M) (Z F : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (s : ℝ) (p : M) (hK : data.secondFundamentalForm p = 0) :
    vectorLoad data Z F scale hs s p = 0 := by
  simp only [vectorLoad,tensorDrift_zero data Z F scale hs p hK,smul_zero]

theorem vectorLoad_continuousWithinAt_of_tensor_zero (data : SmoothInitialData M) (Z F : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (s : ℝ) (C : Set M) (p : M)
    (hK0 : data.secondFundamentalForm p = 0)
    (hK : ∀ᶠ y in 𝓝[C] p, data.secondFundamentalForm y = 0) :
    ContinuousWithinAt (fun y => TotalSpace.mk' SpatialPoint y (vectorLoad data Z F scale hs s y)) C p := by
  have hzero : Continuous (fun y : M => TotalSpace.mk' SpatialPoint y (0 : SpatialTangent y)) :=
    Trivialization.continuous_zeroSection ℝ (F := SpatialPoint) (E := (SpatialTangent : M → Type _))
  apply hzero.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [hK] with y hy
    rw [vectorLoad_eq_zero_of_tensor_zero data Z F scale hs s y hy]
  · rw [vectorLoad_eq_zero_of_tensor_zero data Z F scale hs s p hK0]

theorem vectorLoad_continuous_of_one_le (data : SmoothInitialData M) (Z F : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (s : ℝ) (hs1 : 1 ≤ s) :
    Continuous (fun y => TotalSpace.mk' SpatialPoint y (vectorLoad data Z F scale hs s y)) := by
  have hzero : Continuous (fun y : M => TotalSpace.mk' SpatialPoint y (0 : SpatialTangent y)) :=
    Trivialization.continuous_zeroSection ℝ (F := SpatialPoint) (E := (SpatialTangent : M → Type _))
  simpa only [vectorLoad,max_eq_right (sub_nonpos.mpr hs1),zero_mul,zero_smul] using hzero

theorem boundaryLoadExtension_restrict_minimal (data : SmoothInitialData M) (Z F : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (s : ℝ) (N : M → ℝ) (sw : ℝ → ℝ) (p : BoundaryPoint M)
    (hK : data.secondFundamentalForm p.val = 0) (hmean : data.boundaryUnitNormal.meanCurvature p = 0)
    (htrace : traceValue data Z F scale hs p.val = 0) :
    boundaryLoadExtension data Z F scale hs s N sw p.val =
      min 1 (4-s) * conformalWeight data Z F scale hs p.val *
      (1-(1-max (1-s) 0)*sw (height data Z F scale hs p.val)) *
      (-(N p.val * (denominator data Z F scale hs p.val)⁻¹)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have ht : data.intrinsicTrace data.secondFundamentalForm p.val = 0 := by
    unfold SmoothInitialData.intrinsicTrace
    rw [hK,MetricContraction.trace_eq_sum _ (stdOrthonormalBasis ℝ (SpatialTangent p.val))]
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  have htan : data.boundarySurface.embedded.tangentialTrace data p (data.boundaryUnitNormal.value p) = 0 := by
    rw [EmbeddedSurface.tangentialTrace_eq]
    change data.intrinsicTrace data.secondFundamentalForm p.val - data.secondFundamentalForm p.val _ _ = 0
    rw [ht,hK]
    simp
  simp [boundaryLoadExtension,p.property,boundaryLoad,hmean,htrace,htan,
    tensorDrift_zero data Z F scale hs p.val hK]

theorem boundaryLoadExtension_continuousAt_minimal (data : SmoothInitialData M) (Z F : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (s : ℝ) (N : M → ℝ) (sw : ℝ → ℝ) (bp : BoundaryPoint M)
    (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z bp.val) (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F bp.val)
    (hN : ContinuousAt N bp.val) (hsw : Continuous sw)
    (hK : ∀ᶠ p : BoundaryPoint M in 𝓝 bp, data.secondFundamentalForm p.val = 0)
    (hmean : ∀ᶠ p in 𝓝 bp, data.boundaryUnitNormal.meanCurvature p = 0)
    (htrace : ∀ᶠ p : BoundaryPoint M in 𝓝 bp, traceValue data Z F scale hs p.val = 0) :
    ContinuousAt (fun p : BoundaryPoint M => boundaryLoadExtension data Z F scale hs s N sw p.val) bp := by
  have ht := (height_contMDiffAt_one data Z F scale hs hZ hF).continuousAt
  have hq := (slopeNormSq_contMDiffAt_one data F hF).continuousAt
  have hl := (profileLapse_contDiff scale).continuous.continuousAt.comp ht
  have hd : ContinuousAt (denominator data Z F scale hs) bp.val :=
    continuousAt_const.add ((hl.pow 2).mul hq)
  have hu : ContinuousAt (conformalWeight data Z F scale hs) bp.val :=
    (((continuousAt_const.mul ht).rexp).mul hl).mul hd.sqrt
  have hg : ContinuousAt (fun p : M => min 1 (4-s) * conformalWeight data Z F scale hs p *
      (1-(1-max (1-s) 0)*sw (height data Z F scale hs p)) *
      (-(N p * (denominator data Z F scale hs p)⁻¹))) bp.val :=
    ((continuousAt_const.mul hu).mul
      (continuousAt_const.sub (continuousAt_const.mul (hsw.continuousAt.comp ht)))).mul
      (hN.mul (hd.inv₀ (denominator_pos data Z F scale hs bp.val).ne')).neg
  apply (hg.comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq
  filter_upwards [hK,hmean,htrace] with p hk hm ht
  exact boundaryLoadExtension_restrict_minimal data Z F scale hs s N sw p hk hm ht

end JSPPenrose.OriginalHalfPatch
