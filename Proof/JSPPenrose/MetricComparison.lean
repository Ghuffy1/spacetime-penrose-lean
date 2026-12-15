module

public import JSPPenrose.ConformalDominantEnergy
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
Comparison of the intrinsic extended distances belonging to two metrics.
Pointwise tangent-norm bounds pass through the path integrals and their
infima. Both induced distance topologies agree with the manifold topology.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

theorem completeSpace_of_lipschitz_identity {X : Type*} (first second : EMetricSpace X)
    (htopology : first.toUniformSpace.toTopologicalSpace = second.toUniformSpace.toTopologicalSpace)
    (bound : ℝ) (hbound : 0 < bound)
    (hcomparison : ∀ source target, first.edist source target ≤
      ENNReal.ofReal bound * second.edist source target)
    (hcomplete : @CompleteSpace X first.toUniformSpace) :
    @CompleteSpace X second.toUniformSpace := by
  let boundNN : ℝ≥0 := ⟨bound, hbound.le⟩
  have hlipschitz : @LipschitzWith X X second.toPseudoEMetricSpace first.toPseudoEMetricSpace
      boundNN id := by
    intro source target
    change first.edist source target ≤ (boundNN : ℝ≥0∞) * second.edist source target
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hcomparison source target
  have hcontinuous : @Continuous X X first.toUniformSpace.toTopologicalSpace
      second.toUniformSpace.toTopologicalSpace id := by
    rw [← htopology]
    exact @continuous_id X first.toUniformSpace.toTopologicalSpace
  have huniform : @UniformContinuous X X second.toUniformSpace first.toUniformSpace id :=
    @LipschitzWith.uniformContinuous X X second.toPseudoEMetricSpace first.toPseudoEMetricSpace
      boundNN id hlipschitz
  exact @CompleteSpace.of_comp_eq_id X X first.toUniformSpace second.toUniformSpace
    id id rfl hcontinuous huniform hcomplete

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def riemannianEDist (data : SmoothInitialData M) (first second : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  Manifold.riemannianEDist (𝓡∂ 3) first second

theorem riemannianEDist_eq_path_integrals (data : SmoothInitialData M) (first second : M) :
    data.riemannianEDist first second =
      ⨅ (path : Path first second) (_ : ContMDiff (𝓡∂ 1) (𝓡∂ 3) 1 path),
        ∫⁻ time : unitInterval, ENNReal.ofReal
          (data.tangentNorm (path time) (mfderiv (𝓡∂ 1) (𝓡∂ 3) path time 1)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simp only [riemannianEDist, Manifold.riemannianEDist_def,
    data.tangentNorm_eq_bundle_norm, ofReal_norm]

theorem riemannianEDist_le_mul_of_tangentNorm_le (first second : SmoothInitialData M)
    (bound : ℝ) (hbound : 0 < bound)
    (hcomparison : ∀ (point : M) (vector : SpatialTangent point),
      first.tangentNorm point vector ≤ bound * second.tangentNorm point vector)
    (source target : M) :
    first.riemannianEDist source target ≤ ENNReal.ofReal bound * second.riemannianEDist source target := by
  have hzero : ENNReal.ofReal bound ≠ 0 := (ENNReal.ofReal_pos.mpr hbound).ne'
  rw [first.riemannianEDist_eq_path_integrals, second.riemannianEDist_eq_path_integrals]
  simp_rw [ENNReal.mul_iInf_of_ne hzero ENNReal.ofReal_ne_top]
  apply iInf_mono
  intro path
  apply iInf_mono
  intro _hpath
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro time
  dsimp only
  rw [← ENNReal.ofReal_mul hbound.le]
  exact ENNReal.ofReal_le_ofReal (hcomparison _ _)

variable [T2Space M]

theorem metricEMetricSpace_edist_eq (data : SmoothInitialData M) (first second : M) :
    data.metricEMetricSpace.edist first second = data.riemannianEDist first second := rfl

theorem metricEMetricSpace_topology (data : SmoothInitialData M) :
    data.metricEMetricSpace.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› := rfl

theorem isComplete_of_riemannianEDist_le (first second : SmoothInitialData M)
    (bound : ℝ) (hbound : 0 < bound)
    (hcomparison : ∀ source target,
      first.riemannianEDist source target ≤ ENNReal.ofReal bound * second.riemannianEDist source target)
    (hcomplete : first.IsComplete) : second.IsComplete := by
  have htopology : first.metricEMetricSpace.toUniformSpace.toTopologicalSpace =
      second.metricEMetricSpace.toUniformSpace.toTopologicalSpace :=
    first.metricEMetricSpace_topology.trans second.metricEMetricSpace_topology.symm
  have hdist : ∀ source target, first.metricEMetricSpace.edist source target ≤
      ENNReal.ofReal bound * second.metricEMetricSpace.edist source target := by
    intro source target
    rw [first.metricEMetricSpace_edist_eq, second.metricEMetricSpace_edist_eq]
    exact hcomparison source target
  exact completeSpace_of_lipschitz_identity first.metricEMetricSpace second.metricEMetricSpace
    htopology bound hbound hdist hcomplete

end SmoothInitialData

end

end JSPPenrose
