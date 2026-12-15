import JSPPenrose.TimeExpansionRange
import JSPPenrose.SupportChart

/-! The coordinate expansion on a patch depends only on the metric germ and the tensor value at the point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {K₀ : Set SpatialPoint} {l u scale : ℝ}

variable {D P₀ B₀ : TensorField}

variable {J Q : TensorField} {V : Set ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}

def signedLevel (data : SmoothInitialData M) (s : ℝ) (f : M → ℝ) (p : M) : ℝ :=
  data.levelMeanCurvature f p + s * data.levelTensorTrace f p

theorem signedLevel_germ (s : ℝ) (hy : y ∈ c.chart.target)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (ht : (fun z => f (c.chart.symm z)) =ᶠ[𝓝 y] (fun z => z 0))
    (hg : c.metricInCoordinates data =ᶠ[𝓝 y] G) (hk : c.tensorInCoordinates data y = K y) :
    signedLevel data s f (c.chart.symm y) = levelTest G K s (fun z => z 0) y := by
  rw [signedLevel,← chartExpansion_intrinsic data s hy ((hf.of_le (by simp)).contMDiffAt)]
  exact test_germ hg hk ht s

theorem signedLevel_momentum_germ (s : ℝ) (hy : y ∈ c.chart.target)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (ht : (fun z => f (c.chart.symm z)) =ᶠ[𝓝 y] (fun z => z 0))
    (hg : c.metricInCoordinates data =ᶠ[𝓝 y] G)
    (hp : c.tensorComponents data.traceReversedData.secondFundamentalForm =ᶠ[𝓝 y] P₀) :
    signedLevel data s f (c.chart.symm y) =
      levelTest G (fullInverseTraceReversal G P₀) s (fun z => z 0) y := by
  apply signedLevel_germ _ hy hf ht hg
  have h := hp.self_of_nhds
  rw [c.traceReversed_tensorComponents data hy] at h
  have hpos := c.metricInCoordinates_posDef data hy
  have heq := fullInverseTraceReversal_original _ (c.tensorInCoordinates data) y
    hpos.det_pos.ne' hpos.isHermitian.isSymm
  unfold fullInverseTraceReversal at heq ⊢
  rw [← hg.self_of_nhds,← h]
  exact heq.symm

end JSPPenrose.FixedProfileJet.ExhaustionData
