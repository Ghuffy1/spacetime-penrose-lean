import JSPPenrose.BlendFrameTrace

/-! Continuity of the interpolated trace in smooth frames, with two independent scalar weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open SmoothInitialData CollarConstraint FiberBundle
open scoped Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (F G : SmoothInitialData M) {K : Set M} {time : M → ℝ}

variable (e : SpatialIndex → SpatialVectorField M)

variable {U : Set M} (he : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ e U)
  (hU : IsOpen U) {x : M × ℝ × ℝ}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
private theorem continuous_matrix_at {A : M × ℝ × ℝ → CovariantTensor}
    (h : ∀ i j, ContinuousAt (fun z => A z i j) x) : ContinuousAt A x :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr (h i)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
private theorem continuous_matrix_inverse_entry (A : M × ℝ × ℝ → CovariantTensor)
    (hc : ContinuousAt A x) (hd : (A x).det ≠ 0) (i j : SpatialIndex) :
    ContinuousAt (fun z => (A z)⁻¹ i j) x := by
  have hi := continuousAt_matrix_inv (A x)
    (by rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ hd)
  have hh : ContinuousAt (fun z => (A z)⁻¹) x := hi.comp hc
  exact continuousAt_pi.mp (continuousAt_pi.mp hh i) j

include he hU

theorem gram_continuous_entry (hx : x.1 ∈ U) (i j : SpatialIndex) :
    ContinuousAt (fun z : M × ℝ × ℝ => F.frameGram e z.1 i j) x :=
  (tensorEvaluation_smoothAt (tensor := F.metric.inner) (F.metric.contMDiff x.1)
    (he.contMDiffAt hU hx i) (he.contMDiffAt hU hx j)).continuousAt.comp continuousAt_fst

theorem moment_continuous_entry (hx : x.1 ∈ U) (i j : SpatialIndex) :
    ContinuousAt (fun z : M × ℝ × ℝ => momentEntry F e i j z.1) x :=
  (tensorEvaluation_smoothAt (tensor := F.traceReversedData.secondFundamentalForm)
    (F.traceReversedData.tensor_smooth x.1)
    (he.contMDiffAt hU hx i) (he.contMDiffAt hU hx j)).continuousAt.comp continuousAt_fst

theorem weightedTrace_continuousAt (hx : x.1 ∈ U)
    (hd : (weightedGram F G e x).det ≠ 0) :
    ContinuousAt (weightedTrace F G e) x := by
  have h1 : ContinuousAt (fun z : M × ℝ × ℝ => z.2.1) x := continuous_snd.fst.continuousAt
  have h2 : ContinuousAt (fun z : M × ℝ × ℝ => z.2.2) x := continuous_snd.snd.continuousAt
  have hg : ContinuousAt (weightedGram F G e) x := by
    apply continuous_matrix_at
    intro i j
    simp only [weightedGram,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((continuousAt_const.sub h1).mul (gram_continuous_entry F e he hU hx i j)).add
      (h1.mul (gram_continuous_entry G e he hU hx i j))
  unfold weightedTrace
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hF := moment_continuous_entry F e he hU hx i j
  exact (continuous_matrix_inverse_entry _ hg hd i j).mul
    (hF.add (h2.mul ((moment_continuous_entry G e he hU hx i j).sub hF)))

end JSPPenrose.FixedProfileJet.ExhaustionData
