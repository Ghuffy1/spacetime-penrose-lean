import JSPPenrose.CollarSmoothMatch

/-! Left inverse for the differential of a smooth coordinate identification on an open set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  {I : ModelWithCorners ℝ E Y} {J : ModelWithCorners ℝ F Z}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace Y M] [ChartedSpace Z N]
  {H : OpenPartialHomeomorph M N} {p : M}

theorem strip_chart_inverse
    (hf : ContMDiffOn I J ∞ H H.source)
    (hb : ContMDiffOn J I ∞ H.symm H.target)
    (hp : p ∈ H.source) :
    Function.LeftInverse (mfderiv J I H.symm (H p)) (mfderiv I J H p) := by
  have he : H.symm ∘ H =ᶠ[𝓝 p] (id : M → M) :=
    (H.open_source.eventually_mem hp).mono fun _ hx => H.left_inv hx
  have h' : mfderiv I I (H.symm ∘ H) p = mfderiv I I (id : M → M) p :=
    he.mfderiv_eq
  rw [mfderiv_comp p ((hb.contMDiffAt (H.open_target.mem_nhds (H.map_source hp))).mdifferentiableAt
    (by simp)) ((hf.contMDiffAt (H.open_source.mem_nhds hp)).mdifferentiableAt (by simp)),
    mfderiv_id] at h'
  intro v
  exact congrArg (fun L => L v) h'

theorem strip_chart_injective
    (hf : ContMDiffOn I J ∞ H H.source)
    (hb : ContMDiffOn J I ∞ H.symm H.target)
    (hp : p ∈ H.source) :
    Function.Injective (mfderiv I J H p) := (strip_chart_inverse hf hb hp).injective

end JSPPenrose.FixedProfileJet.ExhaustionData
