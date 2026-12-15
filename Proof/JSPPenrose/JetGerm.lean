import JSPPenrose.JetSmooth

/-! Global smooth representative for a local smooth germ on a finite dimensional domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


lemma extend_germ [FiniteDimensional ℝ E] {u : E → F} {x : E}
    (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
    ∃ v : E → F, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨f,hf,_,hs,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hu
  let g := fun y => Real.smoothTransition (2 * f y)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_const.mul hs)
  refine ⟨fun y => g y • u y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases h : y ∈ tsupport f
    · exact hg.contDiffAt.smul (hf h)
    apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [((isClosed_tsupport f).isOpen_compl.mem_nhds h)] with z hz
    simp [g,image_eq_zero_of_notMem_tsupport hz]
  · have hh := hs.continuous.continuousAt (x := x)
    filter_upwards [hh.eventually (lt_mem_nhds (show (1:ℝ)/2 < f x by rw [hx]; norm_num))] with y hy
    have hgy : g y = 1 := Real.smoothTransition.one_of_one_le (by change 1/2 < f y at hy; linarith)
    simp [hgy]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
