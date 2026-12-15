import JSPPenrose.AMOuterWallRelative

/-! Uniformly controlled smooth cutoffs which may meet the obstacle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

open DeGiorgi

structure Test (z : BoundaryPoint M) (R : ℝ) (x : V) (r s B : ℝ) (f : M → ℝ) : Prop where
  unit : SmoothUnit f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ region z R
  inner : Inner z R (tsupport f)
  one : ∀ y ∈ disk z R ∩ closedBall x r, f ((ext z).symm y) = 1
  bound : ∀ y ∈ disk z R, grad z f y ≤ B / (s-r)
  off : ∀ y ∈ disk z R, y ∉ closedBall x s → grad z f y = 0

theorem Patch.cutoff (h : Patch z R) :
    ∃ B > (0:ℝ), ∀ (x : V) (r s : ℝ), 0 ≤ r → r < s →
      closedBall x s ⊆ ball (base z) R → ∃ f, Test z R x r s B f := by
  classical
  obtain ⟨B,hB,hb⟩ := exists_ballCutoff_gradient_bound
  refine ⟨B+1,by positivity,?_⟩
  intro x r s hr hs hi
  let χ := ballCutoff x r s
  let f := (ext z).source.indicator (χ ∘ ext z)
  let K := (ext z).symm '' (cap z R ∩ closedBall x s)
  have hk : IsCompact K :=
    ((compact_cap z R).inter_right isClosed_closedBall).image_of_continuousOn
      ((continuousOn_extChartAt_symm z.val).mono (inter_subset_left.trans h.target))
  have hm : K ⊆ region z R := image_mono inter_subset_left
  have hf : tsupport f ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    by_cases he : y ∈ (ext z).source
    · have hv : χ (ext z y) ≠ 0 := by
        simpa only [Function.mem_support,f,indicator_of_mem he,Function.comp_apply] using hy
      have hx := ballCutoff_support x hr hs
        (show ext z y ∈ tsupport χ from subset_closure hv)
      exact ⟨ext z y,⟨⟨ball_subset_closedBall (hi hx),
        (chartAt (EuclideanHalfSpace 3) z.val y).property⟩,hx⟩,(ext z).left_inv he⟩
    exact (hy (indicator_of_notMem he _)).elim
  have he (y) (hy : y ∈ disk z R) : f ∘ (ext z).symm =ᶠ[𝓝 y] χ := by
    filter_upwards [(open_disk _ _).mem_nhds hy] with a ha
    have ht := h.target (disk_subset ha)
    simp only [f,Function.comp_apply,indicator_of_mem ((ext z).map_target ht),(ext z).right_inv ht]
  refine ⟨f,⟨?_,?_⟩,hk.of_isClosed_subset (isClosed_tsupport _) hf,hf.trans hm,?_,?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ (ext z).source
    · apply ((ballCutoff_smooth x r s).contMDiff.contMDiffAt.comp y
        (contMDiffAt_extChartAt' (I:=𝓡∂ 3) (show y ∈ (chartAt (EuclideanHalfSpace 3) z.val).source
          by simpa only [ext,extChartAt_source] using hy))).congr_of_eventuallyEq
      filter_upwards [extChartAt_source_mem_nhds' hy] with a ha using indicator_of_mem ha _
    exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hh => hy (h.source (hm (hf hh)))))
  · intro y
    by_cases hy : y ∈ (ext z).source
    · rw [show f y = χ (ext z y) from indicator_of_mem hy _]
      exact ballCutoff_bounds _ _ _ _
    rw [show f y = 0 from indicator_of_notMem hy _]
    exact ⟨le_rfl,zero_le_one⟩
  · intro y hy hiy
    have hsy := h.source (hm (hf hy))
    have ha : ext z y ∈ closedBall x s := by
      obtain ⟨w,hw,rfl⟩ := hf hy
      rw [(ext z).right_inv (h.target hw.1)]
      exact hw.2
    exact ⟨ext z y,h.view_of_mem hsy hiy (hi ha),(ext z).left_inv hsy⟩
  · intro y hy
    exact (he y hy.1).self_of_nhds.trans (ballCutoff_eq_one x hr hs hy.2)
  · intro y hy
    rw [grad,(he y hy).fderiv_eq]
    have hp : ‖_root_.gradient χ y‖ = ‖fderiv ℝ χ y‖ :=
      (InnerProductSpace.toDual ℝ V).symm.norm_map _
    rw [← hp]
    exact (hb x hr hs y).trans (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hs.le))
  intro y hy hn
  have hv : y ∉ tsupport χ := fun hh => hn (ballCutoff_support x hr hs hh)
  rw [grad,(he y hy).fderiv_eq,image_eq_zero_of_notMem_tsupport
    (show y ∉ tsupport (fderiv ℝ χ) from fun h => hv (tsupport_fderiv_subset ℝ h)),norm_zero]

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
