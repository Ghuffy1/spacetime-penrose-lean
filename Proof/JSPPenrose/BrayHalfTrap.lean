import JSPPenrose.BrayHalfRadial

/-! The residual set in the selected half is confined to a compact set.
The argument applies to each smooth conformal metric retaining decay. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


omit [T2Space M] in
theorem radial_positive (D : SmoothInitialData M) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hc : p ∈ c.chart.source) (hp : 0 < ‖c.chart p‖)
    (ha : radialCondition (1/2) (c.metricInCoordinates D) (c.chart p))
    (he : F =ᶠ[𝓝 p] (fun z => -radial (1/2) z) ∘ c.chart) :
    mvfderiv (I:=𝓡∂ 3) F p ≠ 0 ∧ 0 < D.levelMeanCurvature F p := by
  let φ := fun z => -radial (1/2) z
  have hy := c.chart.map_source hc
  have hφ : ContDiffAt ℝ 2 φ (c.chart p) := (radial_smooth (1/2) hp).neg
  have hv : grad φ (c.chart p) ≠ 0 := by
    unfold φ
    rw [dual_grad_neg]
    exact neg_ne_zero.mpr (grad_radial_ne (by norm_num : (0:ℝ) < 1/2) hp)
  have h := intrinsic_chart_leaf D 0 hy hφ hv
  dsimp only at h
  rw [c.chart.left_inv hc] at h
  refine ⟨(mvfderiv_eq_of_eventuallyEq he).trans_ne h.2.1,?_⟩
  rw [mean_germ D he h.1,← add_zero (D.levelMeanCurvature _ _)]
  have hh := h.2.2
  rw [zero_mul] at hh
  rw [hh]
  exact positive_radial_expansion (by norm_num) hp
    (c.metricInCoordinates_posDef D hy) ha (symmetric_coordinates hz c (c.chart p)) 0

theorem residual_trapped [SigmaCompactSpace M]
    (h : EndOfHalf Ω c) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1)) :
    ∃ R : ℝ, ∀ p ∈ chartOuterTail c R, p ∈ Ω ∧ p ∉ residual D Ω (fun _ => 1) := by
  obtain ⟨a,ha⟩ := h.target
  obtain ⟨t,ht⟩ := h.tail
  obtain ⟨d,hd⟩ := h.proper
  let b := max (max 1 a) (max d t)
  have hb : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hab : a ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hdb : d ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have htb : t ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r,hr,hcond⟩ := chart_radial_condition c D hb
    (fun y hy => ha y (hab.trans_lt hy)) hq hg (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hr' := hb.trans hr
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (foliation c r) := by
    refine extendEnd_smooth c _ _ (truncated_smooth hr') (r:=r) ?_ (fun _ hy => truncated_low hy)
    exact fun x hx => (hd _ hx).mono fun _ hh hm => hh (tail_mono c (hdb.trans hr.le) hm)
  have ht' : chartOuterTail c (r+1) ⊆ Ω :=
    (tail_mono c (show t ≤ r+1 by linarith only [htb,hr])).trans ht
  refine ⟨r+2,fun p hp => ?_⟩
  have hp' : p ∈ chartOuterTail c (r+1) := tail_mono c (by linarith : r+1 ≤ r+2) hp
  refine ⟨ht' hp',excludes_foliation D c (fun x _ => hi x) hF (a:=radialHeight (r+2)) ?_ ?_⟩
  · intro x hx
    have hxc := foliation_superlevel hr' hx
    have hrx := (show r < r+1 by linarith).trans hxc.2
    exact ⟨ht' hxc,hxc.1,radial_positive D hz hxc.1 (hr'.trans hrx) (hcond _ hrx.le)
      (foliation_source hxc)⟩
  rw [(foliation_source hp').eq_of_nhds]
  exact radialHeight_lt (by linarith only [hr']) hp.2

theorem enclosed_compact [SigmaCompactSpace M]
    (h : EndOfHalf Ω c) (ho : IsOpen Ω) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1)) :
    IsCompact (enclosed D Ω) := by
  obtain ⟨r,ht⟩ := residual_trapped h hi hz hq hg
  apply (h.compact r).of_isClosed_subset (enclosed_closed _ _)
  rintro x (hh|hs)
  · exact ⟨hh.1,fun hx => hh.2 (ho.interior_eq.ge (ht x hx).1)⟩
  exact ⟨hs.2,fun hx => (ht x hx).2 hs.1⟩

end Diffuse

end JSPPenrose.BrayHalf

