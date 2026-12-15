import JSPPenrose.BrayHalfPower

/-! Subharmonic barriers from below with the desired order of approach to one. -/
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

local instance BrayHalfLowerWallMeas : MeasurableSpace M := borel M
local instance BrayHalfLowerWallBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


omit [T2Space M] in
theorem RegularDomain.lower (hv : RegularDomain Ω W F) (he : EndOfHalf Ω c)
    (hh : Upper D W h)
    (h₀ : 0 < q) (h₁ : q < 1)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)) :
    ∃ g, Lower D W g ∧ (∀ x ∈ W, g x ≤ -h x) ∧ ∃ B > (0:ℝ), ∃ R : ℝ,
      ∀ x ∈ chartOuterTail c R, x ∈ W ∧ 1 - g x = B * radial q (c.chart x) := by
  obtain ⟨K,hK,hk⟩ := hh.tail
  obtain ⟨u,hu⟩ := escape he (hK.union hv.core)
  obtain ⟨d,hd⟩ := he.proper
  obtain ⟨a,ha⟩ := he.target
  obtain ⟨t,ht⟩ := he.tail
  let b := max (max 1 a) (max d (max t u))
  have hb : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hab : a ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hdb : d ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have htb : t ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hub : u ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨r,hr,hc⟩ := chart_radial_condition c D hb (fun z hz => ha z (hab.trans_lt hz)) h₀ hg h₀ h₁
  have hr' := hb.trans hr
  have htail (x : M) (hx : x ∈ chartOuterTail c (r+1)) : x ∈ W ∧ x ∉ K := by
    have hm := ht (tail_mono c (by linarith only [htb,hr]) hx)
    have hn : x ∉ K ∪ (closure Ω \ W) := fun h =>
      interior_subset (hu h) (tail_mono c (by linarith only [hub,hr]) hx)
    exact ⟨Classical.byContradiction fun he' => hn (Or.inr ⟨subset_closure hm,he'⟩),
      fun he' => hn (Or.inl he')⟩
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (power c q r) := by
    apply extendEnd_smooth c _ _ (power_smooth q hr') (r:=r) _ (fun _ hy => power_low hy)
    exact fun x hx => (hd _ hx).mono fun _ hh hm => hh (tail_mono c (hdb.trans hr.le) hm)
  let B := ((r+1)^(-q))⁻¹
  let g := fun x => 1 + (-B) * power c q r x
  have hB : 0 < B := by unfold B; positivity
  have hpos (x : M) (hx : 0 < g x) : x ∈ chartOuterTail c (r+1) := by
    by_contra hn
    have h₁' := mul_le_mul_of_nonneg_left (power_out h₀ hr' hn) hB.le
    rw [show B * (r+1)^(-q) = 1 from inv_mul_cancel₀ (by positivity)] at h₁'
    unfold g at hx
    linarith only [h₁',hx]
  have hle (x : M) : g x ≤ 1 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB.le)
      (power_pos h₀ hr' x).le)
  refine ⟨g,⟨contMDiff_const.add (contMDiff_const.mul hf),hle,fun x hx => ?_,fun x _ hx => ?_⟩,
    fun x hx => ?_,B,hB,r+1,fun x hx => ⟨(htail x hx).1,?_⟩⟩
  · exact le_of_not_gt fun h' => hx (htail x (hpos x h')).1
  · have hm := hpos x hx
    have hl := power_laplacian D h₀ hr' hm hf (hc _ ((lt_add_one r).le.trans hm.2.le))
    unfold g
    rw [D.laplacian_affine _ hf]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hB.le) hl.le
  · rcases le_or_gt (g x) 0 with h'|h'
    · exact h'.trans (neg_nonneg.mpr (hh.bound x hx))
    linarith only [hle x,hk x hx (htail x (hpos x h')).2]
  unfold g
  rw [(power_source hx q).eq_of_nhds,comp_apply]
  ring

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

