import JSPPenrose.BrayHalfLevel

/-! Truncated capacitary energy with the exact coefficient, valid for any selected sublevel. -/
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

local instance BrayHalfLevelEnergyMeas : MeasurableSpace M := borel M
local instance BrayHalfLevelEnergyBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


open SmoothPositivePartApproximation
variable {a t : ℝ}

theorem shell_continuous (D : SmoothInitialData M) (hf : EndCutoff Ω f) (a t : ℝ) :
    Continuous (shellEnergy D f a t) := by
  have hc : Continuous (capSlope a t) := (slope_contDiff _ _).continuous.sub
    (slope_contDiff _ _).continuous
  exact (hc.comp (continuous_const.sub hf.smooth.continuous)).mul
    ((D.defining_gradient_norm_continuous _ hf.smooth).pow 2)

omit [T2Space M] in
theorem shell_point (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hf : EndCutoff Ω f)
    (x : M) (hx : 1-f x ≤ t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), shellEnergy D f a t x = speed D f x ^ 2 := by
  rcases (sub_nonneg.mpr (hf.bounds x).2).eq_or_lt with h|h
  · have hm : IsLocalMin (fun y => 1-f y) x := Eventually.of_forall fun y =>
      h.ge.trans (sub_nonneg.mpr (hf.bounds y).2)
    have hd := hf.smooth.mdifferentiable (by simp) x
    have hz := SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum (fun y => 1-f y)
      (mdifferentiableAt_const.sub hd) (hi x) hm
    rw [mvfderiv_fun_sub mdifferentiableAt_const hd,mvfderiv_const,zero_sub,neg_eq_zero] at hz
    simp [shellEnergy,speed,(D.gradient_eq_zero_iff f x).mpr hz]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos h))]
    with a ha hb
  rw [shellEnergy,capSlope_one (show 0 < a from ha) (by linarith only [le_of_lt hb]) hx,one_mul]

theorem level_energy [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hf : EndCutoff Ω f) (hs : Subharmonic D f)
    (ht : 0 < t) {W : Set M} (hW : MeasurableSet W) (hsub : ∀ x ∈ W, 1-f x ≤ t) :
    (∫⁻ x in W, ENNReal.ofReal (speed D f x ^ 2) ∂D.volume) ≤
      ENNReal.ofReal (t * charge D f) := by
  let F := fun a x => ENNReal.ofReal (shellEnergy D f a t x)
  have hm : ∀ a, Measurable (F a) := fun a => (shell_continuous D hf a t).measurable.ennreal_ofReal
  have hl := lintegral_liminf_le (μ:=D.volume.restrict W) (u:=𝓝[>] (0:ℝ)) hm
  refine le_trans ?_ (hl.trans ((liminf_le_limsup).trans ?_))
  · apply setLIntegral_mono' hW
    intro x hx
    refine le_liminf_of_le (h:=?_)
    filter_upwards [shell_point D hi hf x (hsub x hx)] with a ha
    exact ENNReal.ofReal_le_ofReal ha.ge
  refine limsup_le_of_le (h:=?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with a ha hb
  exact (setLIntegral_le_lintegral _ _).trans
    (shell_limit D hi ho hf hs (show 0 < a from ha) (le_of_lt hb))

theorem total_energy [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hf : EndCutoff Ω f) (hs : Subharmonic D f) :
    FiniteEnergy D f ∧ energy D f ≤ charge D f := by
  have h := level_energy hi ho hf hs zero_lt_one MeasurableSet.univ
    (fun x _ => sub_le_self _ (hf.bounds x).1)
  rw [Measure.restrict_univ,one_mul] at h
  have hc : Continuous (fun x => speed D f x ^ 2) :=
    (D.defining_gradient_norm_continuous _ hf.smooth).pow 2
  have hn : 0 ≤ᵐ[D.volume] fun x => speed D f x ^ 2 := Eventually.of_forall fun x => sq_nonneg _
  have hI : FiniteEnergy D f := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hn] at h
  exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ charge D f from integral_nonneg hs.sign)).mp h
end Diffuse

end JSPPenrose.BrayHalf

