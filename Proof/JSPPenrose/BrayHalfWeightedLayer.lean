import JSPPenrose.BrayHalfShellAsymptotic

/-! Weighted ADM defect with a uniform error for the selected test pair. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}

variable {E : ℝ}

theorem EndField.weighted_layer (h : EndField G q E) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (f g : SpatialPoint → ℝ) (m r ρ t : ℝ),
      Continuous f → Continuous g → Selection ρ t C R r f g m →
      -(16*Real.pi*E+ε)*m^2 - ε*store (R*ρ) R f g ≤
        potential (transition R) (curvature (bend G R)) f +
          potential (transition R) (curvature (bend G R)) g := by
  obtain ⟨A,hA,ha⟩ := h.bend_jets
  have he' : 0 < ε/3 := by positivity
  have hd := small_defect h.rate hC he' A
  have hs : Tendsto (fun R : ℝ => 16 * Real.pi * admEnergyFlux G (R/2)) atTop
      (𝓝 (16*Real.pi*E)) :=
    (h.charges.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul _
  filter_upwards [ha,hd,hs.eventually (gt_mem_nhds
    (by linarith : 16*Real.pi*E < 16*Real.pi*E + ε/3))] with R hR hδ hflux
  intro f g m r ρ t hf hg hfg
  obtain ⟨hfield,hjet⟩ := hR
  obtain ⟨hsmall,herr,hA₁,hA₂⟩ := hδ
  have hb := hfield.integral_lower hsmall hjet
  rw [(bend_charges G hfield.positive).1,(bend_charges G hfield.positive).2] at hb
  have hl : -(16*Real.pi*E+ε) ≤ (∫ x in transition R, curvature (bend G R) x) - ε/3 := by
    linarith only [hb,herr,hflux]
  refine le_trans ?_ (transition_bound hfield.positive hC he' hA₁ hA₂
    hfield.continuous_curvature (fun x hx => (hjet x hx.1.le hx.2).weighted hsmall) hf hg hfg)
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg m),
    mul_nonneg he.le (store_nn (R*ρ) R f g)]

theorem EndField.near_flat (h : EndField G q E) (ht : 0 < t) (ht' : t ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x : SpatialPoint, R*t ≤ ‖x‖ →
      ‖G x-1‖ ≤ ε ∧ |curvature G x| ≤ 1/R^2 := by
  obtain ⟨A,hA,ha⟩ := h.scaled ht ht'
  have hr := rate_tendsto (by linarith only [h.rate] : 0 < q) A
  filter_upwards [ha,hr.eventually (gt_mem_nhds he),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1051704))] with R hR hl hu
  intro x hx
  obtain ⟨hs,hd⟩ := hR x hx
  exact ⟨hd.value.trans hl.le, ((hd.jet hs).weighted (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))⟩

end JSPPenrose.BrayHalf.Shell
