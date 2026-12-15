import JSPPenrose.ExteriorSlopeCoefficient

/-! Applying the same estimate to all four scalar components of the differentiated system. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

theorem first_component_regular {f : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : ContDiffAt ℝ 3 f x) (j : SpatialIndex) :
    ContDiffAt ℝ 2 (partialD j f) x :=
  (hf.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

theorem grad_hess_continuous {z f : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : ContDiffAt ℝ 3 f x) (hz : ContDiffAt ℝ 2 z x) :
    ContinuousAt (hess f) x ∧ ContinuousAt (grad z) x := by
  have h {g : SpatialPoint → ℝ} (hg : ContDiffAt ℝ 2 g x) (i : SpatialIndex) :
      ContinuousAt (partialD i g) x :=
    (hg.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  refine ⟨?_,continuousAt_pi.mpr fun i => h hz i⟩
  change ContinuousAt (fun y i j => partialD i (partialD j f) y) x
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => h (first_component_regular hf j) i

theorem SlopeBall.gradient_pair {f z : SpatialPoint → ℝ} (h : SlopeBall A p R)
    (hz : SlopeTest A p R b F z) (hf : ∀ i, SlopeTest A p R b F (partialD i f)) :
    ‖hess f p‖ + ‖grad z p‖ ≤ 4020 * (b+F) * R := by
  have hR := h.pos
  have hb := hz.pos
  have hF := hz.nonneg
  let C := 2010 * (b+F) * R
  have hc : 0 ≤ C := by unfold C; positivity
  have hl {v : SpatialPoint → ℝ} (t : SlopeTest A p R b F v) (i : SpatialIndex) :
      ‖partialD i v p‖ ≤ C := by
    exact ((fderiv ℝ v p).le_of_opNorm_le (h.gradient t) (spatialDirection i)).trans_eq
      (by rw [unit_direction,mul_one])
  have h₁ : ‖hess f p‖ ≤ C := (Matrix.norm_le_iff hc).mpr fun i j => hl (hf j) i
  have h₂ : ‖grad z p‖ ≤ C := (pi_norm_le_iff_of_nonneg hc).mpr fun i => hl hz i
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold C
  ring

end JSPPenrose.FixedProfileJet.Exterior
