import JSPPenrose.ExteriorCoefficients

/-! The height as a function of the metric, second field and first derivative, with its differential at zero slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def ht (n : ℝ) (hn : 0 < n) (s : State) :=
  height s.1⁻¹ n hn (reduced s)

def zValue (s : State) := s.2.1

variable (n : ℝ) (hn : 0 < n)

theorem ht_smooth (t : ℝ) :
    ContDiffAt ℝ ∞ (ht n hn) (flat t) := by
  have hr : ContDiffAt ℝ ∞ reduced (flat t) :=
    (contDiffAt_fst.comp _ contDiffAt_snd).prodMk (contDiffAt_const.prodMk
      ((contDiffAt_snd.comp _ contDiffAt_snd).prodMk contDiffAt_const))
  exact (scalar_fields_contDiffAt _ reduced n hn (inverse_at_flat t) hr
    ((inverse_positive t).mono fun s h => h _)).1

theorem ht_flat (t : ℝ) : ht n hn (flat t) = t := by
  simp [ht,flat,reduced,height,slopeNormSq,profileHeight_zero_slope]

theorem z_smooth : ContDiff ℝ ∞ zValue := contDiff_fst.comp contDiff_snd

theorem ht_flat_derivative (t : ℝ) :
    fderiv ℝ (ht n hn) (flat t) = fderiv ℝ zValue (flat t) := by
  have h : IsLocalMax (fun s => ht n hn s - zValue s) (flat t) := by
    refine Eventually.of_forall fun s => ?_
    change ht n hn s - zValue s ≤ ht n hn (flat t) - t
    rw [ht_flat,sub_self,sub_nonpos]
    exact (profileHeight_bounds n hn (zValue s,Real.sqrt (slopeNormSq s.1⁻¹ (reduced s)))).2
  have he := h.fderiv_eq_zero
  rw [fderiv_fun_sub ((ht_smooth n hn t).differentiableAt (by simp))
    (z_smooth.differentiable (by simp) _),sub_eq_zero] at he
  exact he

theorem flux_flat : fluxMat n hn (flat 0) = (4:ℝ) • (1 : CovariantTensor) := by
  have hh : height (flat 0).1⁻¹ n hn (reduced (flat 0)) = 0 := ht_flat n hn 0
  rw [fluxMat,mat_flat]
  congr 1
  rw [factor,conformalWeight,denominator,hh]
  simp [vol,flat,slopeNormSq,reduced,profileLapse_zero]

end JSPPenrose.FixedProfileJet.Exterior
