import JSPPenrose.ChartFluxEquation
import JSPPenrose.MetricProfileEllipticExtension

/-! Joint continuity of the derivative with respect to slope, including the uniformly elliptic extension outside the prescribed slope ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open JSPPenrose.CoupledWarp

def boundedProfileFlux (scale : ℝ) (h : 0 < scale) (q : ℝ × SpatialPoint) :=
  viscousProfileFlux scale h 0 q.1 q.2

theorem boundedProfileFlux_smooth (scale : ℝ) (h : 0 < scale) :
    ContDiff ℝ ∞ (boundedProfileFlux scale h) := by
  have hh := profileHeight_contDiff (V := SpatialPoint) scale h
  have hl := (profileLapse_contDiff scale).comp hh
  have hd : ContDiff ℝ ∞ (fun q : ℝ × SpatialPoint =>
      heightDenominator (profileLapse scale) (profileHeight scale h q) q.2) :=
    contDiff_const.add ((hl.pow 2).mul (contDiff_snd.norm_sq ℝ))
  have w := hl.div (hd.sqrt (fun x => (heightDenominator_pos _ _ _).ne'))
    (fun x => (Real.sqrt_pos.mpr (heightDenominator_pos _ _ _)).ne')
  exact (w.smul contDiff_snd).add ((contDiff_const (c := (0:ℝ))).smul contDiff_snd)

def profileSlopeFamily (scale : ℝ) (h : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density : SpatialPoint → ℝ)
    (P : ℝ) (x : SpatialPoint) (z : ℝ) : SpatialPoint → SpatialPoint :=
  metricProfileEllipticExtension scale h frame density (fun _ => z) P x

theorem profileSlopeFamily_continuous_derivative (scale : ℝ) (h : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density : SpatialPoint → ℝ)
    (P : ℝ) (hf : Continuous frame) (hd : Continuous density) :
    Continuous (fun a : SpatialPoint × ℝ × SpatialPoint =>
      fderiv ℝ (profileSlopeFamily scale h frame density P a.1 a.2.1) a.2.2) := by
  let G := boundedProfileFlux scale h
  have hg : ContDiff ℝ ∞ G := boundedProfileFlux_smooth scale h
  let T := fun x : SpatialPoint => (0 : SpatialPoint →L[ℝ] ℝ).prod (frame x)
  let L := fun (x : SpatialPoint) (z : ℝ) (v : SpatialPoint) =>
    density x • (frame x).adjoint.comp ((fderiv ℝ G (z,frame x v)).comp (T x)) +
    fderiv ℝ (radialSlopeTail P) v
  have eq (x : SpatialPoint) (z : ℝ) (v : SpatialPoint) :
      fderiv ℝ (profileSlopeFamily scale h frame density P x z) v = L x z v := by
    have d : HasFDerivAt (fun y => (z,frame x y)) (T x) v :=
      (hasFDerivAt_const z v (𝕜 := ℝ)).prodMk (frame x).hasFDerivAt
    have g := (hg.differentiable (by simp) (z,frame x v)).hasFDerivAt.comp v d
    have add := (((frame x).adjoint.hasFDerivAt.comp v g).const_smul (density x)).add
      (((radialSlopeTail_contDiff P).differentiable (by simp) v).hasFDerivAt)
    exact add.fderiv
  simp_rw [eq]
  have hF : Continuous (fun a : SpatialPoint × ℝ × SpatialPoint => frame a.1) :=
    hf.comp continuous_fst
  have hq : Continuous (fun a : SpatialPoint × ℝ × SpatialPoint => (a.2.1,frame a.1 a.2.2)) :=
    continuous_snd.fst.prodMk (hF.clm_apply continuous_snd.snd)
  have hv : Continuous (fun a : SpatialPoint × ℝ × SpatialPoint => T a.1) :=
    (continuous_const (y := ContinuousLinearMap.inr ℝ ℝ SpatialPoint)).clm_comp hF
  have hadj : Continuous (fun a : SpatialPoint × ℝ × SpatialPoint => (frame a.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hF
  exact ((hd.comp continuous_fst).smul (hadj.clm_comp
    (((hg.continuous_fderiv (by simp)).comp hq).clm_comp hv))).add
      (((radialSlopeTail_contDiff P).continuous_fderiv (by simp)).comp continuous_snd.snd)

end JSPPenrose.CompactFlatHessian
