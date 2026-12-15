import JSPPenrose.EndStaticEnergy

/-! The chart derivative of the conformal metric, scaled by any radial weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}



namespace Static
open ContinuousLinearMap Develop
variable (P : Static M) (c : SmoothCoordinateChart M)

lemma flat_chart (y : SpatialPoint) :
    form c P.flat y = (P.scale (c.chart.symm y))^4 • form c P.h y := by
  ext v w
  rw [smul_apply,smul_apply,smul_eq_mul,form_at,form_at,P.flat_metric]

lemma lapse_diff {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    DifferentiableAt ℝ (P.L ∘ c.chart.symm) y :=
  (contMDiffAt_iff_contDiffAt.mp ((P.regular _).comp y
    (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)))).differentiableAt (by simp)

lemma scale_formula {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    HasFDerivAt (fun z => (P.scale (c.chart.symm z))^4)
      ((2 * P.scale (c.chart.symm y)^3) • fderiv ℝ (P.L ∘ c.chart.symm) y) y := by
  have hh : HasDerivAt (fun t : ℝ => ((1+t)/2)^4) (2 * P.scale (c.chart.symm y)^3)
      ((P.L ∘ c.chart.symm) y) := by
    have he := (((hasDerivAt_id' ((P.L ∘ c.chart.symm) y)).const_add 1).div_const 2).pow 4
    convert he using 1
    simp [scale]
    ring
  exact hh.comp_hasFDerivAt _ (P.lapse_diff c hy).hasFDerivAt

lemma flat_deriv {y : SpatialPoint} (hy : y ∈ c.chart.target) (r : ℝ) :
    r • fderiv ℝ (form c P.flat) y =
      (P.scale (c.chart.symm y))^4 • (r • fderiv ℝ (form c P.h) y) +
      smulRight ((2 * P.scale (c.chart.symm y)^3) •
        (r • fderiv ℝ (P.L ∘ c.chart.symm) y)) (form c P.h y) := by
  have hh := (P.scale_formula c hy).smul
    ((form_smooth c P.h hy).differentiableAt (by simp)).hasFDerivAt
  have hg : form c P.flat = (fun z => (P.scale (c.chart.symm z))^4) • form c P.h :=
    funext (P.flat_chart c)
  rw [hg,hh.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply,add_apply,smul_apply,smulRight_apply,add_apply,smul_apply,smul_apply,
    smulRight_apply,smul_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_add,smul_comm r ((P.scale (c.chart.symm y))^4),smul_smul,mul_left_comm,smul_smul]

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
