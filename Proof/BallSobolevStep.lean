import ActiveBallEnergy
import WeightedChartSobolev
import JSPPenrose.DeGiorgiBallCutoff
import Mathlib.Topology.TietzeExtension

/-! The weighted Sobolev test on a compactly supported exponential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

/-- Extend the positive chart weight on a closed ball while preserving all
of its values there. The continuous extension is used only in the Sobolev
inequality and to define the measure in the iteration. -/
theorem extend_positive_ball_weight (K : Set SpatialPoint) (hK : IsClosed K) (X : SpatialPoint → ℝ)
    (hc : ContinuousOn X K) (hp : ∀ y∈K, 0<X y) :
    ∃ w : SpatialPoint → ℝ, Continuous w ∧ (∀ y, 0<w y) ∧ EqOn w X K := by
  let g : C(K,ℝ) := ⟨fun y => Real.log (X y),continuousOn_iff_continuous_domRestrict.mp (hc.log (fun y hy => (hp y hy).ne'))⟩
  obtain ⟨G,eq⟩ := g.exists_restrict_eq hK
  refine ⟨fun y => Real.exp (G y),Real.continuous_exp.comp G.continuous,fun _ => Real.exp_pos _,?_⟩
  intro y hy
  have value : G y=Real.log (X y) := DFunLike.congr_fun eq ⟨y,hy⟩
  change Real.exp (G y)=X y
  rw [value,Real.exp_log (hp y hy)]

theorem exponential_cutoff_regular {U : Set SpatialPoint} (ho : IsOpen U) (z η : SpatialPoint → ℝ) (k : ℝ)
    (hz : ContDiffOn ℝ 1 z U) (hη : ContDiff ℝ 1 η) (support : tsupport η⊆U) :
    let ψ := fun y => η y*Real.exp (k*z y)
    tsupport ψ⊆tsupport η ∧ ContDiff ℝ 1 ψ := by
  intro ψ
  have incl : tsupport ψ⊆tsupport η := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra out
    exact hy (by simp only [ψ,image_eq_zero_of_notMem_tsupport out,zero_mul])
  refine ⟨incl,contDiff_iff_contDiffAt.mpr fun y => ?_⟩
  by_cases hy : y∈tsupport η
  · exact hη.contDiffAt.mul (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul
      (hz.contDiffAt (ho.mem_nhds (support hy)))))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (incl h))

private theorem split_cutoff_energy {X E n v u d k : ℝ} (hx : 1≤X)
    (hd : 0≤d) (hk : 1≤k) (bound : d≤E*(u+|n| * k*v)) :
    d^2/X ≤ 2*(E^2*X*(u^2+k*n^2))+2*k*(E^2*X*n^2*(X+k*(X^2)⁻¹*v^2)) ∧
    (X*|n*E|)^2≤E^2*X*n^2*(X+k*(X^2)⁻¹*v^2) := by
  have xp := zero_lt_one.trans_le hx
  have kpos := zero_lt_one.trans_le hk
  have d2 := pow_le_pow_left₀ hd bound 2
  have mixed : (u+|n| * k*v)^2≤2*u^2+2*(|n| * k*v)^2 := by nlinarith only [sq_nonneg (u-|n| * k*v)]
  have mass : E^2*X*n^2*(X+k*(X^2)⁻¹*v^2)=E^2*n^2*X^2+k*E^2*n^2*v^2/X := by
    field_simp
  have cut : E^2*u^2 ≤ (E^2*X*u^2)*X := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hx 2) (mul_nonneg (sq_nonneg E) (sq_nonneg u))]
  have excess : 0≤E^2*X*(k*n^2) := by positivity
  have grad : d^2≤2*(E^2*u^2)+2*(k^2*E^2*n^2*v^2) := by
    rw [mul_pow] at d2
    have cmp := mul_le_mul_of_nonneg_left mixed (sq_nonneg E)
    simp only [mul_pow,sq_abs] at cmp
    linarith only [d2,cmp]
  rw [mass]
  constructor
  · apply (div_le_iff₀ xp).mpr
    have id : (2*(E^2*X*(u^2+k*n^2))+2*k*(E^2*n^2*X^2+k*E^2*n^2*v^2/X))*X=
        2*(E^2*X*u^2)*X+2*k^2*E^2*n^2*v^2+2*(E^2*X*(k*n^2))*X+2*k*(E^2*n^2*X^2)*X := by
      field_simp
      ring
    rw [id]
    linarith only [grad,cut,mul_nonneg excess xp.le,show 0≤k*(E^2*n^2*X^2)*X by positivity]
  · rw [mul_pow,sq_abs,mul_pow]
    linarith only [show 0≤k*E^2*n^2*v^2/X by positivity]

theorem cutoff_gradient_and_value (z X η : SpatialPoint → ℝ) (k : ℝ) (y : SpatialPoint)
    (hz : DifferentiableAt ℝ z y) (hη : DifferentiableAt ℝ η y) (hx : 1≤X y) (hk : 1≤k) :
    let ψ := fun q => η q*Real.exp (k*z q)
    ‖fderiv ℝ ψ y‖^2/X y ≤ 2*ballPowerError k z X η y+2*k*ballPowerEnergy k z X η y ∧
    (X y*|ψ y|)^2≤ballPowerEnergy k z X η y := by
  intro ψ
  let E := Real.exp (k*z y)
  have fd := (hη.hasFDerivAt.mul ((hz.hasFDerivAt.const_mul k).exp)).fderiv
  have bound : ‖fderiv ℝ ψ y‖≤E*(‖fderiv ℝ η y‖+|η y| * k*‖fderiv ℝ z y‖) := by
    rw [show fderiv ℝ ψ y=_ from fd]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_nonneg (zero_le_one.trans hk)]
    dsimp only [E]
    linarith
  have cmp := split_cutoff_energy hx (norm_nonneg _) hk bound
  have e2 : E^2=Real.exp (2*k*z y) := by
    rw [pow_two,←Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [e2] at cmp
  exact cmp

end JSPPenrose.FixedProfileJet
