import JSPPenrose.NormalizeSphere

/-! Exact ADM charges of a Coulomb conformal perturbation for either sign of the parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {U W : SpatialVectorField X} {p₀ : X}
local notation "I₃" => SpatialIndex


local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
variable {s : ℝ}

omit [T2Space X] in
lemma Scalar.germ (h : Scalar e f a) :
    ∀ᶠ z in 𝓕, f ∘ e.chart.symm =ᶠ[𝓝 z] a := by
  obtain ⟨K,hK,hh⟩ := mem_cocompact.mp h.infinity
  filter_upwards [hK.compl_mem_cocompact] with z hk
  exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hk) hh

omit [T2Space X] in
lemma Scalar.decay (h : Scalar e f coulomb) :
    DerivativeDecay 1 1 (f ∘ e.chart.symm) := by
  obtain ⟨L,hL,hh⟩ := ((eventually_gt_atTop (3:ℝ)).and (far _ h.germ)).exists
  refine ⟨1,one_pos,L,by linarith,?_⟩
  intro n hn z hz
  have h₃ := hL.trans hz
  have hp : 0 < ‖z‖ := by linarith
  have he := hh z hz.le
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,he.self_of_nhds,coulomb_value h₃.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le),Nat.cast_zero,add_zero,one_mul,
      Real.rpow_neg hp.le,Real.rpow_one]
  rw [norm_iteratedFDeriv_one,he.fderiv_eq,coulomb_force h₃,norm_neg,Nat.cast_one,one_mul,
    Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_one]
  change ‖(InnerProductSpace.toDual ℝ E) (Mean.force 1 z)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,← sq,← one_div,le_div_iff₀ (sq_pos_of_pos hp),mul_comm,
    force_scale h₃]

omit [T2Space X] in
lemma Scalar.flux (h : Scalar e f coulomb) :
    Tendsto (fun r => coordinateSphereIntegral r (radialDerivative (f ∘ e.chart.symm)))
      atTop (𝓝 (4 * Real.pi * (-1))) := by
  apply tendsto_const_nhds.congr'
  apply Eventually.mono (sphere_value (radialDerivative (f ∘ e.chart.symm)) (-1) _) (fun _ h => h.symm)
  filter_upwards [h.germ,tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with z he hz
  simpa only [radialDerivative,partialDerivative,he.fderiv_eq] using radial_coulomb hz

omit [T2Space X] in
theorem Scalar.charges (h : Scalar e f coulomb) (hd : e.HasRequiredDecay d)
    (q : ADMCharges 𝒈 𝒌) (s : ℝ) (hs : ∀ x, 0 < 1 + s * f x) :
    ∃ q' : ADMCharges (e.metricInCoordinates
        (d.conformal (fun x => 1 + s * f x) (affineConformalFactor_smooth f h.smooth s) hs))
      (e.tensorInCoordinates
        (d.conformal (fun x => 1 + s * f x) (affineConformalFactor_smooth f h.smooth s) hs)),
    q'.energy = q.energy + s * 2 ∧ q'.momentum = q.momentum := by
  obtain ⟨q',ha,hb⟩ := e.exists_conformal_admCharges_of_first_order_decay d _
    (affineConformalFactor_smooth f h.smooth s) hs hd 1 (by norm_num)
    (e.conformalPerturbation_factorDecay_of_first_order_decay f h.smooth s 1 h.decay)
    q _ (e.conformalPerturbation_radialFlux_limit f h.smooth s _ h.flux)
  exact ⟨q',by rw [ha]; field_simp; ring,hb⟩

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
