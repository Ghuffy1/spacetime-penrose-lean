import JSPPenrose.ADMEnergyExistence
import JSPPenrose.ExteriorTailIntegral

/-! A finite outer flux implies integrability for a nonnegative density equal to divergence plus an integrable error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory

theorem annulus_polar
    (source : SpatialPoint → ℝ) {lower upper : ℝ}
    (hlower : 0 ≤ lower) (horder : lower ≤ upper)
    (hintegrable : IntegrableOn source
      {point : SpatialPoint | lower < ‖point‖ ∧ ‖point‖ ≤ upper} volume) :
    (∫ point in {point : SpatialPoint | lower < ‖point‖ ∧ ‖point‖ ≤ upper}, source point) =
      ∫ radius in lower..upper, coordinateSphereIntegral radius source := by
  let annulus : Set SpatialPoint := {point | lower < ‖point‖ ∧ ‖point‖ ≤ upper}
  have hannulus : MeasurableSet annulus :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hextension : Integrable (annulus.indicator source) (volume : Measure SpatialPoint) :=
    (integrable_indicator_iff hannulus).mpr hintegrable
  have hsphere (radius : ℝ) (hradius : 0 < radius) :
      coordinateSphereIntegral radius (annulus.indicator source) =
        (Ioc lower upper).indicator
          (fun value => coordinateSphereIntegral value source) radius := by
    by_cases hmember : radius ∈ Ioc lower upper
    · rw [indicator_of_mem hmember]
      unfold coordinateSphereIntegral
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun direction => by
        apply indicator_of_mem
        change lower < ‖radius • (direction : SpatialPoint)‖ ∧
          ‖radius • (direction : SpatialPoint)‖ ≤ upper
        simpa only [norm_coordinateSpherePoint hradius.le,mem_Ioc] using hmember
    · rw [indicator_of_notMem hmember]
      unfold coordinateSphereIntegral
      have hzero (direction : SpatialUnitSphere) :
          annulus.indicator source (radius • (direction : SpatialPoint)) = 0 := by
        apply indicator_of_notMem
        change ¬(lower < ‖radius • (direction : SpatialPoint)‖ ∧
          ‖radius • (direction : SpatialPoint)‖ ≤ upper)
        simpa only [norm_coordinateSpherePoint hradius.le,mem_Ioc] using hmember
      simp only [hzero, integral_zero, mul_zero]
  calc
    _ = ∫ point, annulus.indicator source point := (integral_indicator hannulus).symm
    _ = ∫ radius in Ioi (0 : ℝ),
        coordinateSphereIntegral radius (annulus.indicator source) :=
      integral_eq_integral_coordinateSphereIntegral hextension
    _ = ∫ radius in Ioi (0 : ℝ), (Ioc lower upper).indicator
        (fun value => coordinateSphereIntegral value source) radius :=
      setIntegral_congr_fun measurableSet_Ioi hsphere
    _ = ∫ radius in Ioc lower upper, coordinateSphereIntegral radius source := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc lower upper ⊆ Ioi (0:ℝ) from fun _ hpoint => hlower.trans_lt hpoint.1)]
    _ = _ := (intervalIntegral.integral_of_le horder).symm


theorem integrable_from_positive_flux {f b : SpatialPoint → ℝ} {V : SpatialPoint → CartesianPoint}
    {a L : ℝ} (ha : 0 < a)
    (hv : ∀ x : SpatialPoint, a < ‖x‖ → ContDiffAt ℝ (⊤:ℕ∞) V x)
    (hc : ContinuousOn f {x | a < ‖x‖})
    (hp : ∀ x : SpatialPoint, a < ‖x‖ → 0 ≤ f x)
    (he : ∀ x : SpatialPoint, a < ‖x‖ → f x = spatialDivergence V x + b x)
    (hb : IntegrableOn b {x | a < ‖x‖})
    (hl : Tendsto (fun r => coordinateSphereIntegral r (radialContraction V)) atTop (𝓝 L)) :
    IntegrableOn f {x | 2*a < ‖x‖} := by
  let T := {x : SpatialPoint | 2*a < ‖x‖}
  let S := fun R : ℝ => {x : SpatialPoint | ‖x‖ ≤ R}
  have ht : MeasurableSet T := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hi : T ⊆ {x | a < ‖x‖} := fun _ hx => (show a < 2*a by linarith).trans hx
  have ms (R : ℝ) : MeasurableSet (S R) := (isClosed_le continuous_norm continuous_const).measurableSet
  have cover : AECover (volume.restrict T) atTop S := by
    exact ⟨Eventually.of_forall fun x => eventually_ge_atTop ‖x‖,ms⟩
  have localInt (R : ℝ) : IntegrableOn f (S R ∩ T) := by
    have hk := (isCompact_closedBall (0:SpatialPoint) R).inter_right
      (isClosed_le (continuous_const (y:=2*a)) continuous_norm)
    have hs : closedBall (0:SpatialPoint) R ∩ {x | 2*a ≤ ‖x‖} ⊆ {x | a < ‖x‖} :=
      fun x hx => lt_of_lt_of_le (by linarith : a < 2*a) hx.2
    refine (ContinuousOn.integrableOn_compact hk (hc.mono hs)).mono_set ?_
    intro x hx
    exact ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.1),show 2*a ≤ ‖x‖ from le_of_lt hx.2⟩
  apply cover.integrable_of_integral_norm_bounded
    (L+1 - coordinateSphereIntegral (2*a) (radialContraction V) + ∫ x in T, ‖b x‖)
  · intro R
    rw [IntegrableOn,Measure.restrict_restrict (ms R)]
    exact localInt R
  filter_upwards [eventually_ge_atTop (2*a),hl.eventually (gt_mem_nhds (lt_add_one L))] with R hr hR
  rw [Measure.restrict_restrict (ms R)]
  have hh : IntegrableOn b (S R ∩ T) := (hb.mono_set hi).mono_set inter_subset_right
  have hsub : (fun x => f x - b x) =ᵐ[volume.restrict (S R ∩ T)] spatialDivergence V := by
    apply ae_restrict_of_forall_mem ((ms R).inter ht)
    exact fun x hx => sub_eq_of_eq_add (he x (hi hx.2))
  have hn : ∫ x in S R ∩ T, ‖f x‖ = ∫ x in S R ∩ T, f x := by
    apply setIntegral_congr_fun ((ms R).inter ht)
    exact fun x hx => Real.norm_of_nonneg (hp x (hi hx.2))
  have eq : ∫ x in S R ∩ T, f x - b x = coordinateSphereIntegral R (radialContraction V)
      - coordinateSphereIntegral (2*a) (radialContraction V) := by
    rw [integral_congr_ae hsub,coordinateFlux_sub_eq_intervalIntegral_divergence ha hv
      (by linarith : a < 2*a) hr,inter_comm]
    have hh' : IntegrableOn (spatialDivergence V) (T ∩ S R) := by
      rw [inter_comm]
      exact ((localInt R).sub hh).congr hsub
    exact annulus_polar _ (by positivity : 0 ≤ 2*a) hr hh'
  rw [integral_sub (localInt R) hh] at eq
  rw [hn,sub_eq_iff_eq_add.mp eq]
  apply add_le_add (sub_le_sub (le_of_lt hR) le_rfl)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  exact setIntegral_mono_set (hb.mono_set hi).norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => hx.2)

end JSPPenrose.FixedProfileJet.Exterior
