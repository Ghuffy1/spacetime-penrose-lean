module

public import JSPPenrose.PoissonMorreyGradientHolder
public import JSPPenrose.NaturalGrowthHolderRepresentative

/-! The bounded weak Poisson graph has a continuous representative for its actual Morrey datum. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1600000

open Filter MeasureTheory Metric Set EllipticPdes
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NonlinearEvans
open scoped ENNReal RealInnerProductSpace Topology

theorem exists_bounded_poisson_morrey_continuous_representative
    (center : SpatialPoint) (radius commonRadius massCoefficient beta valueBound : ℝ)
    (hradius : 0 < radius) (hsmall : 4 * radius ≤ commonRadius)
    (hcommon : 0 < commonRadius) (hcommonUnit : commonRadius ≤ 1)
    (hmassCoefficient : 0 ≤ massCoefficient) (hbeta : 0 < beta) (hbetaUpper : beta ≤ 2)
    (hvalueBound : 0 ≤ valueBound)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (source : SpatialPoint → ℝ) (hsource : Measurable source)
    (hintegrable : IntegrableOn source (ball center radius))
    (hbound : ∀ᵐ point ∂volume.restrict (ball center radius), |graph 0 point| ≤ valueBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (vectorOfClasses (fun row => graph row.succ) point) (gradient test point)) =
          ∫ point in ball center radius, source point * test point)
    (hmorrey : ∀ point size, 0 < size → size ≤ commonRadius →
      (volume.withDensity (fun other => ENNReal.ofReal |source other|)) (closedBall point size) ≤
        ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) :
    ∃ representative : SpatialPoint → ℝ,
      ContinuousOn representative (ball center (radius / 2)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 2))] graph 0) ∧
      (∀ point ∈ ball center (radius / 2), |representative point| ≤ valueBound) := by
  let region := ball center radius
  let : IsFiniteMeasure (volume.restrict region) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let derivative := vectorOfClasses (fun row => graph row.succ)
  have hvalueIntegrable : IntegrableOn (fun point => graph 0 point) region :=
    (Lp.memLp (graph 0)).integrable (by norm_num)
  have hfirstIntegrable (row : SpatialIndex) : IntegrableOn (fun point => graph row.succ point) region :=
    (Lp.memLp (graph row.succ)).integrable (by norm_num)
  have hweak := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
    hvalueIntegrable.locallyIntegrableOn (fun row => (hfirstIntegrable row).locallyIntegrableOn)).mp
      (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph)
  have hderivativeEqual :
      gradCLM (fun row point => graph row.succ point) =ᵐ[volume.restrict region]
        (fun point => innerSL ℝ (derivative point)) := by
    filter_upwards [vectorOfClasses_ae (fun row => graph row.succ)] with point hp
    apply ContinuousLinearMap.ext
    intro vector
    rw [gradCLM_apply]
    change inner ℝ (WithLp.toLp 2 (fun row => graph row.succ point)) vector =
      inner ℝ (derivative point) vector
    exact congrArg (fun value => inner ℝ value vector) hp.symm
  have hactualWeak : HasWeakFDerivOn ⟨region, isOpen_ball⟩ (fun point => graph 0 point)
      (fun point => innerSL ℝ (derivative point)) volume :=
    hweak.congr_ae Filter.EventuallyEq.rfl hderivativeEqual
  have hmorreyBall (point : SpatialPoint) (size : ℝ) (hsize : 0 < size)
      (hsizeSmall : size ≤ commonRadius) :
      (∫⁻ other in ball point size, ENNReal.ofReal |source other|) ≤
        ENNReal.ofReal (massCoefficient * size ^ (1 + beta)) := by
    rw [← withDensity_apply _ measurableSet_ball]
    exact (measure_mono ball_subset_closedBall).trans (hmorrey point size hsize hsizeSmall)
  have hweakEquation (test : testFunctions region) :
      (∫ point in region, inner ℝ
        ((ContinuousLinearMap.id ℝ SpatialPoint) (derivative point) +
          (0 : Lp SpatialPoint 2 (volume.restrict region)) point)
        (gradient (test : SpatialPoint → ℝ) point)) =
          ∫ point in region, -(-source point) * (test : SpatialPoint → ℝ) point := by
    have hzero : (0 : Lp SpatialPoint 2 (volume.restrict region))
        =ᵐ[volume.restrict region] (0 : SpatialPoint → SpatialPoint) := Lp.coeFn_zero _ _ _
    have hleft : (∫ point in region, inner ℝ
        ((ContinuousLinearMap.id ℝ SpatialPoint) (derivative point) +
          (0 : Lp SpatialPoint 2 (volume.restrict region)) point)
        (gradient (test : SpatialPoint → ℝ) point)) =
        ∫ point in region, inner ℝ (derivative point) (gradient (test : SpatialPoint → ℝ) point) := by
      apply integral_congr_ae
      filter_upwards [hzero] with point hp
      simp only [ContinuousLinearMap.id_apply, hp, Pi.zero_apply, add_zero]
    rw [hleft]
    simpa only [neg_neg, derivative, region] using! hequation (test : SpatialPoint → ℝ) test.property
  obtain ⟨exponent, hexponent, constant, hconstant, hrepresentative⟩ :=
    exists_uniform_natural_growth_holder_representative commonRadius massCoefficient beta
      1 1 0 0 valueBound radius hcommon hcommonUnit hmassCoefficient hbeta hbetaUpper
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hvalueBound hradius hsmall
  obtain ⟨representative, hcontinuous, hequal, hrepresentativeBound, _⟩ :=
    hrepresentative center (fun _ => ContinuousLinearMap.id ℝ SpatialPoint)
      aestronglyMeasurable_const
      (Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ vector => by
        simp only [ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq]
        exact le_rfl)
      (0 : Lp SpatialPoint 2 (volume.restrict region))
      (fun point => graph 0 point) derivative (fun point => -source point) (fun point => |source point|)
      hactualWeak (Lp.stronglyMeasurable (graph 0)).measurable (Lp.memLp _)
      hintegrable.neg
      (by simpa only [Real.norm_eq_abs] using hintegrable.norm)
      (by simpa only [Real.norm_eq_abs] using hsource.norm)
      (Eventually.of_forall fun _ => abs_nonneg _) hweakEquation hbound
      (Eventually.of_forall fun point => by
        simpa only [abs_neg, zero_mul, zero_add] using le_refl (|source point|))
      (by simpa only [norm_zero] using
        ((Lp.coeFn_zero SpatialPoint 2 (volume.restrict region)).mono fun point hp => by
          rw [hp]; simp)) hmorreyBall
  exact ⟨representative, hcontinuous, hequal, hrepresentativeBound⟩

end

end JSPPenrose
