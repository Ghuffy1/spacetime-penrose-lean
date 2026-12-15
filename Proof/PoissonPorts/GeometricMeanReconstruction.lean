module

public import JSPPenrose.WeakCampanatoNormalization
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Tactic

/-!
Uniform geometric L2 mean-excess decay gives a continuous Holder
representative of the original vector field. The mean limits and their
almost-everywhere identification are derived from the L2 hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ENNReal NNReal RealInnerProductSpace Topology

private theorem ball_volume_real (point : SpatialPoint) {radius : ℝ}
    (hradius : 0 < radius) :
    volume.real (ball point radius) = radius ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hradius.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

private theorem ball_mean_comparison
    (outerCenter innerCenter : SpatialPoint) {radius scale : ℝ}
    (hradius : 0 < radius) (hscale : 0 < scale)
    (hsubset : ball innerCenter (scale * radius) ⊆ ball outerCenter radius)
    (field : SpatialPoint → SpatialPoint)
    (hfield : MemLp field 2 (volume.restrict (ball outerCenter radius))) :
    ‖average (volume.restrict (ball innerCenter (scale * radius))) field -
        average (volume.restrict (ball outerCenter radius)) field‖ ≤
      Real.sqrt ((scale ^ 3)⁻¹) *
        rmsDeviation (volume.restrict (ball outerCenter radius)) field := by
  letI : IsFiniteMeasure (volume.restrict (ball outerCenter radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  letI : IsFiniteMeasure (volume.restrict (ball innerCenter (scale * radius))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  apply nested_mean_increment_of_measure_ratio volume hsubset field hfield
    (factor := Real.sqrt ((scale ^ 3)⁻¹))
  · exact Real.sqrt_nonneg _
  · simp only [measureReal_restrict_apply_univ]
    rw [ball_volume_real _ hradius, ball_volume_real _ (mul_pos hscale hradius),
      Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hscale.le 3)), mul_pow]
    field_simp [hscale.ne'] <;> ring
  · rw [measureReal_restrict_apply_univ, ball_volume_real _ (mul_pos hscale hradius)]
    positivity
  · rw [measureReal_restrict_apply_univ, ball_volume_real _ hradius]
    positivity

/-- The factor is `sqrt (scale^(-3))`, the square root of the ratio of
successive ball volumes. The conclusion uses the original L2 field. -/
theorem exists_holder_representative_of_geometric_mean_excess
    (center : SpatialPoint) (radius scale rate bound exponent : ℝ)
    (hradius : 0 < radius) (hscale : 0 < scale) (hscaleSmall : scale < 1)
    (hrate : 0 < rate) (hrateSmall : rate < 1) (hbound : 0 ≤ bound)
    (hexponent : 0 < exponent) (hscaleExponent : scale ^ exponent = rate)
    (field : SpatialPoint → SpatialPoint)
    (hfield : MemLp field 2 (volume.restrict (ball center (2 * radius))))
    (hexcess : ∀ point ∈ ball center radius, ∀ index : ℕ,
      rmsDeviation (volume.restrict (ball point (radius * scale ^ index))) field ≤
        bound * rate ^ index) :
    let factor := Real.sqrt ((scale ^ 3)⁻¹)
    let tail := factor * bound / (1 - rate)
    let innerRadius := (1 - scale) * radius / 2
    let holderConstant := 2 * tail / (scale * (1 - scale) * radius) ^ exponent
    ∃ representative : SpatialPoint → SpatialPoint,
      (∀ point ∈ ball center radius,
        Tendsto (fun index : ℕ =>
          average (volume.restrict (ball point (radius * scale ^ index))) field)
          atTop (𝓝 (representative point))) ∧
      (∀ point ∈ ball center radius, ∀ index : ℕ,
        ‖representative point -
          average (volume.restrict (ball point (radius * scale ^ index))) field‖ ≤
            tail * rate ^ index) ∧
      (representative =ᵐ[volume.restrict (ball center radius)] field) ∧
      (∀ first ∈ ball center innerRadius, ∀ second ∈ ball center innerRadius,
        ‖representative first - representative second‖ ≤
          holderConstant * dist first second ^ exponent) ∧
      ContinuousOn representative (ball center innerRadius) := by
  classical
  dsimp only
  let factor := Real.sqrt ((scale ^ 3)⁻¹)
  let tail := factor * bound / (1 - rate)
  let innerRadius := (1 - scale) * radius / 2
  let holderConstant := 2 * tail / (scale * (1 - scale) * radius) ^ exponent
  let radii := fun index : ℕ => radius * scale ^ index
  let means := fun (point : SpatialPoint) (index : ℕ) =>
    average (volume.restrict (ball point (radii index))) field
  have hfactor : 0 ≤ factor := Real.sqrt_nonneg _
  have htail : 0 ≤ tail := div_nonneg (mul_nonneg hfactor hbound) (sub_pos.mpr hrateSmall).le
  have hradii (index : ℕ) : 0 < radii index := mul_pos hradius (pow_pos hscale index)
  have hradiiLe (index : ℕ) : radii index ≤ radius := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := index) hscale.le hscaleSmall.le) hradius.le).trans_eq
      (mul_one radius)
  have hradiiSucc (index : ℕ) : radii (index + 1) = scale * radii index := by
    dsimp only [radii]
    rw [pow_succ]
    ring
  have hclosedSubset (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      closedBall point (radii index) ⊆ ball center (2 * radius) := by
    apply closedBall_subset_ball'
    have hdist : dist point center < radius := hpoint
    linarith [hradiiLe index]
  have hlocal (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      MemLp field 2 (volume.restrict (ball point (radii index))) :=
    hfield.mono_measure (Measure.restrict_mono
      (ball_subset_closedBall.trans (hclosedSubset point hpoint index)) le_rfl)
  have hstep (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      ‖means point (index + 1) - means point index‖ ≤ factor * bound * rate ^ index := by
    have hsubset : ball point (scale * radii index) ⊆ ball point (radii index) :=
      ball_subset_ball (mul_le_of_le_one_left (hradii index).le hscaleSmall.le)
    have hcomparison := ball_mean_comparison point point (hradii index) hscale hsubset field
      (hlocal point hpoint index)
    rw [← hradiiSucc index] at hcomparison
    calc
      _ ≤ factor * rmsDeviation (volume.restrict (ball point (radii index))) field := hcomparison
      _ ≤ factor * (bound * rate ^ index) :=
        mul_le_mul_of_nonneg_left (hexcess point hpoint index) hfactor
      _ = factor * bound * rate ^ index := by ring
  have hexists (point : ball center radius) : ∃ value : SpatialPoint,
      Tendsto (means point) atTop (𝓝 value) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric rate (factor * bound) hrateSmall
    intro index
    simpa only [dist_eq_norm, norm_sub_rev] using hstep point point.property index
  choose limit hlimit using hexists
  let representative : SpatialPoint → SpatialPoint := fun point =>
    if hpoint : point ∈ ball center radius then limit ⟨point, hpoint⟩ else 0
  have hlimitRepresentative (point : SpatialPoint) (hpoint : point ∈ ball center radius) :
      Tendsto (means point) atTop (𝓝 (representative point)) := by
    simpa only [representative, dif_pos hpoint] using hlimit ⟨point, hpoint⟩
  have htailRepresentative (point : SpatialPoint) (hpoint : point ∈ ball center radius)
      (index : ℕ) : ‖representative point - means point index‖ ≤ tail * rate ^ index := by
    have h := dist_le_of_le_geometric_of_tendsto rate (factor * bound) hrateSmall
      (fun index => by
        simpa only [dist_eq_norm, norm_sub_rev] using hstep point hpoint index)
      (hlimitRepresentative point hpoint) index
    calc
      _ = dist (means point index) (representative point) := by
        rw [dist_eq_norm, norm_sub_rev]
      _ ≤ factor * bound * rate ^ index / (1 - rate) := h
      _ = tail * rate ^ index := by dsimp only [tail]; ring
  have hequal : representative =ᵐ[volume.restrict (ball center radius)] field := by
    letI : IsFiniteMeasure (volume.restrict (ball center (2 * radius))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    let extension := (ball center (2 * radius)).indicator field
    have hextension : Integrable extension volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hfield)
    have hradiiZero : Tendsto radii atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall hradii⟩
      simpa only [radii, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hscale.le hscaleSmall).const_mul radius
    have hdifferentiation := IsUnifLocDoublingMeasure.ae_tendsto_average volume
      hextension.locallyIntegrable 1
    filter_upwards [ae_restrict_of_ae hdifferentiation, ae_restrict_mem measurableSet_ball]
      with point hpointLimit hpoint
    have hclosedAverage (index : ℕ) :
        average (volume.restrict (closedBall point (radii index))) extension = means point index := by
      calc
        _ = average (volume.restrict (closedBall point (radii index))) field := by
          apply setAverage_congr_fun measurableSet_closedBall
          exact Eventually.of_forall fun other hother =>
            indicator_of_mem (hclosedSubset point hpoint index hother) field
        _ = average (volume.restrict (ball point (radii index))) field := by
          apply setAverage_congr
          apply ae_eq_set.mpr
          constructor
          · simpa only [closedBall_sdiff_ball] using Measure.addHaar_sphere volume point (radii index)
          · simp only [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
    have hpointContained : point ∈ ball center (2 * radius) :=
      (ball_subset_ball (by linarith : radius ≤ 2 * radius)) hpoint
    have hextensionPoint : extension point = field point := indicator_of_mem hpointContained field
    have hfieldLimit := hpointLimit (fun _ : ℕ => point) radii hradiiZero
      (Eventually.of_forall fun index => by
        simp only [mem_closedBall, dist_self, one_mul]
        exact (hradii index).le)
    have hfieldLimit' : Tendsto (means point) atTop (𝓝 (field point)) := by
      change Tendsto
        (fun index => average (volume.restrict (closedBall point (radii index))) extension)
        atTop (𝓝 (extension point)) at hfieldLimit
      simpa only [hclosedAverage, hextensionPoint] using hfieldLimit
    exact tendsto_nhds_unique (hlimitRepresentative point hpoint) hfieldLimit'
  have hcommon (first second : SpatialPoint) (hfirst : first ∈ ball center radius)
      (hsecond : second ∈ ball center radius) (index : ℕ)
      (hdistance : dist first second ≤ (1 - scale) * radii index) :
      ‖representative first - representative second‖ ≤ 2 * tail * rate ^ index := by
    have hscaleStep : scale * radii index + (1 - scale) * radii index = radii index := by ring
    have hsubset : ball second (scale * radii index) ⊆ ball first (radii index) := by
      apply ball_subset_ball'
      rw [dist_comm second first]
      linarith only [hdistance, hscaleStep]
    have hcomparison := ball_mean_comparison first second (hradii index) hscale hsubset field
      (hlocal first hfirst index)
    rw [← hradiiSucc index] at hcomparison
    have hsecondMean : ‖means second (index + 1) - means first index‖ ≤
        factor * bound * rate ^ index :=
      hcomparison.trans (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hexcess first hfirst index) hfactor)
    have hmeanDistance : ‖means first (index + 1) - means second (index + 1)‖ ≤
        2 * factor * bound * rate ^ index := by
      have htriangle := norm_sub_le_norm_sub_add_norm_sub (means first (index + 1)) (means first index)
        (means second (index + 1))
      rw [norm_sub_rev (means first index) (means second (index + 1))] at htriangle
      nlinarith only [htriangle, hstep first hfirst index, hsecondMean]
    have hfirstTail := htailRepresentative first hfirst (index + 1)
    have hsecondTail := htailRepresentative second hsecond (index + 1)
    have htriangleFirst := norm_sub_le_norm_sub_add_norm_sub (representative first) (means first (index + 1))
      (representative second)
    have htriangleSecond := norm_sub_le_norm_sub_add_norm_sub (means first (index + 1)) (means second (index + 1))
      (representative second)
    rw [norm_sub_rev (means second (index + 1)) (representative second)] at htriangleSecond
    calc
      _ ≤ tail * rate ^ (index + 1) +
          (2 * factor * bound * rate ^ index + tail * rate ^ (index + 1)) := by
        linarith only [hfirstTail, hsecondTail, htriangleFirst, htriangleSecond, hmeanDistance]
      _ = 2 * tail * rate ^ index := by
        dsimp only [tail]
        simp only [pow_succ]
        field_simp [(sub_pos.mpr hrateSmall).ne'] <;> ring
  have hinnerLe : innerRadius ≤ radius := by
    dsimp only [innerRadius]
    nlinarith only [hradius, mul_pos hscale hradius]
  have hdenominator : 0 < scale * (1 - scale) * radius :=
    mul_pos (mul_pos hscale (sub_pos.mpr hscaleSmall)) hradius
  have hholderConstant : 0 ≤ holderConstant := by
    exact div_nonneg (mul_nonneg (by norm_num) htail) (Real.rpow_nonneg hdenominator.le _)
  have hholder (first : SpatialPoint) (hfirst : first ∈ ball center innerRadius)
      (second : SpatialPoint) (hsecond : second ∈ ball center innerRadius) :
      ‖representative first - representative second‖ ≤
        holderConstant * dist first second ^ exponent := by
    by_cases hequalPoints : first = second
    · subst second
      simp only [sub_self, norm_zero]
      exact mul_nonneg hholderConstant (Real.rpow_nonneg dist_nonneg _)
    have hdistance : 0 < dist first second := dist_pos.mpr hequalPoints
    have hscaleRadius : 0 < (1 - scale) * radius := mul_pos (sub_pos.mpr hscaleSmall) hradius
    have hsmallDistance : dist first second < (1 - scale) * radius := by
      have hfirstDistance : dist first center < innerRadius := hfirst
      have hsecondDistance : dist second center < innerRadius := hsecond
      have htriangle := dist_triangle first center second
      rw [dist_comm center second] at htriangle
      dsimp only [innerRadius] at hfirstDistance hsecondDistance
      linarith
    obtain ⟨index, hnearLower, hnearUpper⟩ := exists_nat_pow_near_of_lt_one
      (div_pos hdistance hscaleRadius) ((div_le_one₀ hscaleRadius).mpr hsmallDistance.le)
      hscale hscaleSmall
    have hnearUpper' : dist first second ≤ (1 - scale) * radii index := by
      have h := (div_le_iff₀ hscaleRadius).mp hnearUpper
      calc
        _ ≤ scale ^ index * ((1 - scale) * radius) := h
        _ = (1 - scale) * radii index := by dsimp only [radii]; ring
    have hpowerBound : scale ^ index ≤ dist first second / (scale * (1 - scale) * radius) := by
      apply (le_div_iff₀ hdenominator).mpr
      have h := (lt_div_iff₀ hscaleRadius).mp hnearLower
      rw [pow_succ] at h
      calc
        _ = (scale ^ index * scale) * ((1 - scale) * radius) := by ring
        _ ≤ dist first second := h.le
    have hratePower : rate ^ index = (scale ^ index) ^ exponent := by
      rw [← hscaleExponent]
      exact Real.rpow_pow_comm hscale.le exponent index
    calc
      _ ≤ 2 * tail * rate ^ index := hcommon first second
        (ball_subset_ball hinnerLe hfirst) (ball_subset_ball hinnerLe hsecond) index hnearUpper'
      _ = (2 * tail) * (scale ^ index) ^ exponent := by rw [hratePower]
      _ ≤ (2 * tail) * (dist first second / (scale * (1 - scale) * radius)) ^ exponent :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (pow_nonneg hscale.le index) hpowerBound hexponent.le)
          (mul_nonneg (by norm_num) htail)
      _ = holderConstant * dist first second ^ exponent := by
        rw [Real.div_rpow dist_nonneg hdenominator.le]
        dsimp only [holderConstant]
        ring
  have hholderOn : HolderOnWith (Real.toNNReal holderConstant) (Real.toNNReal exponent)
      representative (ball center innerRadius) := by
    intro first hfirst second hsecond
    have hreal : dist (representative first) (representative second) ≤
        holderConstant * dist first second ^ exponent := by
      simpa only [dist_eq_norm] using hholder first hfirst second hsecond
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul hholderConstant,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hexponent.le,
      ← edist_dist, ← edist_dist] at h
    change edist (representative first) (representative second) ≤
      (Real.toNNReal holderConstant : ℝ≥0∞) * edist first second ^
        (Real.toNNReal exponent : ℝ)
    simpa only [ENNReal.ofReal, Real.coe_toNNReal exponent hexponent.le] using h
  refine ⟨representative, hlimitRepresentative, htailRepresentative, hequal, hholder, ?_⟩
  exact hholderOn.continuousOn (Real.toNNReal_pos.mpr hexponent)

end

end JSPPenrose.Campanato
