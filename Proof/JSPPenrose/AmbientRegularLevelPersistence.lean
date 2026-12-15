module

public import JSPPenrose.MetricGradient
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Compactness.Compact

/-!
Regular zero levels of actual ambient scalar functions persist under
small finite smooth perturbations on a fixed compact set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_add (data : SmoothInitialData M) {first second : M → ℝ} {point : M}
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point) :
    data.gradient (first + second) point = data.gradient first point + data.gradient second point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_add hfirst hsecond, map_add]

theorem gradient_const_mul (data : SmoothInitialData M)
    (scalar : ℝ) {function : M → ℝ} {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.gradient (fun other => scalar * function other) point =
      scalar • data.gradient function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_fun_mul mdifferentiableAt_const hfunction, mvfderiv_const,
    smul_zero, add_zero, map_smul]

theorem gradient_finset_sum (data : SmoothInitialData M)
    {ι : Type*} (indices : Finset ι) (functions : ι → M → ℝ)
    (hsmooth : ∀ index ∈ indices, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (functions index)) (point : M) :
    data.gradient (fun other => ∑ index ∈ indices, functions index other) point =
      ∑ index ∈ indices, data.gradient (functions index) point := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply (data.gradient_eq_zero_iff (fun _ : M => 0) point).mpr
    exact mvfderiv_const (0 : ℝ)
  | @insert index indices hindex inductionHypothesis =>
    simp only [Finset.mem_insert] at hsmooth
    simp only [Finset.sum_insert hindex]
    change data.gradient (functions index + fun other => ∑ i ∈ indices, functions i other) point =
      data.gradient (functions index) point + ∑ i ∈ indices, data.gradient (functions i) point
    rw [data.gradient_add
      ((hsmooth index (Or.inl rfl)).mdifferentiableAt (by simp))
      ((ContMDiff.sum (fun other hother => hsmooth other (Or.inr hother))).mdifferentiableAt (by simp))]
    rw [inductionHypothesis (fun other hother => hsmooth other (Or.inr hother))]

def finiteScalarPerturbation {ι : Type*} [Fintype ι] (function : M → ℝ)
    (directions : ι → M → ℝ) (parameter : ι → ℝ) : M → ℝ :=
  fun point => function point + ∑ index, parameter index * directions index point

theorem finiteScalarPerturbation_smooth {ι : Type*} [Fintype ι]
    {function : M → ℝ} {directions : ι → M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (directions index)) (parameter : ι → ℝ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (finiteScalarPerturbation function directions parameter) :=
  hfunction.add (ContMDiff.sum (fun index _ => contMDiff_const.mul (hdirections index)))

theorem finiteScalarPerturbation_gradient (data : SmoothInitialData M)
    {ι : Type*} [Fintype ι] {function : M → ℝ} {directions : ι → M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (directions index))
    (parameter : ι → ℝ) (point : M) :
    data.gradient (finiteScalarPerturbation function directions parameter) point =
      data.gradient function point +
        ∑ index, parameter index • data.gradient (directions index) point := by
  classical
  change data.gradient (function + fun other => ∑ index, parameter index * directions index other) point =
    data.gradient function point + ∑ index, parameter index • data.gradient (directions index) point
  have hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun other => ∑ index, parameter index * directions index other) :=
    ContMDiff.sum (fun index _ => contMDiff_const.mul (hdirections index))
  rw [data.gradient_add
    (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp))]
  rw [data.gradient_finset_sum Finset.univ
    (fun index other => parameter index * directions index other)
    (fun index _ => contMDiff_const.mul (hdirections index)) point]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  exact data.gradient_const_mul _ ((hdirections index).mdifferentiableAt (by simp))

theorem smooth_gradient_pairing_continuous (data : SmoothInitialData M) {first second : M → ℝ}
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) :
    Continuous (fun point => data.metric.inner point
      (data.gradient first point) (data.gradient second point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  apply ContMDiff.continuous (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
  intro point
  exact (data.gradient_smooth (hfirst point)).inner_bundle (data.gradient_smooth (hsecond point))

def regularZeroEnergy (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) : ℝ :=
  function point ^ 2 + data.metric.inner point
    (data.gradient function point) (data.gradient function point)

theorem regularZeroEnergy_pos_iff (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) :
    0 < data.regularZeroEnergy function point ↔
      (function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0) := by
  have hnonnegative : 0 ≤ data.metric.inner point
      (data.gradient function point) (data.gradient function point) :=
    data.metric_nonneg point (data.gradient function point)
  constructor
  · intro hpositive hvalue hderivative
    have hgradient := (data.gradient_eq_zero_iff function point).mpr hderivative
    simpa only [regularZeroEnergy, hvalue, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      hgradient, map_zero, zero_apply, zero_add, lt_self_iff_false] using hpositive
  · intro hregular
    by_cases hvalue : function point = 0
    · have hgradient := (data.gradient_eq_zero_iff function point).not.mpr
        (hregular hvalue)
      have hpositive := data.metric.pos point _ hgradient
      simpa only [regularZeroEnergy, hvalue, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
        using hpositive
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvalue) hnonnegative

theorem finiteScalarPerturbation_regularEnergy_continuous (data : SmoothInitialData M) {ι : Type*} [Fintype ι]
    {function : M → ℝ} {directions : ι → M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (directions index)) :
    Continuous (fun pair : (ι → ℝ) × M =>
      data.regularZeroEnergy (finiteScalarPerturbation function directions pair.1) pair.2) := by
  classical
  let pairing := fun first second point => data.metric.inner point
    (data.gradient first point) (data.gradient second point)
  have hpairing := fun first second hfirst hsecond =>
    data.smooth_gradient_pairing_continuous (first := first) (second := second) hfirst hsecond
  have hvalue : Continuous (fun pair : (ι → ℝ) × M =>
      finiteScalarPerturbation function directions pair.1 pair.2) :=
    (hfunction.continuous.comp continuous_snd).add (continuous_finsetSum Finset.univ
      (fun index _ => ((continuous_apply index).comp continuous_fst).mul
        ((hdirections index).continuous.comp continuous_snd)))
  have hbase : Continuous (fun pair : (ι → ℝ) × M => pairing function function pair.2) :=
    (hpairing function function hfunction hfunction).comp continuous_snd
  have hleft : Continuous (fun pair : (ι → ℝ) × M =>
      ∑ index, pair.1 index * pairing function (directions index) pair.2) :=
    continuous_finsetSum Finset.univ (fun index _ =>
      ((continuous_apply index).comp continuous_fst).mul
        ((hpairing function (directions index) hfunction (hdirections index)).comp continuous_snd))
  have hright : Continuous (fun pair : (ι → ℝ) × M =>
      ∑ index, pair.1 index * pairing (directions index) function pair.2) :=
    continuous_finsetSum Finset.univ (fun index _ =>
      ((continuous_apply index).comp continuous_fst).mul
        ((hpairing (directions index) function (hdirections index) hfunction).comp continuous_snd))
  have hquadratic : Continuous (fun pair : (ι → ℝ) × M =>
      ∑ first, ∑ second, pair.1 first * pair.1 second *
        pairing (directions first) (directions second) pair.2) :=
    continuous_finsetSum Finset.univ (fun first _ => continuous_finsetSum Finset.univ
      (fun second _ => (((continuous_apply first).comp continuous_fst).mul
        ((continuous_apply second).comp continuous_fst)).mul
          ((hpairing (directions first) (directions second)
            (hdirections first) (hdirections second)).comp continuous_snd)))
  have hexpansion : (fun pair : (ι → ℝ) × M =>
      data.regularZeroEnergy (finiteScalarPerturbation function directions pair.1) pair.2) =
      fun pair => (finiteScalarPerturbation function directions pair.1 pair.2) ^ 2 +
        (pairing function function pair.2 +
          (∑ index, pair.1 index * pairing function (directions index) pair.2) +
          (∑ index, pair.1 index * pairing (directions index) function pair.2) +
          (∑ first, ∑ second, pair.1 first * pair.1 second *
            pairing (directions first) (directions second) pair.2)) := by
    funext pair
    rw [regularZeroEnergy, data.finiteScalarPerturbation_gradient hfunction hdirections]
    unfold pairing
    have hquadraticSwap :
        (∑ second, ∑ first, pair.1 second * pair.1 first *
          data.metric.inner pair.2 (data.gradient (directions first) pair.2)
            (data.gradient (directions second) pair.2)) =
        ∑ first, ∑ second, pair.1 first * pair.1 second *
          data.metric.inner pair.2 (data.gradient (directions first) pair.2)
            (data.gradient (directions second) pair.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      ring
    simp_rw [map_add, add_apply, map_sum, ContinuousLinearMap.sum_apply,
      map_smul, smul_apply, smul_eq_mul]
    simp only [← mul_assoc]
    rw [hquadraticSwap]
    ring
  rw [hexpansion]
  exact (hvalue.pow 2).add (((hbase.add hleft).add hright).add hquadratic)

theorem eventually_regular_finiteScalarPerturbation (data : SmoothInitialData M) {ι : Type*} [Fintype ι]
    {function : M → ℝ} {directions : ι → M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (directions index))
    {compact : Set M} (hcompact : IsCompact compact)
    (hregular : ∀ point ∈ compact, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ∀ᶠ parameter : ι → ℝ in 𝓝 0, ∀ point ∈ compact,
      finiteScalarPerturbation function directions parameter point = 0 →
        mvfderiv (I := 𝓡∂ 3) (finiteScalarPerturbation function directions parameter) point ≠ 0 := by
  classical
  apply hcompact.eventually_forall_of_forall_eventually
  intro point hpoint
  have henergy := data.finiteScalarPerturbation_regularEnergy_continuous hfunction hdirections
  have hzero : finiteScalarPerturbation function directions (0 : ι → ℝ) = function := by
    funext other
    simp only [finiteScalarPerturbation, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpositive : 0 < data.regularZeroEnergy
      (finiteScalarPerturbation function directions (0 : ι → ℝ)) point := by
    rw [hzero]
    exact (data.regularZeroEnergy_pos_iff function point).mpr (hregular point hpoint)
  filter_upwards [henergy.continuousAt.eventually (isOpen_Ioi.mem_nhds hpositive)] with pair hpair
  exact (data.regularZeroEnergy_pos_iff _ _).mp hpair

theorem eventually_positive_finiteScalarPerturbation {ι : Type*} [Fintype ι]
    {function : M → ℝ} {directions : ι → M → ℝ}
    (hfunction : Continuous function) (hdirections : ∀ index, Continuous (directions index))
    {compact : Set M} (hcompact : IsCompact compact) {threshold : ℝ}
    (hpositive : ∀ point ∈ compact, threshold < function point) :
    ∀ᶠ parameter : ι → ℝ in 𝓝 0, ∀ point ∈ compact,
      threshold < finiteScalarPerturbation function directions parameter point := by
  classical
  have hcontinuous : Continuous (fun pair : (ι → ℝ) × M =>
      finiteScalarPerturbation function directions pair.1 pair.2) :=
    (hfunction.comp continuous_snd).add (continuous_finsetSum Finset.univ
      (fun index _ => ((continuous_apply index).comp continuous_fst).mul
        ((hdirections index).comp continuous_snd)))
  apply hcompact.eventually_forall_of_forall_eventually
  intro point hpoint
  have hvalue : threshold < finiteScalarPerturbation function directions (0 : ι → ℝ) point := by
    simpa only [finiteScalarPerturbation, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      using hpositive point hpoint
  exact hcontinuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hvalue)

end

end JSPPenrose.SmoothInitialData
