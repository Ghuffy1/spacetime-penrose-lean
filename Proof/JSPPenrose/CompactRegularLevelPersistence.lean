module

public import JSPPenrose.SurfaceScalarCalculus
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Compactness.Compact

/-!
Regularity of a scalar zero level persists on a fixed compact surface
set under a sufficiently small finite smooth linear perturbation. The
proof uses the actual induced metric and its gradient pairings.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem surfaceGradient_const_mul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scalar : ℝ) {function : S → ℝ} {point : S}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point) :
    surface.surfaceGradient data (fun other => scalar * function other) point =
      scalar • surface.surfaceGradient data function point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  unfold surfaceGradient
  rw [mvfderiv_fun_mul mdifferentiableAt_const hfunction, mvfderiv_const,
    smul_zero, add_zero, map_smul]

theorem surfaceGradient_finset_sum (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {ι : Type*} (indices : Finset ι) (functions : ι → S → ℝ)
    (hsmooth : ∀ index ∈ indices, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (functions index)) (point : S) :
    surface.surfaceGradient data (fun other => ∑ index ∈ indices, functions index other) point =
      ∑ index ∈ indices, surface.surfaceGradient data (functions index) point := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply (surface.surfaceGradient_eq_zero_iff data (fun _ : S => 0) point).mpr
    exact mvfderiv_const (0 : ℝ)
  | @insert index indices hindex inductionHypothesis =>
    simp only [Finset.mem_insert] at hsmooth
    simp only [Finset.sum_insert hindex]
    change surface.surfaceGradient data
      (functions index + fun other => ∑ index ∈ indices, functions index other) point = _
    rw [surface.surfaceGradient_add data
      ((hsmooth index (Or.inl rfl)).mdifferentiableAt (by simp))
      ((ContMDiff.sum (fun other hother => hsmooth other (Or.inr hother))).mdifferentiableAt (by simp))]
    rw [inductionHypothesis (fun other hother => hsmooth other (Or.inr hother))]

def linearPerturbation {ι : Type*} [Fintype ι] (function : S → ℝ)
    (directions : ι → S → ℝ) (parameter : ι → ℝ) : S → ℝ :=
  fun point => function point + ∑ index, parameter index * directions index point

theorem linearPerturbation_smooth {ι : Type*} [Fintype ι]
    {function : S → ℝ} {directions : ι → S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directions index)) (parameter : ι → ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (linearPerturbation function directions parameter) :=
  hfunction.add (ContMDiff.sum (fun index _ => contMDiff_const.mul (hdirections index)))

theorem linearPerturbation_gradient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {ι : Type*} [Fintype ι] {function : S → ℝ} {directions : ι → S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directions index))
    (parameter : ι → ℝ) (point : S) :
    surface.surfaceGradient data (linearPerturbation function directions parameter) point =
      surface.surfaceGradient data function point +
        ∑ index, parameter index • surface.surfaceGradient data (directions index) point := by
  classical
  change surface.surfaceGradient data
    (function + fun other => ∑ index, parameter index * directions index other) point = _
  rw [surface.surfaceGradient_add data
    (first := function) (second := fun other => ∑ index, parameter index * directions index other)
    (hfunction.mdifferentiableAt (by simp))
    ((ContMDiff.sum (fun index _ => contMDiff_const.mul (hdirections index))).mdifferentiableAt (by simp))]
  rw [surface.surfaceGradient_finset_sum data Finset.univ
    (fun index other => parameter index * directions index other)
    (fun index _ => contMDiff_const.mul (hdirections index)) point]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  exact surface.surfaceGradient_const_mul data _ ((hdirections index).mdifferentiableAt (by simp))

theorem smooth_gradient_pairing_continuous (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second) :
    Continuous (fun point => surface.inducedMetric data point
      (surface.surfaceGradient data first point) (surface.surfaceGradient data second point)) := by
  apply ContMDiff.continuous (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
  intro point
  exact surface.contMDiffAt_inducedMetric_apply data (surface.surfaceGradient_smoothAt data (hfirst point))
    (surface.surfaceGradient_smoothAt data (hsecond point))

def regularLevelEnergy (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (point : S) : ℝ :=
  function point ^ 2 + surface.inducedMetric data point
    (surface.surfaceGradient data function point) (surface.surfaceGradient data function point)

theorem regularLevelEnergy_pos_iff (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (point : S) :
    0 < surface.regularLevelEnergy data function point ↔
      (function point = 0 → mvfderiv (I := 𝓡 2) function point ≠ 0) := by
  have hnonnegative : 0 ≤ surface.inducedMetric data point
      (surface.surfaceGradient data function point) (surface.surfaceGradient data function point) :=
    data.metric_nonneg (surface.map point)
      (surface.differential point (surface.surfaceGradient data function point))
  constructor
  · intro hpositive hvalue hderivative
    have hgradient := (surface.surfaceGradient_eq_zero_iff data function point).mpr hderivative
    simpa only [regularLevelEnergy, hvalue, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      hgradient, map_zero, zero_apply, zero_add, lt_self_iff_false] using hpositive
  · intro hregular
    by_cases hvalue : function point = 0
    · have hgradient := (surface.surfaceGradient_eq_zero_iff data function point).not.mpr
        (hregular hvalue)
      have hpositive := (surface.inducedSmoothRiemannianMetric data).pos point _ hgradient
      simpa only [regularLevelEnergy, hvalue, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        zero_add, surface.inducedSmoothRiemannianMetric_inner] using hpositive
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvalue) hnonnegative

theorem linearPerturbation_regularEnergy_continuous (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {ι : Type*} [Fintype ι]
    {function : S → ℝ} {directions : ι → S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directions index)) :
    Continuous (fun pair : (ι → ℝ) × S =>
      surface.regularLevelEnergy data (linearPerturbation function directions pair.1) pair.2) := by
  classical
  let pairing := fun first second point => surface.inducedMetric data point
    (surface.surfaceGradient data first point) (surface.surfaceGradient data second point)
  have hpairing := fun first second hfirst hsecond =>
    surface.smooth_gradient_pairing_continuous data (first := first) (second := second) hfirst hsecond
  have hvalue : Continuous (fun pair : (ι → ℝ) × S =>
      linearPerturbation function directions pair.1 pair.2) :=
    (hfunction.continuous.comp continuous_snd).add (continuous_finsetSum Finset.univ
      (fun index _ => ((continuous_apply index).comp continuous_fst).mul
        ((hdirections index).continuous.comp continuous_snd)))
  have hbase : Continuous (fun pair : (ι → ℝ) × S => pairing function function pair.2) :=
    (hpairing function function hfunction hfunction).comp continuous_snd
  have hleft : Continuous (fun pair : (ι → ℝ) × S =>
      ∑ index, pair.1 index * pairing function (directions index) pair.2) :=
    continuous_finsetSum Finset.univ (fun index _ =>
      ((continuous_apply index).comp continuous_fst).mul
        ((hpairing function (directions index) hfunction (hdirections index)).comp continuous_snd))
  have hright : Continuous (fun pair : (ι → ℝ) × S =>
      ∑ index, pair.1 index * pairing (directions index) function pair.2) :=
    continuous_finsetSum Finset.univ (fun index _ =>
      ((continuous_apply index).comp continuous_fst).mul
        ((hpairing (directions index) function (hdirections index) hfunction).comp continuous_snd))
  have hquadratic : Continuous (fun pair : (ι → ℝ) × S =>
      ∑ first, ∑ second, pair.1 first * pair.1 second *
        pairing (directions first) (directions second) pair.2) :=
    continuous_finsetSum Finset.univ (fun first _ => continuous_finsetSum Finset.univ
      (fun second _ => (((continuous_apply first).comp continuous_fst).mul
        ((continuous_apply second).comp continuous_fst)).mul
          ((hpairing (directions first) (directions second)
            (hdirections first) (hdirections second)).comp continuous_snd)))
  have hexpansion : (fun pair : (ι → ℝ) × S =>
      surface.regularLevelEnergy data (linearPerturbation function directions pair.1) pair.2) =
      fun pair => (linearPerturbation function directions pair.1 pair.2) ^ 2 +
        (pairing function function pair.2 +
          (∑ index, pair.1 index * pairing function (directions index) pair.2) +
          (∑ index, pair.1 index * pairing (directions index) function pair.2) +
          (∑ first, ∑ second, pair.1 first * pair.1 second *
            pairing (directions first) (directions second) pair.2)) := by
    funext pair
    have hquadraticReindex :
        (∑ second, ∑ first, pair.1 second * (pair.1 first *
          surface.inducedMetric data pair.2
            (surface.surfaceGradient data (directions first) pair.2)
            (surface.surfaceGradient data (directions second) pair.2))) =
        ∑ first, ∑ second, pair.1 first * (pair.1 second *
          surface.inducedMetric data pair.2
            (surface.surfaceGradient data (directions first) pair.2)
            (surface.surfaceGradient data (directions second) pair.2)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      ring
    rw [regularLevelEnergy, surface.linearPerturbation_gradient data hfunction hdirections]
    unfold pairing
    simp only [map_add, add_apply, map_sum, ContinuousLinearMap.sum_apply,
      map_smul, smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    rw [hquadraticReindex]
    ring
  rw [hexpansion]
  exact (hvalue.pow 2).add (((hbase.add hleft).add hright).add hquadratic)

theorem eventually_regular_linearPerturbation (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {ι : Type*} [Fintype ι]
    {function : S → ℝ} {directions : ι → S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hdirections : ∀ index, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directions index))
    {compact : Set S} (hcompact : IsCompact compact)
    (hregular : ∀ point ∈ compact, function point = 0 → mvfderiv (I := 𝓡 2) function point ≠ 0) :
    ∀ᶠ parameter : ι → ℝ in 𝓝 0, ∀ point ∈ compact,
      linearPerturbation function directions parameter point = 0 →
        mvfderiv (I := 𝓡 2) (linearPerturbation function directions parameter) point ≠ 0 := by
  classical
  apply hcompact.eventually_forall_of_forall_eventually
  intro point hpoint
  have henergy := surface.linearPerturbation_regularEnergy_continuous data hfunction hdirections
  have hzero : linearPerturbation function directions (0 : ι → ℝ) = function := by
    funext other
    simp only [linearPerturbation, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpositive : 0 < surface.regularLevelEnergy data
      (linearPerturbation function directions (0 : ι → ℝ)) point := by
    rw [hzero]
    exact (surface.regularLevelEnergy_pos_iff data function point).mpr (hregular point hpoint)
  filter_upwards [henergy.continuousAt.eventually (isOpen_Ioi.mem_nhds hpositive)] with pair hpair
  exact (surface.regularLevelEnergy_pos_iff data _ _).mp hpair

theorem eventually_positive_linearPerturbation {ι : Type*} [Fintype ι]
    {function : S → ℝ} {directions : ι → S → ℝ}
    (hfunction : Continuous function) (hdirections : ∀ index, Continuous (directions index))
    {compact : Set S} (hcompact : IsCompact compact) {threshold : ℝ}
    (hpositive : ∀ point ∈ compact, threshold < function point) :
    ∀ᶠ parameter : ι → ℝ in 𝓝 0, ∀ point ∈ compact,
      threshold < linearPerturbation function directions parameter point := by
  classical
  have hcontinuous : Continuous (fun pair : (ι → ℝ) × S =>
      linearPerturbation function directions pair.1 pair.2) :=
    (hfunction.comp continuous_snd).add (continuous_finsetSum Finset.univ
      (fun index _ => ((continuous_apply index).comp continuous_fst).mul
        ((hdirections index).comp continuous_snd)))
  apply hcompact.eventually_forall_of_forall_eventually
  intro point hpoint
  have hvalue : threshold < linearPerturbation function directions (0 : ι → ℝ) point := by
    simpa only [linearPerturbation, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      using hpositive point hpoint
  exact hcontinuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hvalue)

end

end JSPPenrose.EmbeddedSurface
