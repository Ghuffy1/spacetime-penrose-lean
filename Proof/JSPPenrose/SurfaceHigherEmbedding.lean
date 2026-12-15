module

public import JSPPenrose.SurfaceWeakH2Holder
public import EllipticPdes.Regularity.HigherWeakDeriv
public import EllipticPdes.Sobolev.WeakDerivClassical

/-!
Finite-order classical regularity from actual two-dimensional L2 weak
derivatives, using continuous representatives and weak uniqueness.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_holder_representative_of_L2_second_weak_derivatives
    (center : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SurfacePoint → ℝ) (first : Fin 2 → SurfacePoint → ℝ)
    (second : Fin 2 → Fin 2 → SurfacePoint → ℝ)
    (hweak : HasWeakGradOn (ball center outerRadius) function first)
    (hweakFirst : ∀ i, HasWeakGradOn (ball center outerRadius) (first i) (second i))
    (hfunction : MemLp function 2 (volume.restrict (ball center outerRadius)))
    (hfirst : ∀ i, MemLp (first i) 2 (volume.restrict (ball center outerRadius)))
    (hsecond : ∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius))) :
    ∃ representative : SurfacePoint → ℝ,
      representative =ᵐ[volume.restrict (ball center radius)] function ∧
      ∃ constant : ℝ≥0, HolderOnWith constant (1 / 2 : ℝ≥0) representative (ball center radius) := by
  classical
  let bound : ℝ≥0 := (∑ i : Fin 2,
    (eLpNorm (first i) 2 (volume.restrict (ball center outerRadius))).toNNReal) +
      (∑ i : Fin 2, ∑ j : Fin 2,
        (eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius))).toNNReal)
  have hfirstBound (i : Fin 2) :
      eLpNorm (first i) 2 (volume.restrict (ball center outerRadius)) ≤ bound := by
    have hnn : (eLpNorm (first i) 2 (volume.restrict (ball center outerRadius))).toNNReal ≤ bound :=
      (Finset.single_le_sum
        (f := fun index : Fin 2 =>
          (eLpNorm (first index) 2 (volume.restrict (ball center outerRadius))).toNNReal)
        (fun _ _ => (show (0 : ℝ≥0) ≤ _ from zero_le)) (Finset.mem_univ i)).trans le_self_add
    simpa only [ENNReal.coe_toNNReal (hfirst i).eLpNorm_lt_top.ne] using
      (ENNReal.coe_le_coe.mpr hnn)
  have hsecondBound (i j : Fin 2) :
      eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius)) ≤ bound := by
    have hinner : (eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius))).toNNReal ≤
        ∑ j : Fin 2, (eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius))).toNNReal :=
      Finset.single_le_sum
        (f := fun index : Fin 2 =>
          (eLpNorm (second i index) 2 (volume.restrict (ball center outerRadius))).toNNReal)
        (fun _ _ => (show (0 : ℝ≥0) ≤ _ from zero_le)) (Finset.mem_univ j)
    have houter : (∑ j : Fin 2, (eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius))).toNNReal) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          (eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius))).toNNReal :=
      Finset.single_le_sum
        (f := fun index : Fin 2 => ∑ column : Fin 2,
          (eLpNorm (second index column) 2 (volume.restrict (ball center outerRadius))).toNNReal)
        (fun _ _ => (show (0 : ℝ≥0) ≤ _ from zero_le)) (Finset.mem_univ i)
    have hnn : (eLpNorm (second i j) 2 (volume.restrict (ball center outerRadius))).toNNReal ≤ bound :=
      (hinner.trans houter).trans le_add_self
    simpa only [ENNReal.coe_toNNReal (hsecond i j).eLpNorm_lt_top.ne] using
      (ENNReal.coe_le_coe.mpr hnn)
  obtain ⟨constant, hconstant⟩ := exists_uniform_holder_representative_of_weakH2 center hradius hradii
  obtain ⟨representative, hae, hholder⟩ := hconstant function first second hweak hweakFirst
    hfunction hfirst hsecond bound hfirstBound hsecondBound
  exact ⟨representative, hae, constant * bound, hholder⟩

theorem hasFDerivAt_of_continuous_weak_gradient
    {region : Set SurfacePoint} (hregion : IsOpen region)
    (function : SurfacePoint → ℝ) (gradient : Fin 2 → SurfacePoint → ℝ)
    (hfunction : IntegrableOn function region volume)
    (hgradient : ∀ i, IntegrableOn (gradient i) region volume)
    (hcontinuous : ContinuousOn function region)
    (hgradientContinuous : ∀ i, ContinuousOn (gradient i) region)
    (hweak : HasWeakGradOn region function gradient)
    {point : SurfacePoint} (hpoint : point ∈ region) :
    HasFDerivAt function (gradCLM gradient point) point := by
  have hweakFrechet := (hasWeakGradOn_iff_hasWeakFDerivOn hregion
    hfunction.locallyIntegrableOn (fun i => (hgradient i).locallyIntegrableOn)).mp hweak
  exact hweakFrechet.hasFDerivAt hcontinuous (continuousOn_gradCLM hgradientContinuous) hpoint

theorem family_weak_gradient {region : Set SurfacePoint} {order : ℕ} {value : L2D region}
    (family : HasIteratedWeakDerivOn region order value)
    (indices : List (Fin 2)) (hindices : indices.length < order) :
    HasWeakGradOn region (family.D indices) (fun index => family.D (index :: indices)) := by
  intro test htest hsupport hsubset index
  exact family.D_step index indices hindices test htest hsupport hsubset

theorem contDiffOn_of_ball_weak_derivatives
    (order : ℕ) (base : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List (Fin 2) → SurfacePoint → ℝ)
    (hweak : ∀ indices, indices.length < order + 2 →
      HasWeakGradOn (ball base outerRadius) (family indices) (fun index => family (index :: indices)))
    (hmem : ∀ indices, indices.length ≤ order + 2 →
      MemLp (family indices) 2 (volume.restrict (ball base outerRadius)))
    (function : SurfacePoint → ℝ) (hcontinuous : ContinuousOn function (ball base outerRadius))
    (hequal : family [] =ᵐ[volume.restrict (ball base outerRadius)] function) :
    ContDiffOn ℝ order function (ball base radius) := by
  have hsubset : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
  have hrepresentative (indices : List (Fin 2)) (hindices : indices.length ≤ order) :
      ∃ representative : SurfacePoint → ℝ,
        representative =ᵐ[volume.restrict (ball base radius)] family indices ∧
        ContinuousOn representative (ball base radius) := by
    obtain ⟨representative, hae, _constant, hholder⟩ :=
      exists_holder_representative_of_L2_second_weak_derivatives base hradius hradii
        (family indices) (fun index => family (index :: indices))
        (fun index direction => family (direction :: index :: indices))
        (hweak indices (by omega)) (fun index => hweak (index :: indices) (by simp only [List.length_cons]; omega))
        (hmem indices (by omega)) (fun index => hmem (index :: indices) (by simp only [List.length_cons]; omega))
        (fun index direction => hmem (direction :: index :: indices) (by simp only [List.length_cons]; omega))
    exact ⟨representative, hae, hholder.continuousOn (by norm_num)⟩
  choose representatives hae hrepresentatives using hrepresentative
  let continuousFamily := fun indices : List (Fin 2) =>
    if hindices : indices.length ≤ order then representatives indices hindices else fun _ => 0
  have hfamilyEqual (indices : List (Fin 2)) (hindices : indices.length ≤ order) :
      continuousFamily indices =ᵐ[volume.restrict (ball base radius)] family indices := by
    simpa only [continuousFamily, dif_pos hindices] using hae indices hindices
  have hfamilyContinuous (indices : List (Fin 2)) (hindices : indices.length ≤ order) :
      ContinuousOn (continuousFamily indices) (ball base radius) := by
    simpa only [continuousFamily, dif_pos hindices] using hrepresentatives indices hindices
  have hfamilyIntegrable (indices : List (Fin 2)) (hindices : indices.length ≤ order) :
      IntegrableOn (continuousFamily indices) (ball base radius) volume :=
    (((hmem indices (by omega)).mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable
      (by norm_num)).congr (hfamilyEqual indices hindices).symm
  have hfamilyWeak (indices : List (Fin 2)) (hindices : indices.length < order) :
      HasWeakGradOn (ball base radius) (continuousFamily indices)
        (fun index => continuousFamily (index :: indices)) :=
    ((hweak indices (by omega)).mono hsubset).congr_ae
      (hfamilyEqual indices (by omega)).symm
      (fun index => (hfamilyEqual (index :: indices) (by simp only [List.length_cons]; omega)).symm)
  have hderivative (indices : List (Fin 2)) (hindices : indices.length < order)
      (point : SurfacePoint) (hpoint : point ∈ ball base radius) :
      HasFDerivAt (continuousFamily indices)
        (gradCLM (fun index => continuousFamily (index :: indices)) point) point :=
    hasFDerivAt_of_continuous_weak_gradient isOpen_ball (continuousFamily indices)
      (fun index => continuousFamily (index :: indices))
      (hfamilyIntegrable indices (by omega))
      (fun index => hfamilyIntegrable (index :: indices) (by simp only [List.length_cons]; omega))
      (hfamilyContinuous indices (by omega))
      (fun index => hfamilyContinuous (index :: indices) (by simp only [List.length_cons]; omega))
      (hfamilyWeak indices hindices) hpoint
  have hfamilyOrder (derivativeOrder : ℕ) :
      ∀ indices : List (Fin 2), indices.length + derivativeOrder ≤ order →
        ContDiffOn ℝ derivativeOrder (continuousFamily indices) (ball base radius) := by
    induction derivativeOrder with
    | zero =>
      intro indices hindices
      exact contDiffOn_zero.mpr (hfamilyContinuous indices (by omega))
    | succ derivativeOrder ih =>
      intro indices hindices
      rw [show (↑(derivativeOrder + 1) : ℕ∞ω) = (derivativeOrder : ℕ∞ω) + 1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun point hp => (hderivative indices (by omega) point hp).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      apply (contDiffOn_gradCLM (fun index => ih (index :: indices) (by simp only [List.length_cons]; omega))).congr
      intro point hp
      exact (hderivative indices (by omega) point hp).fderiv
  have hrootEqual : continuousFamily [] =ᵐ[volume.restrict (ball base radius)] function :=
    (hfamilyEqual [] (by simp)).trans (ae_restrict_of_ae_restrict_of_subset hsubset hequal)
  have hrootPointwise : EqOn (continuousFamily []) function (ball base radius) :=
    Measure.eqOn_open_of_ae_eq hrootEqual isOpen_ball (hfamilyContinuous [] (by simp))
      (hcontinuous.mono hsubset)
  exact (hfamilyOrder order [] (by simp)).congr hrootPointwise.symm

theorem contDiffOn_of_ball_hasIteratedWeakDerivOn
    (order : ℕ) (base : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (ball base outerRadius))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) (order + 2) value)
    (function : SurfacePoint → ℝ) (hcontinuous : ContinuousOn function (ball base outerRadius))
    (hequal : (value : SurfacePoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)] function) :
    ContDiffOn ℝ order function (ball base radius) := by
  apply contDiffOn_of_ball_weak_derivatives order base hradius hradii
    (fun indices => family.D indices) (family_weak_gradient family)
    (fun indices _ => Lp.memLp (family.D indices)) function hcontinuous
  simpa only [family.D_nil] using hequal

theorem exists_smooth_representative_of_all_weak_derivatives
    (base : SurfacePoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List (Fin 2) → SurfacePoint → ℝ)
    (hweak : ∀ indices, HasWeakGradOn (ball base outerRadius)
      (family indices) (fun index => family (index :: indices)))
    (hmem : ∀ indices, MemLp (family indices) 2 (volume.restrict (ball base outerRadius))) :
    ∃ representative : SurfacePoint → ℝ,
      representative =ᵐ[volume.restrict (ball base radius)] family [] ∧
      ContDiffOn ℝ ∞ representative (ball base radius) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp [middle]; linarith
  have hinner : radius < middle := by dsimp [middle]; linarith
  have houter : middle < outerRadius := by dsimp [middle]; linarith
  obtain ⟨representative, hae, _, hholder⟩ := exists_holder_representative_of_L2_second_weak_derivatives
    base hmiddle houter (family []) (fun index => family [index])
    (fun index direction => family [direction, index]) (hweak []) (fun index => hweak [index])
    (hmem []) (fun index => hmem [index]) (fun index direction => hmem [direction, index])
  have hsubset : ball base middle ⊆ ball base outerRadius := ball_subset_ball houter.le
  have hsmooth : ContDiffOn ℝ ∞ representative (ball base radius) := by
    apply contDiffOn_infty.mpr
    intro order
    apply contDiffOn_of_ball_weak_derivatives order base hradius hinner family
      (fun indices _ => (hweak indices).mono hsubset)
      (fun indices _ => (hmem indices).mono_measure (Measure.restrict_mono hsubset le_rfl))
      representative (hholder.continuousOn (by norm_num)) hae.symm
  exact ⟨representative, ae_mono (Measure.restrict_mono (ball_subset_ball hinner.le) le_rfl) hae, hsmooth⟩

theorem contDiffOn_infty_of_local_iterated_weak_derivatives
    (base : SurfacePoint) {outerRadius : ℝ}
    (function : SurfacePoint → ℝ) (hcontinuous : ContinuousOn function (ball base outerRadius))
    (hregular : ∀ (order : ℕ) (radius : ℝ), 0 < radius → radius < outerRadius →
      ∃ (value : L2D (ball base radius)) (family : HasIteratedWeakDerivOn (ball base radius) (order + 2) value),
        (value : SurfacePoint → ℝ) =ᵐ[volume.restrict (ball base radius)] function) :
    ContDiffOn ℝ ∞ function (ball base outerRadius) := by
  intro point hpoint
  apply contDiffWithinAt_infty.mpr
  intro order
  have hdistance : dist point base < outerRadius := mem_ball.mp hpoint
  let innerRadius := (dist point base + outerRadius) / 2
  let middleRadius := (innerRadius + outerRadius) / 2
  have hinner : 0 < innerRadius := by dsimp [innerRadius]; linarith [dist_nonneg (x := point) (y := base)]
  have hpointInner : point ∈ ball base innerRadius := by
    apply mem_ball.mpr
    dsimp [innerRadius]
    linarith
  have hinnerMiddle : innerRadius < middleRadius := by dsimp [middleRadius, innerRadius]; linarith
  have hmiddleOuter : middleRadius < outerRadius := by dsimp [middleRadius, innerRadius]; linarith
  obtain ⟨value, family, hequal⟩ := hregular order middleRadius (hinner.trans hinnerMiddle) hmiddleOuter
  have hfinite := contDiffOn_of_ball_hasIteratedWeakDerivOn order base hinner hinnerMiddle value family
    function (hcontinuous.mono (ball_subset_ball hmiddleOuter.le)) hequal
  exact (hfinite.contDiffAt (isOpen_ball.mem_nhds hpointInner)).contDiffWithinAt


end

end JSPPenrose.SurfaceCalculus
