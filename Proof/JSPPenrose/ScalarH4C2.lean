module

public import JSPPenrose.ScalarH3FirstJetBound
public import EllipticPdes.Regularity.HigherWeakDeriv
public import EllipticPdes.Sobolev.WeakDerivClassical

/-!
Four actual L2 weak derivatives in dimension three give a C2
representative on smaller balls. The continuous scalar representative
is identified pointwise, so the conclusion concerns the original
function. One Sobolev step and Morrey provide continuous Hessian
representatives, and the continuous weak gradient theorem identifies
the classical derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal ENNReal Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_holder_representative_of_L2_second_weak_derivatives
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakGradOn (ball center outerRadius) function first)
    (hweakFirst : ∀ i, HasWeakGradOn (ball center outerRadius) (first i) (second i))
    (hfunction : MemLp function 2 (volume.restrict (ball center outerRadius)))
    (hfirst : ∀ i, MemLp (first i) 2 (volume.restrict (ball center outerRadius)))
    (hsecond : ∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius))) :
    ∃ representative : SpatialPoint → ℝ,
      representative =ᵐ[volume.restrict (ball center radius)] function ∧
      ∃ constant : ℝ≥0, HolderOnWith constant (1 / 2 : ℝ≥0) representative (ball center radius) := by
  obtain ⟨_sobolevConstant, hsobolev⟩ := exists_eLpNorm_six_le center hradius hradii
  have hfirstSix (i : SpatialIndex) : MemLp (first i) 6 (volume.restrict (ball center radius)) :=
    (hsobolev (first i) (second i) (hfirst i) (hsecond i) (hweakFirst i)).1
  obtain ⟨morreyConstant, hmorrey⟩ := morrey_ball (d := 3) (p := 6) (by norm_num)
    (by norm_num) center hradius
  obtain ⟨representative, hae, hholder⟩ := hmorrey function first
    ((hfunction.mono_measure (Measure.restrict_mono (ball_subset_ball hradii.le) le_rfl)).integrable
      (by norm_num))
    (fun i => by simpa using hfirstSix i) (hweak.mono (ball_subset_ball hradii.le))
  have hexponent : morreyExponent 3 6 = (1 / 2 : ℝ≥0) := by
    convert morreyExponent_two_mul (d := 3) (by norm_num) using 1 <;> norm_num
  rw [hexponent] at hholder
  exact ⟨representative, hae, morreyConstant *
    ∑ i, (eLpNorm (first i) (ENNReal.ofReal 6) (volume.restrict (ball center radius))).toNNReal, hholder⟩

theorem hasFDerivAt_of_continuous_weak_gradient
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : IntegrableOn function region volume)
    (hgradient : ∀ i, IntegrableOn (gradient i) region volume)
    (hcontinuous : ContinuousOn function region)
    (hgradientContinuous : ∀ i, ContinuousOn (gradient i) region)
    (hweak : HasWeakGradOn region function gradient)
    {point : SpatialPoint} (hpoint : point ∈ region) :
    HasFDerivAt function (gradCLM gradient point) point := by
  have hweakFrechet := (hasWeakGradOn_iff_hasWeakFDerivOn hregion
    hfunction.locallyIntegrableOn (fun i => (hgradient i).locallyIntegrableOn)).mp hweak
  exact hweakFrechet.hasFDerivAt hcontinuous (continuousOn_gradCLM hgradientContinuous) hpoint

theorem contDiffOn_two_of_four_weak_derivatives
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ indices, indices.length < 4 →
      HasWeakGradOn (ball center outerRadius) (family indices) (fun i => family (i :: indices)))
    (hmem : ∀ indices, indices.length ≤ 4 →
      MemLp (family indices) 2 (volume.restrict (ball center outerRadius)))
    (function : SpatialPoint → ℝ) (hcontinuous : ContinuousOn function (ball center outerRadius))
    (hequal : family [] =ᵐ[volume.restrict (ball center outerRadius)] function) :
    ContDiffOn ℝ 2 function (ball center radius) := by
  have hsubset : ball center radius ⊆ ball center outerRadius := ball_subset_ball hradii.le
  have hrepresentative (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      ∃ representative : SpatialPoint → ℝ,
        representative =ᵐ[volume.restrict (ball center radius)] family indices ∧
        ContinuousOn representative (ball center radius) := by
    obtain ⟨representative, hae, constant, hholder⟩ :=
      exists_holder_representative_of_L2_second_weak_derivatives center hradius hradii
        (family indices) (fun i => family (i :: indices)) (fun i j => family (j :: i :: indices))
        (hweak indices (by omega)) (fun i => hweak (i :: indices) (by simp; omega))
        (hmem indices (by omega)) (fun i => hmem (i :: indices) (by simp; omega))
        (fun i j => hmem (j :: i :: indices) (by simp; omega))
    exact ⟨representative, hae, hholder.continuousOn (by norm_num)⟩
  choose representatives hae hrepresentatives using hrepresentative
  let continuousFamily : List SpatialIndex → SpatialPoint → ℝ :=
    fun indices => if hindices : indices.length ≤ 2 then representatives indices hindices else fun _ => 0
  have hfamilyEqual (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      continuousFamily indices =ᵐ[volume.restrict (ball center radius)] family indices := by
    simpa only [continuousFamily, dif_pos hindices] using hae indices hindices
  have hfamilyContinuous (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      ContinuousOn (continuousFamily indices) (ball center radius) := by
    simpa only [continuousFamily, dif_pos hindices] using hrepresentatives indices hindices
  have hfamilyIntegrable (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      IntegrableOn (continuousFamily indices) (ball center radius) volume :=
    (((hmem indices (by omega)).mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable
      (by norm_num)).congr (hfamilyEqual indices hindices).symm
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < 2) :
      HasWeakGradOn (ball center radius) (continuousFamily indices)
        (fun i => continuousFamily (i :: indices)) :=
    ((hweak indices (by omega)).mono hsubset).congr_ae
      (hfamilyEqual indices (by omega)).symm
      (fun i => (hfamilyEqual (i :: indices) (by simp; omega)).symm)
  have hderivative (indices : List SpatialIndex) (hindices : indices.length < 2)
      (point : SpatialPoint) (hpoint : point ∈ ball center radius) :
      HasFDerivAt (continuousFamily indices)
        (gradCLM (fun i => continuousFamily (i :: indices)) point) point :=
    hasFDerivAt_of_continuous_weak_gradient isOpen_ball (continuousFamily indices)
      (fun i => continuousFamily (i :: indices))
      (hfamilyIntegrable indices (by omega))
      (fun i => hfamilyIntegrable (i :: indices) (by simp; omega))
      (hfamilyContinuous indices (by omega))
      (fun i => hfamilyContinuous (i :: indices) (by simp; omega))
      (hfamilyWeak indices hindices) hpoint
  have hfamilyC1 (indices : List SpatialIndex) (hindices : indices.length ≤ 1) :
      ContDiffOn ℝ 1 (continuousFamily indices) (ball center radius) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun point hpoint => (hderivative indices (by omega) point hpoint).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    apply (continuousOn_gradCLM (fun i => hfamilyContinuous (i :: indices) (by simp; omega))).congr
    intro point hpoint
    exact (hderivative indices (by omega) point hpoint).fderiv
  have hrootC2 : ContDiffOn ℝ 2 (continuousFamily []) (ball center radius) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun point hpoint => (hderivative [] (by simp) point hpoint).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    apply (contDiffOn_gradCLM (fun i => hfamilyC1 [i] (by simp))).congr
    intro point hpoint
    exact (hderivative [] (by simp) point hpoint).fderiv
  have hrootEqual : continuousFamily [] =ᵐ[volume.restrict (ball center radius)] function :=
    (hfamilyEqual [] (by simp)).trans
      (hequal.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl)))
  have hrootPointwise : EqOn (continuousFamily []) function (ball center radius) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hrootEqual isOpen_ball
      (hfamilyContinuous [] (by simp)) (hcontinuous.mono hsubset)
  exact hrootC2.congr hrootPointwise.symm

theorem contDiffOn_two_of_hasIteratedWeakDerivOn_four
    {region : Set SpatialPoint} (classFunction : L2D region)
    (derivatives : HasIteratedWeakDerivOn region 4 classFunction)
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (hball : ball center outerRadius ⊆ region)
    (function : SpatialPoint → ℝ) (hcontinuous : ContinuousOn function (ball center outerRadius))
    (hequal : (classFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center outerRadius)] function) :
    ContDiffOn ℝ 2 function (ball center radius) := by
  let family : List SpatialIndex → SpatialPoint → ℝ := fun indices => derivatives.D indices
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < 4) :
      HasWeakGradOn (ball center outerRadius) (family indices) (fun i => family (i :: indices)) := by
    have hweakRegion : HasWeakGradOn region (family indices) (fun i => family (i :: indices)) := by
      intro test htest hsupport hsubset direction
      exact derivatives.D_step direction indices hindices test htest hsupport hsubset
    exact hweakRegion.mono hball
  have hfamilyMem (indices : List SpatialIndex) (_hindices : indices.length ≤ 4) :
      MemLp (family indices) 2 (volume.restrict (ball center outerRadius)) :=
    (Lp.memLp (derivatives.D indices)).mono_measure (Measure.restrict_mono hball le_rfl)
  apply contDiffOn_two_of_four_weak_derivatives center hradius hradii family hfamilyWeak hfamilyMem
    function hcontinuous
  simpa only [family, derivatives.D_nil] using hequal

end

end JSPPenrose
