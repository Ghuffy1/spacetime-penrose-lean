module

public import JSPPenrose.ClassicalInteriorWeakJets

/-!
Arbitrary finite-order Sobolev embedding on three-dimensional balls.
Continuous representatives of every derivative are obtained from the
existing H2 embedding. Their weak identities recover classical jets.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorSobolevAlgebra

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem contDiffOn_of_ball_weak_derivatives
    (order : ℕ) (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ indices, indices.length < order + 2 →
      HasWeakGradOn (ball base outerRadius) (family indices) (fun index => family (index :: indices)))
    (hmem : ∀ indices, indices.length ≤ order + 2 →
      MemLp (family indices) 2 (volume.restrict (ball base outerRadius)))
    (function : SpatialPoint → ℝ) (hcontinuous : ContinuousOn function (ball base outerRadius))
    (hequal : family [] =ᵐ[volume.restrict (ball base outerRadius)] function) :
    ContDiffOn ℝ order function (ball base radius) := by
  have hsubset : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
  have hrepresentative (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      ∃ representative : SpatialPoint → ℝ,
        representative =ᵐ[volume.restrict (ball base radius)] family indices ∧
        ContinuousOn representative (ball base radius) := by
    obtain ⟨representative, hae, _constant, hholder⟩ :=
      JSPPenrose.exists_holder_representative_of_L2_second_weak_derivatives base hradius hradii
        (family indices) (fun index => family (index :: indices))
        (fun index direction => family (direction :: index :: indices))
        (hweak indices (by omega)) (fun index => hweak (index :: indices) (by simp only [List.length_cons]; omega))
        (hmem indices (by omega)) (fun index => hmem (index :: indices) (by simp only [List.length_cons]; omega))
        (fun index direction => hmem (direction :: index :: indices) (by simp only [List.length_cons]; omega))
    exact ⟨representative, hae, hholder.continuousOn (by norm_num)⟩
  choose representatives hae hrepresentatives using hrepresentative
  let continuousFamily := fun indices : List SpatialIndex =>
    if hindices : indices.length ≤ order then representatives indices hindices else fun _ => 0
  have hfamilyEqual (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      continuousFamily indices =ᵐ[volume.restrict (ball base radius)] family indices := by
    simpa only [continuousFamily, dif_pos hindices] using hae indices hindices
  have hfamilyContinuous (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      ContinuousOn (continuousFamily indices) (ball base radius) := by
    simpa only [continuousFamily, dif_pos hindices] using hrepresentatives indices hindices
  have hfamilyIntegrable (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      IntegrableOn (continuousFamily indices) (ball base radius) volume :=
    (((hmem indices (by omega)).mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable
      (by norm_num)).congr (hfamilyEqual indices hindices).symm
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < order) :
      HasWeakGradOn (ball base radius) (continuousFamily indices)
        (fun index => continuousFamily (index :: indices)) :=
    ((hweak indices (by omega)).mono hsubset).congr_ae
      (hfamilyEqual indices (by omega)).symm
      (fun index => (hfamilyEqual (index :: indices) (by simp only [List.length_cons]; omega)).symm)
  have hderivative (indices : List SpatialIndex) (hindices : indices.length < order)
      (point : SpatialPoint) (hpoint : point ∈ ball base radius) :
      HasFDerivAt (continuousFamily indices)
        (gradCLM (fun index => continuousFamily (index :: indices)) point) point :=
    JSPPenrose.hasFDerivAt_of_continuous_weak_gradient isOpen_ball (continuousFamily indices)
      (fun index => continuousFamily (index :: indices))
      (hfamilyIntegrable indices (by omega))
      (fun index => hfamilyIntegrable (index :: indices) (by simp only [List.length_cons]; omega))
      (hfamilyContinuous indices (by omega))
      (fun index => hfamilyContinuous (index :: indices) (by simp only [List.length_cons]; omega))
      (hfamilyWeak indices hindices) hpoint
  have hfamilyOrder (derivativeOrder : ℕ) :
      ∀ indices : List SpatialIndex, indices.length + derivativeOrder ≤ order →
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
    (order : ℕ) (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (ball base outerRadius))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) (order + 2) value)
    (function : SpatialPoint → ℝ) (hcontinuous : ContinuousOn function (ball base outerRadius))
    (hequal : (value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)] function) :
    ContDiffOn ℝ order function (ball base radius) := by
  apply contDiffOn_of_ball_weak_derivatives order base hradius hradii
    (fun indices => family.D indices) (family_weak_gradient family)
    (fun indices _ => Lp.memLp (family.D indices)) function hcontinuous
  simpa only [family.D_nil] using hequal

end

end JSPPenrose.InteriorSobolevAlgebra
