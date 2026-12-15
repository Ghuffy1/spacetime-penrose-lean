module

public import EllipticPdes.Embedding.Morrey
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.LocallyConstant.Basic

/-!
A locally integrable scalar with zero weak derivative is almost everywhere
constant on a connected open Euclidean domain. Morrey's theorem applies
with an arbitrary exponent larger than the dimension because the weak
derivative is the zero field. Its Hölder constant is then zero.

The connected-domain theorem glues the constants on overlapping balls.
The final result shows that a nonempty open zero region kills the constant.
No continuous representative is required as an input.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology NNReal ENNReal

namespace JSPPenrose.WeakGradientConstancy

open EllipticPdes EllipticPdes.Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {measure : Measure E} [measure.IsAddHaarMeasure]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
theorem ae_constant_of_zero_weak_derivative_ball
    (center : E) {radius : ℝ} (hradius : 0 < radius) (function : E → ℝ)
    (hintegrable : IntegrableOn function (ball center radius) measure)
    (hweak : HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩ function
      (0 : E → E →L[ℝ] ℝ) measure) :
    ∃ constant : ℝ,
      function =ᵐ[measure.restrict (ball center radius)] (fun _ => constant) := by
  let dimension : ℕ := Module.finrank ℝ E
  let exponent : ℝ := (dimension : ℝ) + 1
  let zeroDerivative : E → E →L[ℝ] ℝ := fun _ => 0
  have hdimension : 0 < dimension := Module.finrank_pos
  have hexponent : (dimension : ℝ) < exponent := by dsimp only [exponent]; linarith
  have hzeroLp : MemLp zeroDerivative (ENNReal.ofReal exponent)
      (measure.restrict (ball center radius)) := by
    change MemLp (0 : E → E →L[ℝ] ℝ) (ENNReal.ofReal exponent)
      (measure.restrict (ball center radius))
    exact MemLp.zero (α := E) (ε := E →L[ℝ] ℝ)
      (p := ENNReal.ofReal exponent) (μ := measure.restrict (ball center radius))
  have hmorrey : ∃ constant : ℝ≥0, ∀ (value : E → ℝ) (derivative : E → E →L[ℝ] ℝ),
      IntegrableOn value (ball center radius) measure →
      MemLp derivative (ENNReal.ofReal exponent) (measure.restrict (ball center radius)) →
      HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩ value derivative measure →
      ∃ representative : E → ℝ,
        representative =ᵐ[measure.restrict (ball center radius)] value ∧
        HolderOnWith (constant * (eLpNorm derivative (ENNReal.ofReal exponent)
          (measure.restrict (ball center radius))).toNNReal)
          (morreyExponent dimension exponent) representative (ball center radius) :=
    exists_holderOnWith_of_hasWeakFDerivOn (E := E) (μ := measure) (F := ℝ)
      (d := dimension) rfl hdimension (p := exponent) hexponent center hradius
  obtain ⟨constant, hestimate⟩ := hmorrey
  obtain ⟨representative, hequal, hholder⟩ :=
    hestimate function zeroDerivative hintegrable hzeroLp hweak
  have hnorm : eLpNorm zeroDerivative (ENNReal.ofReal exponent)
      (measure.restrict (ball center radius)) = 0 := by
    change eLpNorm (0 : E → E →L[ℝ] ℝ) (ENNReal.ofReal exponent)
      (measure.restrict (ball center radius)) = 0
    exact eLpNorm_zero (α := E) (ε := E →L[ℝ] ℝ)
      (p := ENNReal.ofReal exponent) (μ := measure.restrict (ball center radius))
  have hholderZero : HolderOnWith 0 (morreyExponent dimension exponent)
      representative (ball center radius) := by
    rw [hnorm, ENNReal.toNNReal_zero, mul_zero] at hholder
    exact hholder
  have hconstant (point : E) (hpoint : point ∈ ball center radius) :
      representative point = representative center := by
    have hbound : edist (representative point) (representative center) ≤ 0 := by
      have h := hholderZero.edist_le hpoint (mem_ball_self hradius)
      simpa only [ENNReal.coe_zero, zero_mul] using h
    exact edist_eq_zero.mp (le_antisymm hbound bot_le)
  refine ⟨representative center, ?_⟩
  filter_upwards [hequal, ae_restrict_mem isOpen_ball.measurableSet]
    with point hpointEqual hpoint
  exact hpointEqual.symm.trans (hconstant point hpoint)

theorem constants_eq_of_ae_on_open_overlap
    (function : E → ℝ) {first second : Set E}
    (hfirst : IsOpen first) (hsecond : IsOpen second)
    (hoverlap : (first ∩ second).Nonempty) (firstConstant secondConstant : ℝ)
    (hfirstEqual : function =ᵐ[measure.restrict first] (fun _ => firstConstant))
    (hsecondEqual : function =ᵐ[measure.restrict second] (fun _ => secondConstant)) :
    firstConstant = secondConstant := by
  have hfirstLocal : function =ᵐ[measure.restrict (first ∩ second)]
      (fun _ => firstConstant) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hfirstEqual
  have hsecondLocal : function =ᵐ[measure.restrict (first ∩ second)]
      (fun _ => secondConstant) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hsecondEqual
  have hequal : (fun _ : E => firstConstant)
      =ᵐ[measure.restrict (first ∩ second)] (fun _ => secondConstant) :=
    hfirstLocal.symm.trans hsecondLocal
  obtain ⟨point, hpoint⟩ := hoverlap
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hequal (hfirst.inter hsecond)
    continuousOn_const continuousOn_const hpoint

theorem ae_constant_of_zero_weak_derivative
    (domain : Set E) (hopen : IsOpen domain) (hconnected : IsPreconnected domain)
    (function : E → ℝ)
    (hweak : HasWeakFDerivOn ⟨domain, hopen⟩ function
      (0 : E → E →L[ℝ] ℝ) measure) :
    ∃ constant : ℝ, function =ᵐ[measure.restrict domain] (fun _ => constant) := by
  classical
  have hlocal (point : domain) : ∃ radius : ℝ, 0 < radius ∧ ∃ constant : ℝ,
      ball point.val radius ⊆ domain ∧
        function =ᵐ[measure.restrict (ball point.val radius)] (fun _ => constant) := by
    obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds point.property)
    have hhalf : 0 < radius / 2 := half_pos hradius
    have hclosed : closedBall point.val (radius / 2) ⊆ domain :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hintegrable : IntegrableOn function (ball point.val (radius / 2)) measure :=
      ((hweak 0).locallyIntegrableOn_fun.integrableOn_compact_subset hclosed
        (isCompact_closedBall point.val (radius / 2))).mono_set ball_subset_closedBall
    have hweakLocal : HasWeakFDerivOn ⟨ball point.val (radius / 2), isOpen_ball⟩
        function (0 : E → E →L[ℝ] ℝ) measure :=
      hweak.mono (ball_subset_closedBall.trans hclosed)
    obtain ⟨constant, hequal⟩ := ae_constant_of_zero_weak_derivative_ball
      point.val hhalf function hintegrable hweakLocal
    exact ⟨radius / 2, hhalf, constant, ball_subset_closedBall.trans hclosed, hequal⟩
  choose radius hpositive localConstant hsubset hequal using hlocal
  have hnear (first second : domain)
      (hsecond : second.val ∈ ball first.val (radius first)) :
      localConstant first = localConstant second := by
    exact constants_eq_of_ae_on_open_overlap function isOpen_ball isOpen_ball
      ⟨second.val, hsecond, mem_ball_self (hpositive second)⟩
      (localConstant first) (localConstant second) (hequal first) (hequal second)
  have hlocallyConstant : IsLocallyConstant localConstant := by
    apply (IsLocallyConstant.iff_exists_open localConstant).mpr
    intro point
    refine ⟨Subtype.val ⁻¹' ball point.val (radius point),
      isOpen_ball.preimage continuous_subtype_val, mem_ball_self (hpositive point), ?_⟩
    intro other hother
    exact (hnear point other hother).symm
  letI : PreconnectedSpace domain := isPreconnected_iff_preconnectedSpace.mp hconnected
  obtain ⟨constant, hconstant⟩ := hlocallyConstant.exists_eq_const
  have hlocalEqual (point : domain) :
      function =ᵐ[measure.restrict (ball point.val (radius point))] (fun _ => constant) := by
    simpa only [show localConstant point = constant from congrFun hconstant point] using hequal point
  obtain ⟨cover, hcountable, hcover⟩ :=
    isOpen_iUnion_countable (fun point : domain => ball point.val (radius point))
      (fun _ => isOpen_ball)
  have hall : (⋃ point : domain, ball point.val (radius point)) = domain := by
    apply Subset.antisymm
    · exact iUnion_subset hsubset
    · intro point hpoint
      exact mem_iUnion.mpr ⟨⟨point, hpoint⟩, mem_ball_self (hpositive ⟨point, hpoint⟩)⟩
  have hcovered : (⋃ point ∈ cover, ball point.val (radius point)) = domain := hcover.trans hall
  refine ⟨constant, ?_⟩
  rw [← hcovered]
  apply (ae_eq_restrict_biUnion_iff (fun point : domain => ball point.val (radius point))
    hcountable function (fun _ => constant)).mpr
  exact fun point _ => hlocalEqual point

theorem ae_zero_of_zero_weak_derivative_and_open_zero_region
    (domain : Set E) (hopen : IsOpen domain) (hconnected : IsPreconnected domain)
    (function : E → ℝ)
    (hweak : HasWeakFDerivOn ⟨domain, hopen⟩ function
      (0 : E → E →L[ℝ] ℝ) measure)
    (zeroRegion : Set E) (hzeroOpen : IsOpen zeroRegion) (hzeroNonempty : zeroRegion.Nonempty)
    (hzeroSubset : zeroRegion ⊆ domain)
    (hzero : function =ᵐ[measure.restrict zeroRegion] (0 : E → ℝ)) :
    function =ᵐ[measure.restrict domain] (0 : E → ℝ) := by
  obtain ⟨constant, hequal⟩ := ae_constant_of_zero_weak_derivative
    domain hopen hconnected function hweak
  have hconstant : constant = 0 :=
    constants_eq_of_ae_on_open_overlap function hzeroOpen hzeroOpen
      (by simpa only [inter_self] using hzeroNonempty) constant 0
      (ae_restrict_of_ae_restrict_of_subset hzeroSubset hequal) hzero
  change function =ᵐ[measure.restrict domain] (fun _ => (0 : ℝ))
  simpa only [hconstant] using hequal

theorem ae_zero_of_compact_support_and_zero_weak_derivative
    (function : E → ℝ) (compact : Set E) (hcompact : IsCompact compact)
    (hweak : HasWeakFDerivOn ⟨univ, isOpen_univ⟩ function
      (0 : E → E →L[ℝ] ℝ) measure)
    (hsupport : ∀ᵐ point ∂measure, point ∉ compact → function point = 0) :
    function =ᵐ[measure] (0 : E → ℝ) := by
  have hzero : function =ᵐ[measure.restrict compactᶜ] (0 : E → ℝ) := by
    filter_upwards [ae_restrict_of_ae hsupport,
      ae_restrict_mem hcompact.isClosed.isOpen_compl.measurableSet]
      with point hpoint houtside
    exact hpoint houtside
  have hresult := ae_zero_of_zero_weak_derivative_and_open_zero_region
    univ isOpen_univ isPreconnected_univ function hweak compactᶜ
    hcompact.isClosed.isOpen_compl (Set.nonempty_compl.mpr hcompact.ne_univ)
    (subset_univ _) hzero
  simpa only [Measure.restrict_univ] using hresult

end JSPPenrose.WeakGradientConstancy

end
