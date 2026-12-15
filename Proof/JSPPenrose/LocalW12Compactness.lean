module

public import JSPPenrose.CompactSupportRellich
public import JSPPenrose.DeGiorgiBallCutoff
public import EllipticPdes.Regularity.Local.WeakSolution
public import EllipticPdes.Regularity.Interior.Support
public import EllipticPdes.Regularity.WeakLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Restriction from the local weak-gradient graph space to L2 on an
interior set is compact whenever a fixed smooth cutoff equals one there.
The compactness is obtained from the actual whole-space weak gradient of
the cutoff graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {domain : Set (EuclideanSpace ℝ (Fin dimension))}

def localValueRestriction (hdomain : MeasurableSet domain)
    (region : Set (EuclideanSpace ℝ (Fin dimension))) :
    W12 domain →L[ℝ] L2D region :=
  (restrictL2 (Ω := region)).comp
    ((extendL2 hdomain).toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D domain) 0).comp
        (W12 domain).subtypeL))

theorem localValueRestriction_ae (hdomain : MeasurableSet domain)
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : MeasurableSet region)
    (hsubset : region ⊆ domain) (graph : W12 domain) :
    (localValueRestriction hdomain region graph : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] ((graph : H1amb domain) 0) :=
  coeFn_restrictL2_extendL2_of_subset hdomain hregion hsubset ((graph : H1amb domain) 0)

private def localizedComponent (hdomain : MeasurableSet domain)
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (index : Fin (dimension + 1)) : W12 domain →L[ℝ] EucL2 dimension :=
  (extendL2 hdomain).toContinuousLinearMap.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D domain) index).comp
      ((cutoffMul hcutoff).comp (W12 domain).subtypeL))

theorem isCompact_localValueRestriction
    (hdomain : IsOpen domain)
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : MeasurableSet region)
    (hsubset : region ⊆ domain)
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : EqOn cutoff 1 region) :
    IsCompactOperator (localValueRestriction hdomain.measurableSet region) := by
  obtain ⟨radius, hradius⟩ := hcutoff.2.1.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin dimension))
  let value := localizedComponent hdomain.measurableSet hcutoff 0
  let derivative := fun index : Fin dimension =>
    localizedComponent hdomain.measurableSet hcutoff index.succ
  have hsupport (graph : W12 domain) : ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : EuclideanSpace ℝ (Fin dimension)) radius → value graph point = 0 := by
    have hzero : ∀ᵐ point ∂volume.restrict domain, point ∉ tsupport cutoff →
        cutoffMul hcutoff (graph : H1amb domain) 0 point = 0 := by
      simpa only [cutoffMulOn_apply_zero] using
        mulTest_ae_eq_zero_off_tsupport hcutoff ((graph : H1amb domain) 0)
    have hwhole := extendL2_supp_of_ae_restrict hdomain.measurableSet
      (cutoffMul hcutoff (graph : H1amb domain) 0) hzero
    filter_upwards [hwhole] with point hpoint houtside
    change extendL2 hdomain.measurableSet (cutoffMul hcutoff (graph : H1amb domain) 0) point = 0
    by_contra hnonzero
    exact houtside (hradius (hpoint hnonzero))
  have hweak (graph : W12 domain) :
      HasWeakGradOn univ (value graph) (fun index => derivative index graph) := by
    have hzero := cutoffMul_mem_H01_of_mem_W12 hdomain hcutoff graph.property
    intro test hsmooth hcompact _ index
    change (∫ point in univ,
      extendL2 hdomain.measurableSet (cutoffMul hcutoff (graph : H1amb domain) 0) point *
        partialD index test point) =
      -(∫ point in univ,
        extendL2 hdomain.measurableSet (cutoffMul hcutoff (graph : H1amb domain) index.succ) point *
          test point)
    simpa only [Measure.restrict_univ] using
      hasWeakDeriv_extendL2_of_mem_H01 hdomain.measurableSet index hzero test hsmooth hcompact
  have hcompact := CompactSupportRellich.isCompactOperator_of_fixed_support_weak_H1
    value derivative radius hsupport hweak
  have hequal : localValueRestriction hdomain.measurableSet region =
      (restrictL2 (Ω := region)).comp value := by
    apply ContinuousLinearMap.ext
    intro graph
    change restrictL2 (Ω := region)
        (extendL2 hdomain.measurableSet ((graph : H1amb domain) 0)) =
      restrictL2 (Ω := region)
        (extendL2 hdomain.measurableSet (cutoffMul hcutoff (graph : H1amb domain) 0))
    rw [cutoffMulOn_apply_zero]
    exact (restrictL2_extendL2_mulTest_of_eqOn hdomain.measurableSet hregion hsubset
      hcutoff hone ((graph : H1amb domain) 0)).symm
  rw [hequal]
  exact hcompact.clm_comp (restrictL2 (Ω := region))

theorem isCompact_localValueRestriction_ball
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius : ℝ} (hinner : 0 ≤ innerRadius)
    (hgap : innerRadius < outerRadius) :
    IsCompactOperator (localValueRestriction
      (isOpen_ball (x := center) (ε := outerRadius)).measurableSet
      (ball center innerRadius)) := by
  let middle := (innerRadius + outerRadius) / 2
  have hfirst : innerRadius < middle := by dsimp only [middle]; linarith
  have hsecond : middle < outerRadius := by dsimp only [middle]; linarith
  let cutoff := DeGiorgi.ballCutoff center innerRadius middle
  have hsupport : tsupport cutoff ⊆ closedBall center middle :=
    DeGiorgi.ballCutoff_support center hinner hfirst
  have hcutoff : IsTestFn (ball center outerRadius) cutoff :=
    ⟨DeGiorgi.ballCutoff_smooth center innerRadius middle,
      (isCompact_closedBall center middle).of_isClosed_subset (isClosed_tsupport cutoff) hsupport,
      hsupport.trans (closedBall_subset_ball hsecond)⟩
  exact isCompact_localValueRestriction isOpen_ball isOpen_ball.measurableSet
    (ball_subset_ball hgap.le) hcutoff (fun point hpoint =>
      DeGiorgi.ballCutoff_eq_one center hinner hfirst (ball_subset_closedBall hpoint))

theorem exists_local_L2_convergent_subsequence
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius bound : ℝ} (hinner : 0 ≤ innerRadius)
    (hgap : innerRadius < outerRadius)
    (sequence : ℕ → W12 (ball center outerRadius))
    (hbound : ∀ number, ‖sequence number‖ ≤ bound) :
    ∃ limit : L2D (ball center innerRadius), ∃ indices : ℕ → ℕ, StrictMono indices ∧
      Tendsto (fun number => localValueRestriction isOpen_ball.measurableSet
        (ball center innerRadius) (sequence (indices number))) atTop (𝓝 limit) := by
  let restriction := localValueRestriction
    (isOpen_ball (x := center) (ε := outerRadius)).measurableSet (ball center innerRadius)
  have hcompact : IsCompact (closure (restriction '' closedBall 0 bound)) :=
    (isCompact_localValueRestriction_ball center hinner hgap).isCompact_closure_image_closedBall bound
  have hmember (number : ℕ) : restriction (sequence number) ∈
      closure (restriction '' closedBall 0 bound) :=
    subset_closure ⟨sequence number, by simpa only [mem_closedBall_zero_iff] using hbound number, rfl⟩
  obtain ⟨limit, _, indices, hindices, hlimit⟩ := hcompact.tendsto_subseq hmember
  exact ⟨limit, indices, hindices, hlimit⟩

theorem exists_local_strong_and_weak_subsequence
    (center : EuclideanSpace ℝ (Fin dimension))
    {innerRadius outerRadius bound : ℝ} (hinner : 0 ≤ innerRadius)
    (hgap : innerRadius < outerRadius)
    (sequence : ℕ → W12 (ball center outerRadius))
    (hbound : ∀ number, ‖sequence number‖ ≤ bound) :
    ∃ limit : W12 (ball center outerRadius), ∃ indices : ℕ → ℕ,
      StrictMono indices ∧ ‖limit‖ ≤ bound ∧
      (∀ test : W12 (ball center outerRadius),
        Tendsto (fun number => inner ℝ (sequence (indices number)) test) atTop
          (𝓝 (inner ℝ limit test))) ∧
      Tendsto (fun number => localValueRestriction isOpen_ball.measurableSet
        (ball center innerRadius) (sequence (indices number))) atTop
          (𝓝 (localValueRestriction isOpen_ball.measurableSet (ball center innerRadius) limit)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (L2D (ball center outerRadius)) :=
    Lp.SecondCountableTopology
  letI : SecondCountableTopology (H1amb (ball center outerRadius)) :=
    PiLp.secondCountableTopology (p := 2)
      (β := fun _ : Fin (dimension + 1) => L2D (ball center outerRadius))
  letI : SecondCountableTopology (W12 (ball center outerRadius)) := inferInstance
  letI : TopologicalSpace.SeparableSpace (W12 (ball center outerRadius)) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨limit, first, hfirst, hlimit, hweak⟩ :=
    exists_weak_limit_of_bounded_hilbert hbound
  obtain ⟨valueLimit, second, hsecond, hstrong⟩ :=
    exists_local_L2_convergent_subsequence center hinner hgap
      (fun number => sequence (first number)) (fun number => hbound (first number))
  let restriction := localValueRestriction
    (isOpen_ball (x := center) (ε := outerRadius)).measurableSet (ball center innerRadius)
  have hequal : valueLimit = restriction limit := by
    apply ext_inner_right ℝ
    intro test
    have hweakValue : Tendsto
        (fun number => inner ℝ (restriction (sequence (first (second number)))) test)
          atTop (𝓝 (inner ℝ (restriction limit) test)) := by
      have h := (hweak (restriction.adjoint test)).comp hsecond.tendsto_atTop
      simpa only [ContinuousLinearMap.adjoint_inner_right, Function.comp_def] using h
    have hstrongValue := hstrong.inner (𝕜 := ℝ) (tendsto_const_nhds (x := test))
    exact tendsto_nhds_unique hstrongValue hweakValue
  refine ⟨limit, first ∘ second, hfirst.comp hsecond, hlimit, ?_, ?_⟩
  · intro test
    exact (hweak test).comp hsecond.tendsto_atTop
  · simpa only [Function.comp_apply, hequal] using hstrong

end

end JSPPenrose.NonlinearEvans
