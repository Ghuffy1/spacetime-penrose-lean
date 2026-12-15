module

public import JSPPenrose.FiniteRankCompactApproximation
public import EllipticPdes.Brouwer.Brouwer
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
Schauder and Schaefer fixed-point theorems for real normed spaces.
Finite-dimensional approximation is obtained by convex continuous selection.
The compactness limit and radial retraction follow the existing HilbertSchaefer argument.
The imported Brouwer theorem retains the upstream license and attribution recorded there.
-/

@[expose] public section

namespace JSPPenrose.NormedFixedPoint

noncomputable section

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_approximate_fixedPoint_closedBall
    (function : E → E) (hcontinuous : Continuous function)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (himage : MapsTo function (closedBall 0 radius) (closedBall 0 radius))
    (hcompact : IsCompact (closure (function '' closedBall 0 radius)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ point ∈ closedBall 0 radius, ‖function point - point‖ < epsilon := by
  classical
  let compact := closure (function '' closedBall 0 radius)
  have hbound (point : E) (hpoint : point ∈ compact) : ‖point‖ ≤ radius := by
    apply mem_closedBall_zero_iff.mp
    apply closure_minimal (s := function '' closedBall 0 radius) _ isClosed_closedBall hpoint
    rintro _ ⟨input, hinput, rfl⟩
    exact himage hinput
  obtain ⟨subspace, hfinite, approximation, happroximation⟩ :=
    exists_finiteDimensional_compact_approximation compact hcompact radius hbound epsilon hepsilon
  letI : FiniteDimensional ℝ subspace := hfinite
  let domain := closedBall (0 : subspace) radius
  have hinput (point : domain) : (point.val : E) ∈ closedBall 0 radius := by
    simpa only [domain, mem_closedBall, dist_zero_right, Submodule.norm_coe] using point.property
  let inputMap : C(domain, compact) := {
    toFun := fun point => ⟨function (point.val : E),
      subset_closure (mem_image_of_mem function (hinput point))⟩
    continuous_toFun := (hcontinuous.comp
      (subspace.subtypeL.continuous.comp continuous_subtype_val)).subtype_mk _
  }
  let finiteMap : C(domain, domain) := {
    toFun := fun point => ⟨approximation (inputMap point),
      mem_closedBall_zero_iff.mpr (happroximation (inputMap point)).2⟩
    continuous_toFun := (approximation.continuous.comp inputMap.continuous).subtype_mk _
  }
  obtain ⟨point, hfixed⟩ := EllipticPdes.Brouwer.brouwer_fixed_point domain
    (convex_closedBall (0 : subspace) radius) (isCompact_closedBall (0 : subspace) radius)
    ⟨0, mem_closedBall_self hradius⟩ finiteMap
  have hfixedAmbient : (approximation (inputMap point) : E) = (point.val : E) :=
    congrArg (fun value : domain => (value.val : E)) hfixed
  have hclose := (happroximation (inputMap point)).1
  change dist (approximation (inputMap point) : E) (function (point.val : E)) < epsilon at hclose
  rw [hfixedAmbient] at hclose
  exact ⟨(point.val : E), hinput point, by
    simpa only [dist_eq_norm, norm_sub_rev] using hclose⟩

theorem schauder_closedBall
    (function : E → E) (hcontinuous : Continuous function)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (himage : MapsTo function (closedBall 0 radius) (closedBall 0 radius))
    (hcompact : IsCompact (closure (function '' closedBall 0 radius))) :
    ∃ point ∈ closedBall 0 radius, function point = point := by
  classical
  have happroximate (index : ℕ) :
      ∃ point ∈ closedBall 0 radius, ‖function point - point‖ < 1 / ((index : ℝ) + 1) :=
    exists_approximate_fixedPoint_closedBall function hcontinuous radius hradius himage hcompact
      (1 / ((index : ℝ) + 1)) (by positivity)
  choose points hpoints herror using happroximate
  have hresidual : Tendsto (fun index => function (points index) - points index) atTop (𝓝 0) :=
    squeeze_zero_norm (fun index => (herror index).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨limit, _, indices, hindices, himageLimit⟩ := hcompact.tendsto_subseq
    (fun index => subset_closure (mem_image_of_mem function (hpoints index)))
  have hpointLimit : Tendsto (points ∘ indices) atTop (𝓝 limit) := by
    have h := himageLimit.sub (hresidual.comp hindices.tendsto_atTop)
    convert h using 1
    · ext index
      dsimp only [Function.comp_apply]
      abel
    · simp only [sub_zero]
  have hlimitBall : limit ∈ closedBall 0 radius :=
    isClosed_closedBall.mem_of_tendsto hpointLimit
      (Eventually.of_forall fun index => hpoints (indices index))
  have hfunctionLimit := (hcontinuous.tendsto limit).comp hpointLimit
  exact ⟨limit, hlimitBall, tendsto_nhds_unique hfunctionLimit himageLimit⟩

def radialRetraction (radius : ℝ) (point : E) : E :=
  (radius / max radius ‖point‖) • point

theorem radialRetraction_continuous (radius : ℝ) (hradius : 0 < radius) :
    Continuous (radialRetraction (E := E) radius) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun point => (hradius.trans_le (le_max_left radius ‖point‖)).ne')).smul continuous_id

theorem radialRetraction_mem_closedBall (radius : ℝ) (hradius : 0 < radius) (point : E) :
    radialRetraction radius point ∈ closedBall 0 radius := by
  have hmax : 0 < max radius ‖point‖ := hradius.trans_le (le_max_left _ _)
  have hscalar : 0 ≤ radius / max radius ‖point‖ := div_nonneg hradius.le hmax.le
  rw [mem_closedBall_zero_iff, radialRetraction, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar]
  calc
    radius / max radius ‖point‖ * ‖point‖ ≤ radius / max radius ‖point‖ * max radius ‖point‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hscalar
    _ = radius := div_mul_cancel₀ radius hmax.ne'

theorem radialRetraction_eq_self (radius : ℝ) (hradius : 0 < radius) {point : E}
    (hpoint : ‖point‖ ≤ radius) : radialRetraction radius point = point := by
  simp only [radialRetraction, max_eq_left hpoint, div_self hradius.ne', one_smul]

theorem schaefer
    (function : E → E) (hcontinuous : Continuous function)
    (hcompact : ∀ bounded : Set E, Bornology.IsBounded bounded →
      IsCompact (closure (function '' bounded)))
    (bound : ℝ)
    (hapriori : ∀ point : E, ∀ scale ∈ Icc (0 : ℝ) 1,
      point = scale • function point → ‖point‖ ≤ bound) :
    ∃ point : E, function point = point := by
  let radius := max bound 0 + 1
  have hradius : 0 < radius := by dsimp only [radius]; linarith [le_max_right bound 0]
  have hboundRadius : bound < radius := by dsimp only [radius]; linarith [le_max_left bound 0]
  let truncate := radialRetraction (E := E) radius
  let retracted := truncate ∘ function
  have htruncate : Continuous truncate := radialRetraction_continuous radius hradius
  have hretracted : Continuous retracted := htruncate.comp hcontinuous
  have hself : MapsTo retracted (closedBall 0 radius) (closedBall 0 radius) :=
    fun point _ => radialRetraction_mem_closedBall radius hradius (function point)
  have hrelative := hcompact (closedBall 0 radius) isBounded_closedBall
  have hretractedCompact : IsCompact (closure (retracted '' closedBall 0 radius)) := by
    apply (hrelative.image htruncate).closure_of_subset
    rintro _ ⟨point, hpoint, rfl⟩
    exact ⟨function point, subset_closure (mem_image_of_mem function hpoint), rfl⟩
  obtain ⟨point, _, hfixed⟩ :=
    schauder_closedBall retracted hretracted radius hradius.le hself hretractedCompact
  let scale := radius / max radius ‖function point‖
  have hmax : 0 < max radius ‖function point‖ := hradius.trans_le (le_max_left _ _)
  have hscale : scale ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hradius.le hmax.le, (div_le_one hmax).mpr (le_max_left _ _)⟩
  have hscaled : point = scale • function point := hfixed.symm
  have hpointBound : ‖point‖ ≤ bound := hapriori point scale hscale hscaled
  have himageBound : ‖function point‖ ≤ radius := by
    by_contra hnot
    have hlarge : radius < ‖function point‖ := lt_of_not_ge hnot
    have hpointRadius : ‖point‖ = radius := by
      rw [hscaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale.1]
      change radius / max radius ‖function point‖ * ‖function point‖ = radius
      rw [max_eq_right hlarge.le]
      exact div_mul_cancel₀ radius (hradius.trans hlarge).ne'
    linarith
  refine ⟨point, ?_⟩
  have hidentity := radialRetraction_eq_self radius hradius himageBound
  change radialRetraction radius (function point) = point at hfixed
  rwa [hidentity] at hfixed

end

end JSPPenrose.NormedFixedPoint
