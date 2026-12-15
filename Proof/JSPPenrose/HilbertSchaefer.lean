module

public import EllipticPdes.Brouwer.Brouwer
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
Schauder's fixed-point theorem for a closed ball in a real Hilbert space,
followed by Schaefer's theorem with an explicit bound on all homotopy
solutions. Finite nets of the compact image determine finite-dimensional
orthogonal projections. Brouwer supplies approximate fixed points, and
compactness supplies the limit.

The imported Brouwer theorem is the MIT-licensed harfe development at
93a3eed3364281a9dbf9652bb52356a8db65057c, as namespaced in EllipticPDE
commit c47acceaf985f59e1cf3257ffea077a73ea99dae. The five modules are in
Proof/EllipticPdes/Brouwer. See third_party/elliptic-pde/UPSTREAM.json
for source hashes and third_party/elliptic-pde for the licenses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace JSPPenrose.HilbertFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem exists_finiteDimensional_projection_approximation
    (compact : Set H) (hcompact : IsCompact compact) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ subspace : Submodule ℝ H, ∃ hfinite : FiniteDimensional ℝ subspace,
      letI := hfinite
      ∀ point ∈ compact, ‖subspace.starProjection point - point‖ < epsilon := by
  classical
  obtain ⟨centers, _, hfinite, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hcompact.totallyBounded epsilon hepsilon
  let subspace := Submodule.span ℝ centers
  let : FiniteDimensional ℝ subspace := FiniteDimensional.span_of_finite ℝ hfinite
  refine ⟨subspace, inferInstance, ?_⟩
  intro point hpoint
  obtain ⟨center, hcenter, hclose⟩ := Set.mem_iUnion₂.mp (hcover hpoint)
  have hcenterSubspace : center ∈ subspace := Submodule.subset_span hcenter
  rw [norm_sub_rev, Submodule.starProjection_minimal]
  have hcloseNorm : ‖point - center‖ < epsilon := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hclose
  apply lt_of_le_of_lt ?_ hcloseNorm
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
    (⟨center, hcenterSubspace⟩ : subspace)

theorem exists_approximate_fixedPoint_closedBall
    (function : H → H) (hcontinuous : Continuous function)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (himage : MapsTo function (closedBall 0 radius) (closedBall 0 radius))
    (hcompact : IsCompact (closure (function '' closedBall 0 radius)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ point ∈ closedBall 0 radius, ‖function point - point‖ < epsilon := by
  classical
  obtain ⟨subspace, hfinite, happroximate⟩ := exists_finiteDimensional_projection_approximation
    (closure (function '' closedBall 0 radius)) hcompact epsilon hepsilon
  let : FiniteDimensional ℝ subspace := hfinite
  let project := subspace.orthogonalProjectionOnto
  let domain := closedBall (0 : subspace) radius
  have hinput (point : domain) : (point.val : H) ∈ closedBall 0 radius := by
    simpa only [domain, mem_closedBall, dist_zero_right, Submodule.norm_coe] using point.property
  have hself (point : domain) : project (function (point.val : H)) ∈ domain := by
    apply mem_closedBall_zero_iff.mpr
    exact (subspace.norm_orthogonalProjectionOnto_apply_le _).trans
      (mem_closedBall_zero_iff.mp (himage (hinput point)))
  let finiteMap : C(domain, domain) := {
    toFun := fun point => ⟨project (function (point.val : H)), hself point⟩
    continuous_toFun := (project.continuous.comp (hcontinuous.comp
      (subspace.subtypeL.continuous.comp continuous_subtype_val))).subtype_mk _
  }
  obtain ⟨point, hfixed⟩ := EllipticPdes.Brouwer.brouwer_fixed_point domain
    (convex_closedBall (0 : subspace) radius) (isCompact_closedBall (0 : subspace) radius)
    ⟨0, mem_closedBall_self hradius⟩ finiteMap
  have hfixedAmbient : (project (function (point.val : H)) : H) = (point.val : H) :=
    congrArg (fun value : domain => (value.val : H)) hfixed
  refine ⟨(point.val : H), hinput point, ?_⟩
  have h := happroximate (function (point.val : H))
    (subset_closure (mem_image_of_mem function (hinput point)))
  change ‖(project (function (point.val : H)) : H) - function (point.val : H)‖ < epsilon at h
  rwa [hfixedAmbient, norm_sub_rev] at h

theorem schauder_closedBall
    (function : H → H) (hcontinuous : Continuous function)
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
    isClosed_closedBall.mem_of_tendsto hpointLimit (Eventually.of_forall fun index => hpoints (indices index))
  have hfunctionLimit := (hcontinuous.tendsto limit).comp hpointLimit
  exact ⟨limit, hlimitBall, tendsto_nhds_unique hfunctionLimit himageLimit⟩

def radialRetraction (radius : ℝ) (point : H) : H :=
  (radius / max radius ‖point‖) • point

omit [CompleteSpace H] in
theorem radialRetraction_continuous (radius : ℝ) (hradius : 0 < radius) :
    Continuous (radialRetraction (H := H) radius) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun point => (hradius.trans_le (le_max_left radius ‖point‖)).ne')).smul continuous_id

omit [CompleteSpace H] in
theorem radialRetraction_mem_closedBall (radius : ℝ) (hradius : 0 < radius) (point : H) :
    radialRetraction radius point ∈ closedBall 0 radius := by
  have hmax : 0 < max radius ‖point‖ := hradius.trans_le (le_max_left _ _)
  have hscalar : 0 ≤ radius / max radius ‖point‖ := div_nonneg hradius.le hmax.le
  rw [mem_closedBall_zero_iff, radialRetraction, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar]
  calc
    radius / max radius ‖point‖ * ‖point‖ ≤ radius / max radius ‖point‖ * max radius ‖point‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hscalar
    _ = radius := div_mul_cancel₀ radius hmax.ne'

omit [CompleteSpace H] in
theorem radialRetraction_eq_self (radius : ℝ) (hradius : 0 < radius) {point : H}
    (hpoint : ‖point‖ ≤ radius) : radialRetraction radius point = point := by
  simp only [radialRetraction, max_eq_left hpoint, div_self hradius.ne', one_smul]

theorem schaefer
    (function : H → H) (hcontinuous : Continuous function)
    (hcompact : ∀ bounded : Set H, Bornology.IsBounded bounded → IsCompact (closure (function '' bounded)))
    (bound : ℝ)
    (hapriori : ∀ point : H, ∀ scale ∈ Icc (0 : ℝ) 1,
      point = scale • function point → ‖point‖ ≤ bound) :
    ∃ point : H, function point = point := by
  let radius := max bound 0 + 1
  have hradius : 0 < radius := by dsimp only [radius]; linarith [le_max_right bound 0]
  have hboundRadius : bound < radius := by dsimp only [radius]; linarith [le_max_left bound 0]
  let truncate := radialRetraction (H := H) radius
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
  obtain ⟨point, _, hfixed⟩ := schauder_closedBall retracted hretracted radius hradius.le hself hretractedCompact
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

end JSPPenrose.HilbertFixedPoint
