module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Localization of a genuinely smooth profile defined only on a neighborhood
of a compact parameter and spatial set. The extension agrees on a whole
neighborhood, so its horizontal derivatives also agree there.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_profile_extension_near_compact (profile : P → E → ℝ)
    {parameters : Set P} {points : Set E} {domain : Set (P × E)}
    (hparameters : IsCompact parameters) (hpoints : IsCompact points)
    (hdomain : IsOpen domain) (hinside : parameters ×ˢ points ⊆ domain)
    (hsmooth : ∀ pair ∈ domain, ContDiffAt ℝ ∞ (Function.uncurry profile) pair) :
    ∃ (extension : P → E → ℝ) (neighborhood : Set (P × E)),
      ContDiff ℝ ∞ (Function.uncurry extension) ∧ IsOpen neighborhood ∧
      parameters ×ˢ points ⊆ neighborhood ∧ neighborhood ⊆ domain ∧
      EqOn (Function.uncurry extension) (Function.uncurry profile) neighborhood := by
  have hcompact := hparameters.prod hpoints
  obtain ⟨larger, hlarger, hlargeInside, hlargeDomain⟩ :=
    exists_compact_between hcompact hdomain hinside
  obtain ⟨supportCompact, hsupportCompact, hlargeSupport, hsupportDomain⟩ :=
    exists_compact_between hlarger hdomain hlargeDomain
  obtain ⟨cutoff, hcutoffSmooth, _hcutoffRange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior (s := supportCompact)) hlarger.isClosed hlargeSupport
  have hcutoffDomain : tsupport cutoff ⊆ domain := by
    rw [tsupport, hsupport]
    exact (closure_minimal interior_subset hsupportCompact.isClosed).trans hsupportDomain
  let extended : P × E → ℝ := fun pair => cutoff pair * profile pair.1 pair.2
  have hextended : ContDiff ℝ ∞ extended := by
    rw [contDiff_iff_contDiffAt]
    intro pair
    by_cases hpair : pair ∈ tsupport cutoff
    · exact hcutoffSmooth.contDiffAt.mul (hsmooth pair (hcutoffDomain hpair))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hpair
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : P × E => (0 : ℝ)) pair).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      change cutoff other * profile other.1 other.2 = 0
      rw [hother, Pi.zero_apply, zero_mul]
  refine ⟨fun parameter point => extended (parameter, point), interior larger,
    hextended, isOpen_interior, hlargeInside, interior_subset.trans hlargeDomain, ?_⟩
  intro pair hpair
  change cutoff pair * profile pair.1 pair.2 = profile pair.1 pair.2
  rw [(hone pair).mp (interior_subset hpair), one_mul]

theorem profile_extension_horizontal_derivatives
    (extension profile : P → E → ℝ) {neighborhood : Set (P × E)}
    (hopen : IsOpen neighborhood)
    (hequal : EqOn (Function.uncurry extension) (Function.uncurry profile) neighborhood)
    {parameter : P} {point : E} (hpoint : (parameter, point) ∈ neighborhood) :
    extension parameter point = profile parameter point ∧
      fderiv ℝ (extension parameter) point = fderiv ℝ (profile parameter) point ∧
      fderiv ℝ (fderiv ℝ (extension parameter)) point =
        fderiv ℝ (fderiv ℝ (profile parameter)) point := by
  have hnear : extension parameter =ᶠ[𝓝 point] profile parameter := by
    have hmap : ContinuousAt (fun other : E => (parameter, other)) point :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hmap.preimage_mem_nhds (hopen.mem_nhds hpoint)] with other hother
    exact hequal hother
  exact ⟨hequal hpoint, hnear.fderiv_eq, hnear.fderiv.fderiv_eq⟩

end

end JSPPenrose.CollarConstraint
