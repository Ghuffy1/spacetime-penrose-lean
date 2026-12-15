module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Sequences

/-! Compatible continuous first jets form a Banach space on a compact convex body. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactC1Jet

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} [CompactSpace K]

abbrev Ambient (K : Set E) := C(K, ℝ × (E →L[ℝ] ℝ))

def scalar (jet : Ambient K) (point : E) : ℝ := by
  classical
  exact if hp : point ∈ K then (jet ⟨point, hp⟩).1 else 0

def derivative (jet : Ambient K) (point : E) : E →L[ℝ] ℝ := by
  classical
  exact if hp : point ∈ K then (jet ⟨point, hp⟩).2 else 0

@[simp] theorem scalar_of_mem (jet : Ambient K) {point : E} (hp : point ∈ K) :
    scalar jet point = (jet ⟨point, hp⟩).1 := dif_pos hp

@[simp] theorem derivative_of_mem (jet : Ambient K) {point : E} (hp : point ∈ K) :
    derivative jet point = (jet ⟨point, hp⟩).2 := dif_pos hp

theorem scalar_continuousOn (jet : Ambient K) : ContinuousOn (scalar jet) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun point : K => scalar jet point)
  have hequal : (fun point : K => scalar jet point) = fun point => (jet point).1 := by
    funext point
    exact scalar_of_mem jet point.property
  rw [hequal]
  exact jet.continuous.fst

theorem derivative_continuousOn (jet : Ambient K) : ContinuousOn (derivative jet) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun point : K => derivative jet point)
  have hequal : (fun point : K => derivative jet point) = fun point => (jet point).2 := by
    funext point
    exact derivative_of_mem jet point.property
  rw [hequal]
  exact jet.continuous.snd

def compatible (jet : Ambient K) : Prop :=
  ∀ point ∈ K, HasFDerivWithinAt (scalar jet) (derivative jet point) K point

theorem scalar_tendstoUniformlyOn {Index : Type*} {filter : Filter Index}
    {sequence : Index → Ambient K} {limit : Ambient K}
    (hlimit : Tendsto sequence filter (𝓝 limit)) :
    TendstoUniformlyOn (fun index => scalar (sequence index)) (scalar limit) filter K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  filter_upwards [((Metric.tendsto_nhds (α := Ambient K)).mp hlimit) epsilon hepsilon] with index hindex
  intro point hp
  rw [scalar_of_mem _ hp, scalar_of_mem _ hp]
  rw [dist_comm]
  exact (show dist (sequence index ⟨point, hp⟩).1 (limit ⟨point, hp⟩).1 ≤
    dist (sequence index ⟨point, hp⟩) (limit ⟨point, hp⟩) from le_max_left _ _).trans_lt
    ((ContinuousMap.dist_apply_le_dist ⟨point, hp⟩).trans_lt hindex)

theorem derivative_tendstoUniformlyOn {Index : Type*} {filter : Filter Index}
    {sequence : Index → Ambient K} {limit : Ambient K}
    (hlimit : Tendsto sequence filter (𝓝 limit)) :
    TendstoUniformlyOn (fun index => derivative (sequence index)) (derivative limit) filter K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  filter_upwards [((Metric.tendsto_nhds (α := Ambient K)).mp hlimit) epsilon hepsilon] with index hindex
  intro point hp
  rw [derivative_of_mem _ hp, derivative_of_mem _ hp]
  rw [dist_comm]
  exact (show dist (sequence index ⟨point, hp⟩).2 (limit ⟨point, hp⟩).2 ≤
    dist (sequence index ⟨point, hp⟩) (limit ⟨point, hp⟩) from le_max_right _ _).trans_lt
    ((ContinuousMap.dist_apply_le_dist ⟨point, hp⟩).trans_lt hindex)

theorem tendsto_of_uniform_first_jet {Index : Type*} {filter : Filter Index}
    {sequence : Index → Ambient K} {limit : Ambient K}
    (hscalar : TendstoUniformlyOn (fun index => scalar (sequence index)) (scalar limit) filter K)
    (hderivative : TendstoUniformlyOn (fun index => derivative (sequence index)) (derivative limit) filter K) :
    Tendsto sequence filter (𝓝 limit) := by
  apply (Metric.tendsto_nhds (α := Ambient K)).mpr
  intro epsilon hepsilon
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hscalar) (epsilon / 2) (half_pos hepsilon),
    (Metric.tendstoUniformlyOn_iff.mp hderivative) (epsilon / 2) (half_pos hepsilon)]
    with index hvalue hderiv
  have hbound : dist (sequence index) limit ≤ epsilon / 2 := by
    apply (ContinuousMap.dist_le (half_pos hepsilon).le).mpr
    intro point
    change max (dist (sequence index point).1 (limit point).1)
      (dist (sequence index point).2 (limit point).2) ≤ epsilon / 2
    apply max_le
    · simpa only [scalar_of_mem _ point.property, dist_comm] using (hvalue point point.property).le
    · simpa only [derivative_of_mem _ point.property, dist_comm] using (hderiv point point.property).le
  exact hbound.trans_lt (half_lt_self hepsilon)

theorem tendsto_iff_uniform_first_jet {Index : Type*} {filter : Filter Index}
    {sequence : Index → Ambient K} {limit : Ambient K} :
    Tendsto sequence filter (𝓝 limit) ↔
      TendstoUniformlyOn (fun index => scalar (sequence index)) (scalar limit) filter K ∧
      TendstoUniformlyOn (fun index => derivative (sequence index)) (derivative limit) filter K :=
  ⟨fun hlimit => ⟨scalar_tendstoUniformlyOn hlimit, derivative_tendstoUniformlyOn hlimit⟩,
    fun hlimit => tendsto_of_uniform_first_jet hlimit.1 hlimit.2⟩

theorem compatible_of_tendsto (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    {sequence : ℕ → Ambient K} {limit : Ambient K}
    (hsequence : ∀ index, compatible (sequence index))
    (hlimit : Tendsto sequence atTop (𝓝 limit)) : compatible limit := by
  have hscalar := scalar_tendstoUniformlyOn hlimit
  have hderivative := derivative_tendstoUniformlyOn hlimit
  have hactual (point : E) (hp : point ∈ interior K) :
      HasFDerivAt (scalar limit) (derivative limit point) point :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_interior (hderivative.mono interior_subset)
      (fun index other hother => (hsequence index other (interior_subset hother)).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hother))
      (fun other hother => hscalar.tendsto_at (interior_subset hother)) hp
  intro point hp
  have hboundaryDerivative : HasFDerivWithinAt (scalar limit) (derivative limit point)
      (closure (interior K)) point :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun other hother => (hactual other hother).differentiableAt.differentiableWithinAt)
      hconvex.interior isOpen_interior
      (fun other hother => (scalar_continuousOn limit other (hclosure ▸ hother)).mono interior_subset)
      (by
        have hcontinuous := (derivative_continuousOn limit point hp).mono interior_subset
        exact Filter.Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun other hother =>
          (hactual other hother).fderiv.symm) hcontinuous)
  simpa only [hclosure] using hboundaryDerivative

def submodule : Submodule ℝ (Ambient K) where
  carrier := {jet | compatible jet}
  zero_mem' := by
    intro point hp
    have hzero : scalar (0 : Ambient K) = fun _ => (0 : ℝ) := by
      funext other
      by_cases hother : other ∈ K <;> simp [scalar, hother]
    simpa only [hzero, derivative_of_mem _ hp, ContinuousMap.zero_apply, Prod.snd_zero] using
      hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) point K
  add_mem' := by
    intro first second hfirst hsecond point hp
    have hscalar : scalar (first + second) = fun other => scalar first other + scalar second other := by
      funext other
      by_cases hother : other ∈ K <;> simp [scalar, hother]
    have hsum : HasFDerivWithinAt
        (fun other => scalar first other + scalar second other)
        (derivative first point + derivative second point) K point :=
      (hfirst point hp).add (hsecond point hp)
    simpa only [hscalar, derivative_of_mem _ hp, ContinuousMap.add_apply, Prod.snd_add] using hsum
  smul_mem' := by
    intro coefficient jet hjet point hp
    have hscalar : scalar (coefficient • jet) = fun other => coefficient • scalar jet other := by
      funext other
      by_cases hother : other ∈ K <;> simp [scalar, hother]
    have hsmul : HasFDerivWithinAt
        (fun other => coefficient • scalar jet other)
        (coefficient • derivative jet point) K point :=
      (hjet point hp).const_smul coefficient
    simpa only [hscalar, derivative_of_mem _ hp, ContinuousMap.smul_apply, Prod.smul_snd] using hsmul

def closedSubmodule (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K) :
    ClosedSubmodule ℝ (Ambient K) where
  toSubmodule := submodule
  isClosed' := by
    change IsClosed {jet : Ambient K | compatible jet}
    letI : FirstCountableTopology (Ambient K) :=
      (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
        K (ℝ × (E →L[ℝ] ℝ))).isEmbedding.firstCountableTopology
    apply IsSeqClosed.isClosed
    intro sequence limit hsequence hlimit
    exact compatible_of_tendsto hconvex hclosure hsequence hlimit

abbrev Space (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K) : Type _ :=
  ↥(closedSubmodule hconvex hclosure)

instance instNormedAddCommGroupSpace
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K) :
    NormedAddCommGroup (Space hconvex hclosure) := by
  dsimp only [Space]
  exact ClosedSubmodule.normedAddCommGroup (𝕜 := ℝ) (E := Ambient K)
    (closedSubmodule hconvex hclosure)

instance (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K) :
    CompleteSpace (Space hconvex hclosure) := by
  exact (closedSubmodule hconvex hclosure).isClosed.isComplete.completeSpace_coe

theorem actual_fderivWithin {jet : Ambient K} (hjet : compatible jet)
    (hunique : UniqueDiffOn ℝ K) {point : E} (hp : point ∈ K) :
    fderivWithin ℝ (scalar jet) K point = derivative jet point :=
  (hjet point hp).fderivWithin (hunique point hp)

theorem scalar_contDiffOn_one {jet : Ambient K} (hjet : compatible jet)
    (hunique : UniqueDiffOn ℝ K) : ContDiffOn ℝ 1 (scalar jet) K := by
  apply (contDiffOn_succ_iff_fderivWithin (n := 0) hunique).mpr
  refine ⟨fun point hp => (hjet point hp).differentiableWithinAt, ?_, ?_⟩
  · norm_num
  · apply contDiffOn_zero.mpr
    exact (derivative_continuousOn jet).congr fun point hp => actual_fderivWithin hjet hunique hp

theorem eq_of_scalar_eqOn {first second : Ambient K}
    (hfirst : compatible first) (hsecond : compatible second)
    (hunique : UniqueDiffOn ℝ K) (hvalue : EqOn (scalar first) (scalar second) K) :
    first = second := by
  apply ContinuousMap.ext
  intro point
  apply Prod.ext
  · simpa only [scalar_of_mem _ point.property] using hvalue point.property
  · calc
      (first point).2 = fderivWithin ℝ (scalar first) K point :=
        by simpa only [derivative_of_mem _ point.property] using
          (actual_fderivWithin hfirst hunique point.property).symm
      _ = fderivWithin ℝ (scalar second) K point := fderivWithin_congr' hvalue point.property
      _ = (second point).2 := by
        simpa only [derivative_of_mem _ point.property] using actual_fderivWithin hsecond hunique point.property

theorem space_norm_le (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (hunique : UniqueDiffOn ℝ K) (jet : Space hconvex hclosure) (bound : ℝ) (hbound : 0 ≤ bound) :
    ‖jet‖ ≤ bound ↔ ∀ point ∈ K, |scalar (jet : Ambient K) point| ≤ bound ∧
      ‖fderivWithin ℝ (scalar (jet : Ambient K)) K point‖ ≤ bound := by
  have hnorm : ‖jet‖ = ‖(jet : Ambient K)‖ := rfl
  rw [hnorm]
  rw [ContinuousMap.norm_le _ hbound]
  constructor
  · intro h point hp
    rw [actual_fderivWithin jet.property hunique hp, scalar_of_mem _ hp, derivative_of_mem _ hp]
    simpa only [norm_prod_le_iff, Real.norm_eq_abs] using h ⟨point, hp⟩
  · intro h point
    have hpoint := h point point.property
    rw [actual_fderivWithin jet.property hunique point.property,
      scalar_of_mem _ point.property, derivative_of_mem _ point.property] at hpoint
    simpa only [norm_prod_le_iff, Real.norm_eq_abs] using hpoint

def ofFunction (function : E → ℝ) (hfunction : ContDiffOn ℝ 1 function K)
    (hunique : UniqueDiffOn ℝ K) : Ambient K :=
  ⟨fun point => (function point, fderivWithin ℝ function K point),
    hfunction.continuousOn.domRestrict.prodMk
      (hfunction.continuousOn_fderivWithin hunique (by norm_num)).domRestrict⟩

theorem ofFunction_compatible (function : E → ℝ) (hfunction : ContDiffOn ℝ 1 function K)
    (hunique : UniqueDiffOn ℝ K) : compatible (ofFunction function hfunction hunique) := by
  intro point hp
  have hderivative := (hfunction.differentiableOn_one point hp).hasFDerivWithinAt
  rw [derivative_of_mem _ hp]
  change HasFDerivWithinAt (scalar (ofFunction function hfunction hunique))
    (fderivWithin ℝ function K point) K point
  apply hderivative.congr'
  · intro other hother
    rw [scalar_of_mem _ hother]
    rfl
  · exact hp

def ofFunctionToSpace (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (function : E → ℝ) (hfunction : ContDiffOn ℝ 1 function K)
    (hunique : UniqueDiffOn ℝ K) : Space hconvex hclosure :=
  ⟨ofFunction function hfunction hunique, ofFunction_compatible function hfunction hunique⟩

theorem ofFunction_norm_le (function : E → ℝ) (hfunction : ContDiffOn ℝ 1 function K)
    (hunique : UniqueDiffOn ℝ K) (bound : ℝ) (hbound : 0 ≤ bound) :
    ‖ofFunction function hfunction hunique‖ ≤ bound ↔
      ∀ point ∈ K, |function point| ≤ bound ∧ ‖fderivWithin ℝ function K point‖ ≤ bound := by
  rw [ContinuousMap.norm_le _ hbound]
  constructor
  · intro h point hp
    have hpoint := h ⟨point, hp⟩
    change ‖(function point, fderivWithin ℝ function K point)‖ ≤ bound at hpoint
    simpa only [norm_prod_le_iff, Real.norm_eq_abs] using hpoint
  · intro h point
    change ‖(function point, fderivWithin ℝ function K point)‖ ≤ bound
    simpa only [norm_prod_le_iff, Real.norm_eq_abs] using h point point.property

end

end JSPPenrose.CompactC1Jet
