/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The graph construction and closure argument adapt Sobolev/Graph.lean from
EllipticPDE commit c47acceaf985f59e1cf3257ffea077a73ea99dae. The generating
functions here vanish near the distinguished Dirichlet set.
-/

module

public import EllipticPdes.Sobolev.Graph
public import Mathlib.Topology.MetricSpace.Bounded

/-!
A mixed boundary graph space on a bounded Euclidean domain. Ambient
smooth functions that vanish near the Dirichlet set generate a closed
subspace of W1,2. Their supports may meet the remaining boundary. Interior
compactly supported tests lie in this space when the Dirichlet set is
contained in the frontier. This file proves closedness and completeness.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace

namespace JSPPenrose.MixedBoundaryGraph

open EllipticPdes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def smoothAwayFrom (dirichlet : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {function | ContDiff ℝ ∞ function ∧ Disjoint (tsupport function) dirichlet}
  zero_mem' := ⟨contDiff_const, by simp⟩
  add_mem' := by
    intro first second hfirst hsecond
    refine ⟨hfirst.1.add hsecond.1, disjoint_left.mpr ?_⟩
    intro point hpoint hdirichlet
    rcases tsupport_add first second hpoint with hpoint | hpoint
    · exact disjoint_left.mp hfirst.2 hpoint hdirichlet
    · exact disjoint_left.mp hsecond.2 hpoint hdirichlet
  smul_mem' := by
    intro scalar function hfunction
    refine ⟨hfunction.1.const_smul scalar, disjoint_left.mpr ?_⟩
    intro point hpoint hdirichlet
    exact disjoint_left.mp hfunction.2
      (tsupport_smul_subset_right (fun _ => scalar) function hpoint) hdirichlet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smoothAwayFrom_eventually_zero {dirichlet : Set E} (function : smoothAwayFrom dirichlet)
    {point : E} (hpoint : point ∈ dirichlet) :
    (function : E → ℝ) =ᶠ[𝓝 point] 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hsupport
  exact disjoint_left.mp function.property.2 hsupport hpoint

variable {measure : Measure E} [measure.IsAddHaarMeasure]

theorem memLp_two_of_continuous_on_bounded
    (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    {function : E → ℝ} (hfunction : Continuous function) :
    MemLp function 2 (measure.restrict domain) := by
  let : IsFiniteMeasure (measure.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hbounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn hfunction.continuousOn
  exact MemLp.of_bound hfunction.aestronglyMeasurable.restrict bound
    ((ae_restrict_mem hopen.measurableSet).mono fun point hpoint => hbound point (subset_closure hpoint))

theorem memLp_gradient_of_smooth_on_bounded
    (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    {function : E → ℝ} (hfunction : ContDiff ℝ ∞ function) :
    MemLp (gradient function) 2 (measure.restrict domain) := by
  have hcontinuous : Continuous (gradient function) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hfunction.continuous_fderiv (by simp))
  let : IsFiniteMeasure (measure.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hbounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn hcontinuous.continuousOn
  exact MemLp.of_bound hcontinuous.aestronglyMeasurable.restrict bound
    ((ae_restrict_mem hopen.measurableSet).mono fun point hpoint => hbound point (subset_closure hpoint))

def valueClass (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (function : smoothAwayFrom dirichlet) : Lp ℝ 2 (measure.restrict domain) :=
  (memLp_two_of_continuous_on_bounded domain hopen hbounded
    (function := (function : E → ℝ)) function.property.1.continuous).toLp (function : E → ℝ)

def gradientClass (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (function : smoothAwayFrom dirichlet) : Lp E 2 (measure.restrict domain) :=
  (memLp_gradient_of_smooth_on_bounded domain hopen hbounded
    (function := (function : E → ℝ)) function.property.1).toLp (gradient (function : E → ℝ))

theorem valueClass_coeFn (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (function : smoothAwayFrom dirichlet) :
    valueClass (measure := measure) domain hopen hbounded dirichlet function =ᵐ[measure.restrict domain] function :=
  MemLp.coeFn_toLp _

theorem gradientClass_coeFn (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (function : smoothAwayFrom dirichlet) :
    gradientClass (measure := measure) domain hopen hbounded dirichlet function
      =ᵐ[measure.restrict domain] gradient (function : E → ℝ) :=
  MemLp.coeFn_toLp _

def smoothGraph (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) : smoothAwayFrom dirichlet →ₗ[ℝ] H1Graph measure domain where
  toFun function := H1Graph.mk
    (valueClass domain hopen hbounded dirichlet function)
    (gradientClass domain hopen hbounded dirichlet function)
  map_add' first second := by
    apply H1Graph.ext
    · simp only [H1Graph.fnL_add, H1Graph.fnL_mk]
      apply Lp.ext
      filter_upwards [valueClass_coeFn domain hopen hbounded dirichlet (first + second),
        valueClass_coeFn domain hopen hbounded dirichlet first,
        valueClass_coeFn domain hopen hbounded dirichlet second,
        Lp.coeFn_add (valueClass (measure := measure) domain hopen hbounded dirichlet first)
          (valueClass domain hopen hbounded dirichlet second)] with point hsum hfirst hsecond hadd
      change valueClass (measure := measure) domain hopen hbounded dirichlet (first + second) point = _
      rw [hsum, hadd, Pi.add_apply, hfirst, hsecond]
      rfl
    · have hgradient : gradient ((first + second : smoothAwayFrom dirichlet) : E → ℝ) =
          gradient (first : E → ℝ) + gradient (second : E → ℝ) := by
        funext point
        change (InnerProductSpace.toDual ℝ E).symm
            (fderiv ℝ ((first : E → ℝ) + (second : E → ℝ)) point) = _
        rw [fderiv_add (first.property.1.differentiable (by simp) point)
          (second.property.1.differentiable (by simp) point), map_add]
        rfl
      simp only [H1Graph.gradL_add, H1Graph.gradL_mk]
      apply Lp.ext
      filter_upwards [gradientClass_coeFn domain hopen hbounded dirichlet (first + second),
        gradientClass_coeFn domain hopen hbounded dirichlet first,
        gradientClass_coeFn domain hopen hbounded dirichlet second,
        Lp.coeFn_add (gradientClass (measure := measure) domain hopen hbounded dirichlet first)
          (gradientClass domain hopen hbounded dirichlet second)] with point hsum hfirst hsecond hadd
      change gradientClass (measure := measure) domain hopen hbounded dirichlet (first + second) point = _
      rw [hsum, hadd, Pi.add_apply, hfirst, hsecond, hgradient]
      rfl
  map_smul' scalar function := by
    apply H1Graph.ext
    · simp only [RingHom.id_apply, H1Graph.fnL_smul, H1Graph.fnL_mk]
      apply Lp.ext
      filter_upwards [valueClass_coeFn domain hopen hbounded dirichlet (scalar • function),
        valueClass_coeFn domain hopen hbounded dirichlet function,
        Lp.coeFn_smul scalar (valueClass (measure := measure) domain hopen hbounded dirichlet function)]
        with point hsmul hfunction hscaled
      change valueClass (measure := measure) domain hopen hbounded dirichlet (scalar • function) point = _
      rw [hsmul, hscaled, Pi.smul_apply, hfunction]
      rfl
    · have hgradient : gradient ((scalar • function : smoothAwayFrom dirichlet) : E → ℝ) =
          scalar • gradient (function : E → ℝ) := by
        funext point
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (scalar • (function : E → ℝ)) point) = _
        rw [fderiv_const_smul (function.property.1.differentiable (by simp) point) scalar, map_smul]
        rfl
      simp only [RingHom.id_apply, H1Graph.gradL_smul, H1Graph.gradL_mk]
      apply Lp.ext
      filter_upwards [gradientClass_coeFn domain hopen hbounded dirichlet (scalar • function),
        gradientClass_coeFn domain hopen hbounded dirichlet function,
        Lp.coeFn_smul scalar (gradientClass (measure := measure) domain hopen hbounded dirichlet function)]
        with point hsmul hfunction hscaled
      change gradientClass (measure := measure) domain hopen hbounded dirichlet (scalar • function) point = _
      rw [hsmul, hscaled, Pi.smul_apply, hfunction, hgradient]
      rfl

def space (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) : Submodule ℝ (H1Graph measure domain) :=
  (LinearMap.range (smoothGraph domain hopen hbounded dirichlet)).topologicalClosure

theorem isClosed_space (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) : IsClosed (space (measure := measure) domain hopen hbounded dirichlet :
      Set (H1Graph measure domain)) :=
  Submodule.isClosed_topologicalClosure _

instance completeSpace_space (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) : CompleteSpace (space (measure := measure) domain hopen hbounded dirichlet) := by
  unfold space
  infer_instance

theorem smoothGraph_mem_space (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (function : smoothAwayFrom dirichlet) :
    smoothGraph (measure := measure) domain hopen hbounded dirichlet function ∈
      space domain hopen hbounded dirichlet :=
  Submodule.le_topologicalClosure _ ⟨function, rfl⟩

theorem smoothGraph_mem_W12 (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (function : smoothAwayFrom dirichlet) :
    smoothGraph (measure := measure) domain hopen hbounded dirichlet function ∈ H1Graph.W12 measure domain := by
  apply (H1Graph.mem_W12_iff_hasWeakFDerivOn hopen _).mpr
  have hweak := hasWeakFDerivOn_fderiv (μ := measure) (Ω := ⟨domain, hopen⟩)
    ((function.property.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
  apply hweak.congr_ae (valueClass_coeFn domain hopen hbounded dirichlet function).symm
  filter_upwards [gradientClass_coeFn domain hopen hbounded dirichlet function] with point hpoint
  change fderiv ℝ (function : E → ℝ) point = innerSL ℝ
    (gradientClass (measure := measure) domain hopen hbounded dirichlet function point)
  rw [hpoint]
  ext vector
  change fderiv ℝ (function : E → ℝ) point vector = inner ℝ (gradient (function : E → ℝ) point) vector
  rw [real_inner_comm, EllipticPdes.inner_gradient_right]

theorem space_le_W12 (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) : space (measure := measure) domain hopen hbounded dirichlet ≤ H1Graph.W12 measure domain := by
  apply Submodule.topologicalClosure_minimal
  · rintro value ⟨function, rfl⟩
    exact smoothGraph_mem_W12 domain hopen hbounded dirichlet function
  · exact H1Graph.isClosed_W12

theorem mem_space_hasWeakFDerivOn
    (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) {value : H1Graph measure domain}
    (hvalue : value ∈ space (measure := measure) domain hopen hbounded dirichlet) :
    HasWeakFDerivOn ⟨domain, hopen⟩ (H1Graph.fnL value)
      (fun point => innerSL ℝ (H1Graph.gradL value point)) measure :=
  (H1Graph.mem_W12_iff_hasWeakFDerivOn hopen value).mp
    (space_le_W12 domain hopen hbounded dirichlet hvalue)

theorem exists_seq_smoothGraph_tendsto
    (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) {value : H1Graph measure domain}
    (hvalue : value ∈ space (measure := measure) domain hopen hbounded dirichlet) :
    ∃ sequence : ℕ → smoothAwayFrom dirichlet,
      Tendsto (fun index => smoothGraph (measure := measure) domain hopen hbounded dirichlet (sequence index))
        atTop (𝓝 value) := by
  have hclosure : value ∈ closure (LinearMap.range
      (smoothGraph (measure := measure) domain hopen hbounded dirichlet) : Set (H1Graph measure domain)) := by
    change value ∈ (LinearMap.range
      (smoothGraph (measure := measure) domain hopen hbounded dirichlet)).topologicalClosure at hvalue
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨sequence, hsequence, htendsto⟩ := mem_closure_iff_seq_limit.mp hclosure
  choose function hfunction using fun index =>
    (hsequence index : ∃ function, smoothGraph (measure := measure) domain hopen hbounded dirichlet function = sequence index)
  exact ⟨function, by simpa only [hfunction] using htendsto⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem interior_test_mem_smoothAwayFrom (domain : Set E) (hopen : IsOpen domain)
    (dirichlet : Set E) (hdirichlet : dirichlet ⊆ frontier domain)
    (test : testFunctions domain) : (test : E → ℝ) ∈ smoothAwayFrom dirichlet := by
  refine ⟨test.property.1, disjoint_left.mpr ?_⟩
  intro point hsupport hpoint
  have hinside : point ∈ domain := test.property.2.2 hsupport
  have hfrontier := hdirichlet hpoint
  rw [hopen.frontier_eq] at hfrontier
  exact hfrontier.2 hinside

theorem testGraph_mem_space (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (hdirichlet : dirichlet ⊆ frontier domain)
    (test : testFunctions domain) : H1Graph.testGraphₗ measure domain test ∈
      space (measure := measure) domain hopen hbounded dirichlet := by
  let generator : smoothAwayFrom dirichlet :=
    ⟨test, interior_test_mem_smoothAwayFrom domain hopen dirichlet hdirichlet test⟩
  have h := smoothGraph_mem_space (measure := measure) domain hopen hbounded dirichlet generator
  have hequal : smoothGraph (measure := measure) domain hopen hbounded dirichlet generator =
      H1Graph.testGraphₗ measure domain test := by
    apply H1Graph.ext
    · change valueClass (measure := measure) domain hopen hbounded dirichlet generator = _
      apply Lp.ext
      exact (valueClass_coeFn domain hopen hbounded dirichlet generator).trans
        (H1Graph.coeFn_fnL_testGraphₗ test).symm
    · change gradientClass (measure := measure) domain hopen hbounded dirichlet generator = _
      apply Lp.ext
      exact (gradientClass_coeFn domain hopen hbounded dirichlet generator).trans
        (H1Graph.coeFn_gradL_testGraphₗ test).symm
  rwa [hequal] at h

theorem H01_le_space (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (hdirichlet : dirichlet ⊆ frontier domain) :
    H1Graph.H01 measure domain ≤ space (measure := measure) domain hopen hbounded dirichlet :=
  H1Graph.H01_le_of_isClosed (isClosed_space domain hopen hbounded dirichlet)
    (testGraph_mem_space domain hopen hbounded dirichlet hdirichlet)

end JSPPenrose.MixedBoundaryGraph
