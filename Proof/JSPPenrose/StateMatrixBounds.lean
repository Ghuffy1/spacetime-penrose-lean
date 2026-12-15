import JSPPenrose.UniformMassGraph

/-! Uniform coercivity and Hölder estimates for smooth positive matrix families indexed by compact convex state sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem compact_state_ellipticity
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (coefficient : X → E →L[ℝ] E)
    (region : Set X) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hcontinuous : ContinuousOn coefficient region)
    (hpositive : ∀ point ∈ region, ∀ vector : E, vector ≠ 0 →
      0 < ⟪coefficient point vector, vector⟫) :
    ∃ c > (0:ℝ), ∀ p ∈ region, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪coefficient p v, v⟫ := by
  let quadratic : X × E → ℝ :=
    fun pair => ⟪coefficient pair.1 pair.2, pair.2⟫
  have hfirst : ContinuousOn (fun pair : X × E => coefficient pair.1)
      (region ×ˢ sphere (0 : E) 1) :=
    hcontinuous.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hquadratic : ContinuousOn quadratic (region ×ˢ sphere (0 : E) 1) :=
    (hfirst.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hnonemptyProduct : (region ×ˢ sphere (0 : E) 1).Nonempty :=
    hnonempty.prod (NormedSpace.sphere_nonempty.mpr (by norm_num))
  obtain ⟨minimum, hminimum, hminimal⟩ :=
    (hcompact.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
      hnonemptyProduct hquadratic
  have hminimumNorm : ‖minimum.2‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hminimum.2
  have hminimumNonzero : minimum.2 ≠ 0 := by
    intro hzero
    simp [hzero] at hminimumNorm
  have hconstant : 0 < quadratic minimum :=
    hpositive minimum.1 hminimum.1 minimum.2 hminimumNonzero
  refine ⟨quadratic minimum, hconstant, ?_⟩
  intro point hpoint vector
  by_cases hzero : vector = 0
  · simp [hzero]
  have hnorm : 0 < ‖vector‖ := norm_pos_iff.mpr hzero
  let unit : E := ‖vector‖⁻¹ • vector
  have hunit : unit ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hzero
  have hbound : quadratic minimum ≤ ⟪coefficient point unit, unit⟫ := by
    change quadratic minimum ≤ quadratic (point, unit)
    exact hminimal ⟨hpoint, hunit⟩
  have hvector : vector = ‖vector‖ • unit := by
    simp only [unit, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  calc
    quadratic minimum * ‖vector‖ ^ 2 ≤ ⟪coefficient point unit, unit⟫ * ‖vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = ⟪coefficient point (‖vector‖ • unit), ‖vector‖ • unit⟫ := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = ⟪coefficient point vector, vector⟫ := by rw [← hvector]


theorem compact_posdef_bounds {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} (hc : IsCompact D) (hn : D.Nonempty) (hv : Convex ℝ D)
    (P : X → CovariantTensor) (hs : ContDiffOn ℝ 1 P D)
    (pd : ∀ x ∈ D, (P x).PosDef)
    {V : Set SpatialPoint} (state : I → SpatialPoint → X) (inD : ∀ i, MapsTo (state i) V D)
    {K α : ℝ≥0} (holder : ∀ i, HolderOnWith K α (state i) V) :
    ∃ ell > (0:ℝ), ∃ M ≥ (0:ℝ), ∃ L : ℝ≥0,
      ∀ i, ChartMatrixBounds V (P ∘ state i) ell M L α := by
  let T : CovariantTensor →L[ℝ] (SpatialPoint →L[ℝ] SpatialPoint) :=
    ⟨(Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap,
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional⟩
  let A : X → SpatialPoint →L[ℝ] SpatialPoint := fun x => Elliptic.matrixCLM (P x)
  have hA : ContDiffOn ℝ 1 A D := T.contDiff.comp_contDiffOn hs
  obtain ⟨ell,he,coer⟩ := compact_state_ellipticity A D hc hn hA.continuousOn (by
    intro x hx v hv'
    rw [real_inner_comm]
    change 0 < inner ℝ v (Elliptic.matrixCLM (P x) v)
    rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
    apply (pd x hx).dotProduct_mulVec_pos
    intro zero
    apply hv'
    ext j
    exact congrFun zero j)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨L,lip⟩ := hA.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨ell,he,max 0 M,le_max_left _ _, L*K,?_⟩
  intro i
  refine ⟨?_,fun x hx => coer _ (inD i hx),fun x hx => (hM _ (inD i hx)).trans (le_max_right _ _),
    fun x hx => Matrix.isSymmetric_toEuclideanLin_iff.mpr (pd _ (inD i hx)).isHermitian,?_⟩
  · intro x hx j k
    obtain ⟨m,hm,b⟩ := flux_matrix_entries (A (state i x))
    have eq : m = P (state i x) := (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).injective hm
    rw [eq] at b
    exact (b j k).trans ((hM _ (inD i hx)).trans (le_max_right _ _))
  · intro x hx y hy
    apply (lip (inD i hx) (inD i hy)).trans
    rw [ENNReal.coe_mul,mul_assoc]
    exact mul_le_mul_right (holder i x hx y hy) _

end JSPPenrose.CompactFlatHessian
