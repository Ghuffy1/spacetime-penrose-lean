import FirstCutDefiningTest

/-! The logarithmic function of the defining distance is an admissible test
in the physical Dirichlet energy space, with the exact interior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter MeasureTheory Manifold OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance logTestMeas : MeasurableSpace M := borel M
local instance logTestBorel : BorelSpace M := ⟨rfl⟩

private theorem smooth_logarithmic_extension (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ x, 0 < φ x ↔ 0 < x) ∧ (∀ x, 0 ≤ x → φ x = Real.log (1+a*x)/k) ∧
      ∀ x, 0 < x → deriv φ x = a/(k*(1+a*x)) := by
  let χ := fun x : ℝ => Real.smoothTransition (1+2*a*x)
  let φ := fun x : ℝ => χ x * Real.log (1+a*x) / k
  have chi : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have raw : ContDiff ℝ ∞ (fun x : ℝ => 1+a*x) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have smooth : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases singular : 1+a*x = 0
    · have near : ∀ᶠ y in 𝓝 x, 1+2*a*y < 0 := by
        apply ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt (x := x)).eventually_lt continuousAt_const
        change 1+2*a*x < 0
        linarith
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [near] with y hy
      simp [φ,χ,Real.smoothTransition.zero_of_nonpos hy.le]
    · exact (chi.contDiffAt.mul (raw.contDiffAt.log singular)).div_const k
  have formula (x) (hx : 0 ≤ x) : φ x = Real.log (1+a*x)/k := by
    have one : 1 ≤ 1+2*a*x := by linarith [mul_nonneg ha.le hx]
    simp [φ,χ,Real.smoothTransition.one_of_one_le one]
  have pos (x) : 0 < φ x ↔ 0 < x := by
    constructor
    · contrapose!
      intro hx
      by_cases h : 1+2*a*x ≤ 0
      · simp [φ,χ,Real.smoothTransition.zero_of_nonpos h]
      · have arg : 0 ≤ 1+a*x := by linarith [lt_of_not_ge h]
        have le1 : 1+a*x ≤ 1 := by linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hx]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (Real.log_nonpos arg le1)) hk.le
    · intro hx
      rw [formula _ hx.le]
      exact div_pos (Real.log_pos (by linarith [mul_pos ha hx])) hk
  refine ⟨φ,smooth,pos,formula,?_⟩
  intro x hx
  have germ : φ =ᶠ[𝓝 x] (fun y : ℝ => Real.log (1+a*y)/k) :=
    (lt_mem_nhds hx).mono fun y hy => formula y hy.le
  have d := ((((hasDerivAt_id x).const_mul a).const_add 1).log (by positivity : 1+a*x ≠ 0)).div_const k
  simp only [id_eq, mul_one] at d
  rw [germ.deriv_eq, d.deriv]
  field_simp
  <;> ring

theorem prepared_first_log_test (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ d : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ q, q ∈ D ↔ 0 ≤ d q) ∧
      (∀ q, q ∈ frontier D ↔ d q = 0) ∧ (∀ q ∈ frontier D, mvfderiv (I := 𝓡∂ 3) d q ≠ 0) ∧
      ∀ a k : ℝ, 0 < a → 0 < k → ∃ u : IntrinsicH1 data (interior D) hc,
        ((valueMap data hc u : M → ℝ) =ᵐ[data.volume] (interior D).indicator (fun q => Real.log (1+a*d q)/k)) ∧
        ((gradientMagnitude data hc u : M → ℝ) =ᵐ[data.volume] (interior D).indicator
          (fun q => a/(k*(1+a*d q))*data.tangentNorm q (data.gradient d q))) ∧
        ∃ gen : ℕ → EnergyGenerator data (interior D) hc, Tendsto (fun i => (gen i : IntrinsicH1 data (interior D) hc)) atTop (𝓝 u) ∧
          ∀ P : Set M, IsCompact P → P ⊆ interior D → ∀ᶠ i in atTop, ∀ q ∈ P, data.gradient (EnergyGenerator.toSmooth data hc (gen i)) q =
            (a/(k*(1+a*d q))) • data.gradient d q := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  have core := geom.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  obtain ⟨d, hd, sign, boundary, positive, reg⟩ := two_end_defining_function c b R T hR hT geom.disjoint compact core
  have hc := compact.of_isClosed_subset isClosed_closure (closure_minimal interior_subset compact.isClosed)
  refine ⟨hc, d, hd, sign, boundary, reg, ?_⟩
  have interiorPos (q) : q ∈ interior D ↔ 0 < d q := by
    refine ⟨positive q, fun h => ?_⟩
    exact (mem_interior_iff_notMem_frontier ((sign q).mpr h.le)).mpr fun edge => h.ne' ((boundary q).mp edge)
  intro a k ha hk
  obtain ⟨φ, smooth, pos, formula, derivative⟩ := smooth_logarithmic_extension a k ha hk
  let f := φ ∘ d
  obtain ⟨u, hu, slope, gen, limit, approx⟩ := defining_positive_dirichlet_test data (interior D) hc f
    (smooth.comp_contMDiff hd) (fun q => (interiorPos q).trans (pos _).symm)
  have derivativeOn (q) (hq : q ∈ interior D) : data.gradient f q = (a/(k*(1+a*d q))) • data.gradient d q := by
    rw [show f = φ ∘ d from rfl, data.gradient_scalar_composition d φ ((hd q).mdifferentiableAt (by simp))
      (smooth.differentiable (by simp) _), derivative _ ((interiorPos q).mp hq)]
  refine ⟨u, hu.trans ?_, slope.trans ?_, gen, limit, ?_⟩
  · apply ae_of_all
    intro q
    change max (φ (d q)) 0 = _
    by_cases hq : q ∈ interior D
    · have pd := (interiorPos q).mp hq
      rw [indicator_of_mem hq, max_eq_left ((pos _).mpr pd).le]
      exact formula _ pd.le
    · rw [indicator_of_notMem hq, max_eq_right (le_of_not_gt (fun h => hq ((interiorPos q).mpr ((pos _).mp h))))]
  · apply ae_of_all
    intro q
    change (if 0 < φ (d q) then data.tangentNorm q (data.gradient f q) else 0) = _
    by_cases hq : q ∈ interior D
    · have pd := (interiorPos q).mp hq
      rw [indicator_of_mem hq, if_pos ((pos _).mpr pd), derivativeOn q hq, data.tangentNorm_smul,
        abs_of_pos (div_pos ha (mul_pos hk (by positivity)))]
    · rw [indicator_of_notMem hq, if_neg (fun h => hq ((interiorPos q).mpr ((pos _).mp h)))]
  · intro P hP sub
    exact (approx P hP sub).mono fun i hi q hq => (hi q hq).trans (derivativeOn q (sub hq))

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.defining_positive_dirichlet_test
#print axioms JSPPenrose.FixedProfileJet.prepared_first_log_test
