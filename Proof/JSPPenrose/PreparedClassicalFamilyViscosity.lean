import JSPPenrose.PreparedClassicalFamilyGrowth

/-! One boundary growth estimate for constructed classical solutions of
every nonnegative viscosity and every admissible smooth prescription. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.ChartComparison
open Set MeasureTheory Manifold OuterAtlas FixedProfileJet ManifoldMixedGraph IntrinsicH1 Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance familyViscosityMeas : MeasurableSpace M := borel M
local instance familyViscosityBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_classical_family_boundary_all_viscosities (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ d : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ frontier D ↔ d x = 0) ∧
      ∀ (n τ V G : ℝ), 4 ≤ n → 0 < τ → 0 ≤ G → ∃ A > (0 : ℝ),
      ∀ (Z : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z → (∀ x ∈ D, |Z x| ≤ V) →
        (∀ x ∈ D, data.tangentNorm x (data.gradient Z x) ≤ G) →
        ∀ ν ≥ (0 : ℝ), ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) ∧
          ClassicalCapillaryFirstOn data D Z F n ν τ ∧ (∀ x ∉ interior D, F x = 0) ∧
          ∀ x, |F x| ≤ A * |d x| := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨hc,unique,inside,d,hd,_,edge,collar⟩ := prepared_first_family_weak_boundary_estimate
    seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  obtain ⟨_,_,_,positive⟩ := prepared_smooth_first_physical_gradient seed data c b r₁ r₂ rate geometry R T
    hR hT largeR largeT
  obtain ⟨_,zero⟩ := prepared_zero_viscosity_classical_first seed data c b r₁ r₂ rate geometry R T
    hR hT largeR largeT
  refine ⟨d,hd,edge,?_⟩
  intro n τ V G hn hτ hG
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨a,ha,k,hk,bound⟩ := collar n τ V G hn hτ hG
  have Apos := div_pos ha hk
  refine ⟨a/k,Apos,?_⟩
  intro Z hZ vals slopes ν hν
  have one : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z := hZ.of_le (by simp)
  have within (x : M) (hx : x ∈ D) : data.tangentNorm x (data.gradientWithin D Z x) ≤ G := by
    rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (unique x hx)
      (one.contMDiffAt.mdifferentiableAt (by norm_num))]
    exact slopes x hx
  let z : C(M,ℝ) := ⟨Z,hZ.continuous⟩
  have construct : ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ,
      (∀ v : IntrinsicH1 data (interior D) hc, profileFluxFunctional data hc n npos Z hZ.continuous u v +
        ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
        inner ℝ (profileSourceWithin data hc D unique inside n npos Z one.contMDiffOn u) (valueMap data hc v)) ∧
      F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧ Continuous F ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) ∧ ClassicalCapillaryFirstOn data D Z F n ν τ ∧
      (∀ x ∉ interior D, F x = 0) := by
    rcases eq_or_lt_of_le hν with e | pos
    · subst ν
      obtain ⟨_,_,u,F,weak,rep,cont,reg,eq,off,_⟩ := zero Z hZ n τ hn hτ
      refine ⟨u,F,?_,rep,cont,reg,eq,off⟩
      intro v
      rw [profileSourceWithin_eq_profileSource data hc D unique inside n npos Z one.contMDiffOn hZ]
      simpa only [zero_mul,add_zero] using weak v
    · obtain ⟨_,_,sol⟩ := positive Z hZ n τ hn hτ
      obtain ⟨u,F,weak,rep,cont,reg,eq,off,_⟩ := sol ν pos
      exact ⟨u,F,weak,rep,cont,reg,eq,off⟩
  obtain ⟨u,F,weak,rep,cont,reg,eq,off⟩ := construct
  have growth := bound Z one.contMDiffOn vals within ν hν u z (fun _ _ => rfl)
    (by simpa only [z,ContinuousMap.coe_mk] using weak)
  have rhs : Continuous (fun x => (a/k)*d x) := continuous_const.mul hd.continuous
  have mins : (fun x => min |F x| ((a/k)*d x)) =ᵐ[data.volume.restrict (interior D)] fun x => |F x| := by
    filter_upwards [rep,ae_restrict_of_ae growth,ae_restrict_mem isOpen_interior.measurableSet]
      with x he hbound hi
    exact min_eq_left (he ▸ (hbound hi).2)
  refine ⟨F,cont,reg,eq,off,?_⟩
  intro x
  by_cases hi : x ∈ interior D
  · have le := min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq mins isOpen_interior
      (cont.abs.min rhs).continuousOn cont.abs.continuousOn hi)
    exact le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) Apos.le)
  · rw [off x hi,abs_zero]
    exact mul_nonneg Apos.le (abs_nonneg _)

end JSPPenrose.ChartComparison
