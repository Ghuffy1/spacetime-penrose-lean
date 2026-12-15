import CutLogLoad
import CutCollarComparison
import CutEnergyRepresentative

/-! Linear boundary growth of the actual weak solutions of the first
viscous equation, uniformly as positive viscosity tends to zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace JSPPenrose.FixedProfileJet
open Set Filter MeasureTheory Manifold OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance weakLogMeas : MeasurableSpace M := borel M
local instance weakLogBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_first_weak_boundary_estimate (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D, ∃ d : M → ℝ,
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ D ↔ 0 ≤ d x) ∧
    (∀ x, x ∈ frontier D ↔ d x = 0) ∧
    ∀ (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
      ∃ a > (0:ℝ), ∃ k > (0:ℝ), ∀ ν > (0:ℝ), ∀ u : IntrinsicH1 data (interior D) hc,
        ∀ z : C(M,ℝ), EqOn z Z D → (∀ v : IntrinsicH1 data (interior D) hc,
          profileFluxFunctional data hc n (by linarith only [hn]) z z.continuous u v +
            ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
            inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z hZ u) (valueMap data hc v)) →
        ∀ᵐ x ∂data.volume, x ∈ interior D →
          |valueMap data hc u x| ≤ Real.log (1+a*d x)/k ∧ |valueMap data hc u x| ≤ (a/k)*d x := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  letI : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  letI : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  obtain ⟨hc,d,hd,sign,edge,barriers⟩ := prepared_first_log_supersolution seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have unique := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  have inside : closure (interior D) ⊆ D := closure_minimal interior_subset compact.isClosed
  refine ⟨hc,unique,inside,d,hd,sign,edge,?_⟩
  intro Z hZ n τ hn hτ
  have hn' : 0 < n := by linarith
  obtain ⟨C,hC,sourceBound⟩ := exists_profileSourceWithin_ae_bound data hc D unique inside n hn' Z hZ
  obtain ⟨η,hη,a,ha,k,hk,W,values,away,div,parts⟩ :=
    barriers Z hZ n C (C/τ) hn hC (div_nonneg hC hτ.le)
  let g := fun x => Real.log (1+a*d x)/k
  let J := valueMap data hc
  have nonneg (x : M) (hx : x ∈ D) : 0 ≤ g x := by
    apply div_nonneg _ hk.le
    exact Real.log_nonneg (by have := (sign x).mp hx; nlinarith only [mul_nonneg ha.le this])
  refine ⟨a,ha,k,hk,?_⟩
  intro ν hν u z hz eqU
  let f := profileSourceWithin data hc D unique inside n hn' Z hZ u
  have ub := profile_weak_abs_value_le data hc n hn' z z.continuous ν τ C hν.le hτ hC u
    f (sourceBound u) eqU
  obtain ⟨r,load,eqW⟩ := cut_logarithmic_weak_load data geometry.interior D compact unique hc d Z z hd
    (fun x hx => (sign x).mp hx) hZ z.continuous hz n a k ν τ hn' ha hk W values (parts z z.continuous)
  let S := {x | x ∈ interior D ∧ d x ≤ η}
  have order : ∀ᵐ x ∂data.volume, x ∈ S → |f x| ≤ r x := by
    filter_upwards [sourceBound u,load] with x hf hr hs
    have hdv := div x hs.1 hs.2 ν hν.le
    rw [hr hs.1]
    exact hf.trans (by have := mul_nonneg hτ.le (nonneg x (interior_subset hs.1)); linarith)
  have far : ∀ᵐ x ∂data.volume, x ∉ S → |J u x| ≤ J W x := by
    filter_upwards [ub,values,valueMap_zero_off_open_domain data isOpen_interior hc u] with x hu hw outside hs
    by_cases hx : x ∈ interior D
    · rw [hw,indicator_of_mem hx]
      exact hu.trans (away x (interior_subset hx) (le_of_lt (not_le.mp (fun h => hs ⟨hx,h⟩))))
    · change |valueMap data hc u x| ≤ valueMap data hc W x
      rw [outside hx,abs_zero,hw,indicator_of_notMem hx]
  have upper := cut_collar_comparison data hc n hn' z z.continuous ν τ hν.le hτ u W S f r
    (fun w => eqU w) eqW
    (order.mono fun x h hs => (le_abs_self _).trans (h hs))
    (far.mono fun x h hs => (le_abs_self _).trans (h hs))
  have negValues : (J (-u) : M → ℝ) =ᵐ[data.volume] (fun x => -J u x) := by
    rw [map_neg]
    exact Lp.coeFn_neg (J u)
  have lower := cut_collar_comparison data hc n hn' z z.continuous ν τ hν.le hτ (-u) W S (-f) r
    (fun w => by
      have eq := eqU (w : IntrinsicH1 data (interior D) hc)
      simp only [profileFluxFunctional_neg,neg_apply,map_neg,inner_neg_left]
      change -profileFluxFunctional data hc n hn' z z.continuous u w +
        ν*(-dirichletForm data hc u w) + τ*(-inner ℝ (J u) (J w)) = -inner ℝ f (J w)
      change _ = inner ℝ f (J w) at eq
      linarith only [eq])
    eqW (by
      filter_upwards [Lp.coeFn_neg f,order] with x h ho hs
      rw [h]
      exact (neg_le_abs _).trans (ho hs))
    (by
      filter_upwards [negValues,far] with x h ho hs
      rw [h]
      exact (neg_le_abs _).trans (ho hs))
  filter_upwards [upper,lower,negValues,values] with x hi lo eq hw hx
  change J u x ≤ J W x at hi
  change J (-u) x ≤ J W x at lo
  rw [eq] at lo
  have bound : |J u x| ≤ J W x := abs_le.mpr ⟨neg_le.mp lo,hi⟩
  rw [hw,indicator_of_mem hx] at bound
  refine ⟨bound,bound.trans ?_⟩
  have arg : 0 < 1+a*d x := by have := (sign x).mp (interior_subset hx); positivity
  have log := Real.log_le_sub_one_of_pos arg
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hk).mpr
  linarith

theorem prepared_first_weak_boundary_growth (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D, ∃ d : M → ℝ,
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ D ↔ 0 ≤ d x) ∧
    (∀ x, x ∈ frontier D ↔ d x = 0) ∧
    ∀ (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
      ∃ a > (0:ℝ), ∃ k > (0:ℝ), ∀ ν > (0:ℝ), ∃ u : IntrinsicH1 data (interior D) hc,
        (∀ᵐ x ∂data.volume, x ∈ interior D →
          |valueMap data hc u x| ≤ Real.log (1+a*d x)/k ∧ |valueMap data hc u x| ≤ (a/k)*d x) ∧
        ∀ z : C(M,ℝ), EqOn z Z D → ∀ v : IntrinsicH1 data (interior D) hc,
          profileFluxFunctional data hc n (by linarith only [hn]) z z.continuous u v +
            ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
            inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z hZ u) (valueMap data hc v) := by
  intro D
  obtain ⟨hc,unique,inside,d,hd,sign,edge,estimate⟩ := prepared_first_weak_boundary_estimate
    seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  obtain ⟨_,_,_,solve⟩ := prepared_two_end_first_viscous_solve seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,unique,inside,d,hd,sign,edge,?_⟩
  intro Z hZ n τ hn hτ
  obtain ⟨a,ha,k,hk,bound⟩ := estimate Z hZ n τ hn hτ
  obtain ⟨⟨z,hz⟩,_,_,solutions⟩ := solve n (by linarith) Z hZ
  refine ⟨a,ha,k,hk,?_⟩
  intro ν hν
  obtain ⟨u,_,eq⟩ := solutions ν τ hν hτ
  exact ⟨u,bound ν hν u z hz (eq z hz),eq⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.prepared_first_weak_boundary_estimate
#print axioms JSPPenrose.FixedProfileJet.prepared_first_weak_boundary_growth
