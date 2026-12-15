import JSPPenrose.ScalarPathWeakBoundary
import JSPPenrose.PreparedClosedHolderClassical

/-! Common boundary growth throughout the tensor homotopy for the unique classical first solutions on the prepared cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JSPPenrose.ChartComparison
open Filter Set MeasureTheory Manifold OuterAtlas FixedProfileJet ManifoldMixedGraph IntrinsicH1
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance pathFamilyGrowthMeas : MeasurableSpace M := borel M
local instance pathFamilyGrowthBorel : BorelSpace M := ⟨rfl⟩

theorem path_holder_first_family_growth (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ)
    (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ d : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ D ↔ 0 ≤ d x) ∧
      (∀ x, x ∈ frontier D ↔ d x = 0) ∧
      ∀ (n τ valueBound gradientBound : ℝ) (_hn : 4 ≤ n), 0 < τ → 0 ≤ gradientBound →
      ∃ A > (0 : ℝ), ∀ (s : ℝ) (Z F : M → ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D → CutChartGradientHolder D Z →
        (∀ x ∈ D, |Z x| ≤ valueBound) →
        (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D Z x) ≤ gradientBound) →
        Continuous F → (∀ p ∉ interior D, F p = 0) → ClassicalCapillaryFirstOn (ProfileHomotopy.dataAt data s) D Z F n 0 τ →
        ∀ x ∈ D, |F x| ≤ A * d x := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨hc,unique,inside,d,hd,sign,edge,collar⟩ := path_weak_boundary_growth
    seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨d,hd,sign,edge,?_⟩
  intro n τ valueBound gradientBound hn hτ hg
  obtain ⟨a,ha,k,hk,range⟩ := collar n τ valueBound gradientBound hn hτ hg
  refine ⟨a/k,div_pos ha hk,?_⟩
  intro s Z F hZ holder vals grads contF off eqF
  obtain ⟨_,_,_,solve⟩ := prepared_closed_holder_classical_first seed (ProfileHomotopy.dataAt data s)
    c b r₁ r₂ rate geometry R T hR hT largeR largeT
  obtain ⟨H,_,_,_,_,uniqueH,u,hrep,weak⟩ := solve Z hZ n τ hn hτ holder
  have same := uniqueH F contF off eqF
  subst H
  obtain ⟨Y,reg,agree,_⟩ := exists_C1_extension_on_prepared_two_end_cut seed data c b r₁ r₂ rate
    geometry R T hR hT largeR largeT Z hZ
  let z : C(M,ℝ) := ⟨Y,reg.continuous⟩
  have growth := range s Z hZ vals grads 0 le_rfl u z agree (fun v => by
    rw [zero_mul,add_zero]
    exact weak Y reg.continuous agree v)
  have rhs : Continuous (fun x => (a/k)*d x) := continuous_const.mul hd.continuous
  have mins : (fun x => min |F x| ((a/k)*d x)) =ᵐ[data.volume.restrict (interior D)] fun x => |F x| := by
    filter_upwards [hrep,ae_restrict_of_ae growth,ae_restrict_mem isOpen_interior.measurableSet]
      with x he hbound hi
    exact min_eq_left (he ▸ (hbound hi).2)
  intro x hx
  by_cases hi : x ∈ interior D
  · exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq mins isOpen_interior
      (contF.abs.min rhs).continuousOn contF.abs.continuousOn hi)
  · rw [off x hi,abs_zero]
    exact mul_nonneg (div_nonneg ha.le hk.le) ((sign x).mp hx)

end JSPPenrose.ChartComparison
