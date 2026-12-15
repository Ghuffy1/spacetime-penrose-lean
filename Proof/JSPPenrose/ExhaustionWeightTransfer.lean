import JSPPenrose.ExhaustionChartIntegrability

/-! Any continuous function with decay faster than inverse cubic in both end charts is integrable for the intrinsic volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem

local instance ExhaustionWeightTransferMeas : MeasurableSpace M := borel M
local instance ExhaustionWeightTransferBorel : BorelSpace M := ⟨rfl⟩


theorem tail_integrable (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (f : M → ℝ) (hf : Continuous f)
    {q : ℝ} (hq : 3 < q)
    (bd : ∃ r : ℝ, ∀ y : SpatialPoint, r < ‖y‖ → |f (e.chart.symm y)| ≤ ‖y‖^(-q)) :
    ∃ R : ℝ, IntegrableOn f (chartOuterTail e R) data.volume := by
  obtain ⟨r,hr⟩ := bd
  obtain ⟨K,hK,out⟩ := mem_cocompact.mp ((P.end_conditions e he).1.and
    (P.end_normalization e he (by norm_num : (0:ℝ)<1)))
  obtain ⟨s,_,hs⟩ := hK.isBounded.exists_pos_norm_le
  let R := max 1 (max r s)
  let V := {y : SpatialPoint | R < ‖y‖}
  have ho : IsOpen V := isOpen_lt continuous_const continuous_norm
  have reg : ∀ y ∈ V, y ∈ e.chart.target ∧ e.volumeDensity data y ≤ 2 := by
    intro y hy
    obtain ⟨ht,_,_,_,hd⟩ := out (show y ∉ K from fun h =>
      (hs y h).not_gt (lt_of_le_of_lt (le_max_of_le_right (le_max_right r s)) hy))
    exact ⟨ht,hd⟩
  have ht : V ⊆ e.chart.target := fun _ hy => (reg _ hy).1
  have eq : chartOuterTail e R = e.chart.symm '' V := by
    ext p
    constructor
    · intro h
      exact ⟨e.chart p,h.2,e.chart.left_inv h.1⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨e.chart.map_target (ht hy),?_⟩
    simpa only [V,mem_ofPred_eq,e.chart.right_inv (ht hy)] using hy
  have cont : ContinuousOn (f ∘ e.chart.symm) V := hf.comp_continuousOn
    (e.chart.continuousOn_symm.mono ht)
  refine ⟨R,?_⟩
  rw [eq,chart_integrability e data (fun p _ => P.geom.interior p) V ho ht f cont]
  apply integrableOn_of_power_decay (le_max_left _ _) hq (by norm_num : (0:ℝ) ≤ 2)
  · exact (((e.volumeDensity_continuousOn data).mono ht).mul cont).aestronglyMeasurable ho.measurableSet
  intro y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (e.volumeDensity_nonneg data y)]
  exact mul_le_mul (reg y hy).2 (hr y ((le_max_of_le_right (le_max_left r s)).trans_lt hy))
    (abs_nonneg _) (by norm_num)

theorem integrable_two_ends (f : M → ℝ) (hf : Continuous f) {q : ℝ} (hq : 3 < q)
    (bd : ∀ e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)),
      ∃ r : ℝ, ∀ y : SpatialPoint, r < ‖y‖ → |f (e.chart.symm y)| ≤ ‖y‖^(-q)) :
    Integrable f data.volume := by
  obtain ⟨r,hr⟩ := P.tail_integrable P.c (by simp) f hf hq (bd _ (by simp))
  obtain ⟨s,hs⟩ := P.tail_integrable P.b (by simp) f hf hq (bd _ (by simp))
  let D := chartOuterTail P.c r ∪ chartOuterTail P.b s
  have hc : IsCompact Dᶜ := isCompact_twoEndTruncation_of_one_cut P.c P.b P.geom.initial
    P.geom.first_exterior P.geom.second_exterior
  have hi : IntegrableOn f D data.volume := hr.union hs
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  have hall := hi.union (hf.continuousOn.integrableOn_compact hc)
  rwa [union_compl_self,integrableOn_univ] at hall

end JSPPenrose.FixedProfileJet.ExhaustionData
