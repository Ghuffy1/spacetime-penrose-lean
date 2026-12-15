import JSPPenrose.PreparedZeroCapillaryClassical
import JSPPenrose.ProfileLocalComparison

/-! Comparison for the scalar capillary equation on a compact cut and uniqueness
of the zero-viscosity solution with continuous zero Dirichlet values. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JSPPenrose.ChartComparison

open Filter Set Manifold CoupledWarp FixedProfileJet OuterAtlas ManifoldMixedGraph
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem classical_capillary_first_comparison (data : SmoothInitialData M)
    {D : Set M} (compact : IsCompact D) (intr : ∀ p ∈ interior D, (𝓡∂ 3).IsInteriorPoint p)
    {Z F H : M → ℝ} {n ν τ : ℝ} (hn : 0 < n) (hν : 0 ≤ ν) (hτ : 0 < τ)
    (contF : ContinuousOn F D) (contH : ContinuousOn H D)
    (edge : ∀ p ∈ D, p ∉ interior D → F p ≤ H p)
    (eqF : ClassicalCapillaryFirstOn data D Z F n ν τ)
    (eqH : ClassicalCapillaryFirstOn data D Z H n ν τ) :
    ∀ p ∈ D, F p ≤ H p := by
  intro p hp
  by_contra wrong
  let diff := fun q => F q - H q
  obtain ⟨m, hm, hmax⟩ := compact.exists_isMaxOn ⟨p,hp⟩ (contF.sub contH)
  have pos : 0 < diff m := (sub_pos.mpr (lt_of_not_ge wrong)).trans_le
    (isMaxOn_iff.mp hmax p hp)
  have interiorM : m ∈ interior D := by
    by_contra outside
    exact (not_le_of_gt pos) (sub_nonpos.mpr (edge m hm outside))
  have localMax : IsLocalMax diff m := hmax.isLocalMax
    (mem_of_superset (isOpen_interior.mem_nhds interiorM) interior_subset)
  let chart := interiorSmoothCoordinateChart m
  let x := chart.chart m
  have hs : m ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source (intr m interiorM)
  have hx : x ∈ chart.chart.target := chart.chart.map_source hs
  have inverse : chart.chart.symm x = m := chart.chart.left_inv hs
  obtain ⟨a,ha⟩ := eqF chart
  obtain ⟨b,hb⟩ := eqH chart
  have inCut : chart.chart.symm x ∈ interior D := inverse ▸ interiorM
  obtain ⟨regF,heightF,pdeF⟩ := ha x hx inCut
  obtain ⟨regH,heightH,pdeH⟩ := hb x hx inCut
  have chartMaximum : IsLocalMax (fun y => (F ∘ chart.chart.symm) y - (H ∘ chart.chart.symm) y) x := by
    have mapped : IsLocalMax diff (chart.chart.symm x) := inverse ▸ localMax
    exact mapped.comp_continuous (chart.inverse_smooth.contMDiffAt
      (chart.chart.open_target.mem_nhds hx)).continuousAt
  have bound := profile_equations_at_local_maximum (chart.metricInCoordinates data)
    (chart.tensorInCoordinates data) (Z ∘ chart.chart.symm) (F ∘ chart.chart.symm)
    (H ∘ chart.chart.symm) a b x regF regH (chart.metricInCoordinates_posDef data hx)
    n hn ν τ hν hτ heightF heightH pdeF pdeH chartMaximum
  have hmLe : F m ≤ H m := by simpa only [Function.comp_apply,inverse] using bound
  exact (not_le_of_gt pos) (sub_nonpos.mpr hmLe)

theorem prepared_zero_viscosity_unique_classical_first (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ)
    (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T)
    (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z) (n τ : ℝ) (hn : 4 ≤ n) (hτ : 0 < τ) :
    let D := twoEndTruncation c b R T
    ∃! F : M → ℝ, Continuous F ∧ (∀ p ∉ interior D, F p = 0) ∧
      ClassicalCapillaryFirstOn data D Z F n 0 τ := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  obtain ⟨_,solve⟩ := prepared_zero_viscosity_classical_first seed data c b r₁ r₂ rate
    geometry R T hR hT largeR largeT
  obtain ⟨_,_,_,F,_,_,contF,_,eqF,zeroF,_⟩ := solve Z hZ n τ hn hτ
  refine ⟨F,⟨contF,zeroF,eqF⟩,?_⟩
  rintro H ⟨contH,zeroH,eqH⟩
  have intr (p : M) (_ : p ∈ interior D) := geometry.interior p
  have npos : 0 < n := by linarith only [hn]
  have leH := classical_capillary_first_comparison data compact intr npos le_rfl hτ
    contF.continuousOn contH.continuousOn
    (fun p _ hp => by rw [zeroF p hp,zeroH p hp]) eqF eqH
  have leF := classical_capillary_first_comparison data compact intr npos le_rfl hτ
    contH.continuousOn contF.continuousOn
    (fun p _ hp => by rw [zeroH p hp,zeroF p hp]) eqH eqF
  funext p
  by_cases inside : p ∈ interior D
  · exact le_antisymm (leF p (interior_subset inside)) (leH p (interior_subset inside))
  · rw [zeroH p inside,zeroF p inside]

end JSPPenrose.ChartComparison
