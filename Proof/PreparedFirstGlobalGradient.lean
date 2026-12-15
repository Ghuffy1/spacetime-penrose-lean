import CutFirstGlobalModulus

/-! Uniform gradient control for the prescribed first equation at positive
viscosity, across every coordinate edge and up to both physical spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold MeasureTheory CoupledWarp FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold NNReal Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance preparedMeas : MeasurableSpace M := borel M
local instance preparedBorel : BorelSpace M := ⟨rfl⟩

private theorem lipschitz_of_modulus {K : Set SpatialPoint} {f : SpatialPoint → ℝ} {B k : ℝ}
    (hB : 0 < B) (hk : 0 < k)
    (modulus : ∀ x ∈ K, ∀ y ∈ K, f x-f y ≤ Real.log (1+B*dist x y)/k) :
    LipschitzOnWith (Real.toNNReal (B/k)) f K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have upper := modulus x hx y hy
  have lower := modulus y hy x hx
  rw [dist_comm y x] at lower
  have absolute := abs_le.mpr (show -(Real.log (1+B*dist x y)/k) ≤ f x-f y ∧
      f x-f y ≤ Real.log (1+B*dist x y)/k from ⟨by linarith only [lower],upper⟩)
  have logBound : Real.log (1+B*dist x y) ≤ B*dist x y := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+B*dist x y)]
  rw [Real.dist_eq, Real.coe_toNNReal _ (div_nonneg hB.le hk.le)]
  exact absolute.trans ((div_le_div_of_nonneg_right logBound hk.le).trans_eq (by ring))

private theorem interior_inner_point (e : SmoothCoordinateChart M) (D : Set M) {r : ℝ}
    (hr : r ∈ Ioo (1/2 : ℝ) 1) (target : closedBall 0 1 ⊆ e.chart.target)
    {p : M} (pd : p ∈ interior D) (core : p ∈ innerPatch e) :
    expanded e p ∈ interior (expandedCut e D r) := by
  have norm : ‖e.chart p‖ < 1/2 := mem_ball_zero_iff.mp (show e.chart p ∈ ball 0 (1/2:ℝ) from core.2)
  have back := e.chart.left_inv core.1
  have raw : e.chart p ∈ rawCut e D r :=
    ⟨mem_closedBall_zero_iff.mpr (norm.trans hr.1).le,by change e.chart.symm (e.chart p) ∈ D; rw [back]; exact interior_subset pd⟩
  by_contra edge
  have eq := raw_sphere_of_artificial_edge e D hr.2 target raw edge
    (by rw [back]; exact fun h => h.2 pd)
  linarith only [norm,hr.1,eq]

theorem prepared_first_uniform_viscous_lipschitz (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z) (n τ C : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ C →
    ∃ (indices : Finset D) (charts : indices → SmoothCoordinateChart M), ∃ r ∈ Ioo (1/2:ℝ) 1,
    (∀ i, (charts i).chart.target = univ) ∧ (∀ p ∈ D, ∃ i, p ∈ innerPatch (charts i)) ∧
    ∃ L : ℝ≥0, ∀ ν > (0:ℝ),
      ∀ u : IntrinsicH1 data (interior D) hc, ∀ z : C(M,ℝ), EqOn z Z D →
      (∀ v : IntrinsicH1 data (interior D) hc,
        profileFluxFunctional data hc n (by linarith only [hn]) z z.continuous u v + ν*dirichletForm data hc u v +
          τ*inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z hZ.contMDiffOn u) (valueMap data hc v)) →
      ∀ F : M → ℝ, ContinuousOn F D → (F =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ)) →
      ClassicalFirstOn data D Z F n ν C →
      (∀ p ∈ frontier D, F p = 0) ∧
      (∀ i, LipschitzOnWith L (F ∘ fromExpanded (charts i)) (expandedCut (charts i) D r)) ∧
      ∀ p ∈ interior D, ∃ i, p ∈ innerPatch (charts i) ∧
        ‖fderiv ℝ (F ∘ fromExpanded (charts i)) (expanded (charts i) p)‖ ≤ L := by
  classical
  intro D
  obtain ⟨hc,unique,inside,boundary⟩ := prepared_first_weak_chart_contact seed data c b r₁ r₂ rate geometry R T
    hR hT largeR largeT
  refine ⟨hc,unique,inside,?_⟩
  intro Z hZ n τ C hn hτ hC
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  obtain ⟨indices,e,target,cover,r,hr,S,regions,k,hk,δ,hδ,all⟩ := cut_first_global_modulus
    data D compact (fun p _ => geometry.interior p) Z hZ n C hn hC
  let chart (i : indices) := expandedChart (e i)
  have rawTarget (i : indices) : closedBall 0 1 ⊆ (e i).chart.target := by rw [target i]; exact subset_univ _
  have mapped (i : indices) : closedBall 0 (S i) ⊆ (chart i).chart.target := by
    rw [show (chart i).chart.target = univ from expandedChart_target _ (rawTarget i)]; exact subset_univ _
  choose oldB posB barrier using (fun i => boundary Z hZ.contMDiffOn n τ hn hτ (chart i) (closedBall 0 (S i))
    (isCompact_closedBall _ _) (convex_closedBall _ _) (mapped i) k δ hk hδ)
  let B : ℝ := 1 + 1/δ + ∑ i, oldB i
  have sums : 0 ≤ ∑ i, oldB i := Finset.sum_nonneg (fun i _ => (posB i).le)
  have inv : 0 < 1/δ := by positivity
  have hB : 0 < B := by dsimp only [B]; linarith only [sums,inv]
  have wide : 1 ≤ B*δ := (div_le_iff₀ hδ).mp (by dsimp only [B]; linarith only [sums])
  have high (i : indices) : oldB i ≤ B := by
    have h := Finset.single_le_sum (f := oldB) (fun j _ => (posB j).le) (Finset.mem_univ i)
    dsimp only [B]; linarith only [h,inv]
  refine ⟨indices,e,r,hr,target,cover,Real.toNNReal (B/k),?_⟩
  intro ν hν u z eq weak F cont rep reg
  have controls (i : indices) := (barrier i ν hν u z eq weak).2 F cont rep
  have values (i : indices) {x : SpatialPoint} (hx : x ∈ expandedCut (e i) D r) :
      D.indicator F ((chart i).chart.symm x) = F (fromExpanded (e i) x) :=
    indicator_of_mem (fromExpanded_mem _ hr.2 hx) _
  have lip (i : indices) : LipschitzOnWith (Real.toNNReal (B/k))
      (F ∘ fromExpanded (e i)) (expandedCut (e i) D r) := by
    apply lipschitz_of_modulus hB hk
    apply all B hB wide ν hν.le F cont reg
    · intro j x hx y hy
      obtain ⟨_,osc,_⟩ := (controls j).2 B (high j)
      rw [← values j hx,← values j hy]
      exact (le_abs_self _).trans (osc x ((regions j).2 hx) y ((regions j).2 hy))
    · intro j x hx y hy face
      obtain ⟨_,_,boundaryPair⟩ := (controls j).2 B (high j)
      rw [← values j hx,← values j hy]
      exact (le_abs_self _).trans (boundaryPair x ((regions j).2 hx) y ((regions j).2 hy) face)
  refine ⟨?_,lip,?_⟩
  · intro p hp
    obtain ⟨i,_⟩ := cover p (compact.isClosed.frontier_subset hp)
    exact (controls i).1 p hp
  · intro p hp
    obtain ⟨i,hi⟩ := cover p (interior_subset hp)
    exact ⟨i,hi,norm_fderiv_le_of_lipschitzOn ℝ
      (mem_interior_iff_mem_nhds.mp (interior_inner_point _ D hr (rawTarget i) hp hi)) (lip i)⟩

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.prepared_first_uniform_viscous_lipschitz
