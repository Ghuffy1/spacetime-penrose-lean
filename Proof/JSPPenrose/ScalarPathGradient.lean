import JSPPenrose.ScalarPathGrowth
import JSPPenrose.ScalarPathContactLoad
import JSPPenrose.IntrinsicCutFamilyModulus

/-! A single intrinsic first-field derivative bound all along the reflected
homotopy. The change of tensor is handled as a bounded right-hand side
of the fixed contact equation. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold MeasureTheory CoupledWarp FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold NNReal Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem path_lipschitz_of_modulus {K : Set SpatialPoint} {f : SpatialPoint → ℝ} {B k : ℝ}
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

omit [T2Space M] in
private theorem path_interior_inner_point (e : SmoothCoordinateChart M) (D : Set M) {r : ℝ}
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

omit [T2Space M] in
theorem path_physical_slope_of_chart (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (F : M → ℝ) (y : SpatialPoint) (hy : y ∈ c.chart.target)
    (diff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm y)) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (coeff : ‖coordinatePrincipal (c.metricInCoordinates data) y‖ ≤ B)
    (slope : ‖fderiv ℝ (F ∘ c.chart.symm) y‖ ≤ L) :
    data.tangentNorm (c.chart.symm y) (data.gradient F (c.chart.symm y)) ≤ Real.sqrt B*L := by
  let v := _root_.gradient (F ∘ c.chart.symm) y
  let A := coordinatePrincipal (c.metricInCoordinates data) y
  have grad : ‖v‖ ≤ L := ((InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _).le.trans slope
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hL)
  rw [c.gradientNorm_sq_eq_coordinate_inner_at data F hy diff,mul_pow,Real.sq_sqrt hB]
  calc ⟪A v,v⟫ ≤ ‖A v‖*‖v‖ := real_inner_le_norm _ _
       _ ≤ (B*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right
         ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right coeff (norm_nonneg _))) (norm_nonneg _)
       _ = B*‖v‖^2 := by ring
       _ ≤ B*L^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) grad 2) hB
theorem path_gradient_bound_on_closure (data : SmoothInitialData M) (D : Set M)
    (hd : UniqueMDiffOn (𝓡∂ 3) D) (dense : closure (interior D) = D)
    (F : M → ℝ) (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D) (L : ℝ)
    (hL : ∀ p ∈ interior D, data.tangentNorm p (data.gradient F p) ≤ L) :
    ∀ p ∈ D, data.tangentNorm p (data.gradientWithin D F p) ≤ L := by
  let g := fun x => data.tangentNorm x (data.gradientWithin D F x)
  have cont : ContinuousOn g D := data.gradientWithin_norm_continuousOn hd hF
  have sat : EqOn (fun x => min (g x) L) g (interior D) := by
    intro x hx
    apply min_eq_left
    change data.tangentNorm x (data.gradientWithin D F x) ≤ L
    rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (hd x (interior_subset hx))
      (((hF x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt one_ne_zero)]
    exact hL x hx
  have contMin : ContinuousOn (fun x => min (g x) L) D :=
    continuous_min.comp_continuousOn (cont.prodMk continuousOn_const)
  have all := sat.of_subset_closure contMin cont interior_subset (le_of_eq dense.symm)
  exact fun x hx => min_eq_left_iff.mp (all hx)

theorem path_holder_first_intrinsic_gradient (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ)
    (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∀ n τ V G : ℝ, 4 ≤ n → 0 < τ → 0 ≤ V → 0 ≤ G → ∃ L ≥ (0 : ℝ),
      ∀ (s : ℝ) (Z : M → ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D → CutChartGradientHolder D Z →
        (∀ x ∈ D, |Z x| ≤ V) → (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D Z x) ≤ G) →
        ∀ F : M → ℝ, Continuous F → (∀ p ∉ interior D, F p = 0) →
          ClassicalCapillaryFirstOn (ProfileHomotopy.dataAt data s) D Z F n 0 τ →
          ∀ p ∈ D, data.tangentNorm p (data.gradientWithin D F p) ≤ L := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense : closure (interior D) = D := two_end_closure_interior c b geometry.disjoint R T hR hT core
  have localConvex := prepared_cut_locally_convex c b R T geometry.disjoint core
  have extend := exists_C1_extension_on_prepared_two_end_cut seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  obtain ⟨t,e,target,cover,r,hr,S,regions,modulus⟩ := intrinsic_cut_first_family_modulus
    data D compact (fun p _ => geometry.interior p) localConvex extend
  obtain ⟨d,hd,_,edge,families⟩ := path_holder_first_family_growth seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  have unique := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  let chart (i : t) := expandedChart (e i)
  let K (i : t) := expandedCut (e i) D r
  have raw (i : t) : closedBall 0 1 ⊆ (e i).chart.target := by rw [target i]; exact subset_univ _
  have hit (i : t) (x : SpatialPoint) : x ∈ (chart i).chart.target := by
    rw [show (chart i).chart.target = univ from expandedChart_target _ (raw i)]
    trivial
  have coeff (i : t) : ∃ Q ≥ (0:ℝ), ∀ x ∈ K i, ‖coordinatePrincipal ((chart i).metricInCoordinates data) x‖ ≤ Q := by
    let g := (chart i).metricInCoordinates data
    have inv : ContinuousOn (fun x => (g x)⁻¹) (K i) := fun x _ =>
      (contDiffAt_tensor_inverse ((chart i).metricInCoordinates_contDiffAt data (hit i x))
        ((chart i).metricInCoordinates_posDef data (hit i x)).det_pos.ne').continuousAt.continuousWithinAt
    have op : ContinuousOn (coordinatePrincipal g) (K i) := RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn inv
    obtain ⟨Q,hQ⟩ := (expandedCut_compact (e i) D compact.isClosed hr.2 (raw i)).exists_bound_of_continuousOn op
    exact ⟨max 0 Q,le_max_left _ _,fun x hx => (hQ x hx).trans (le_max_right _ _)⟩
  choose Q hQ opBound using coeff
  intro n τ V G hn hτ hV hG
  obtain ⟨A,hA,grow⟩ := families n τ V G hn hτ hG
  obtain ⟨H,maxD⟩ := compact.exists_bound_of_continuousOn hd.continuous.continuousOn
  let C := τ * (A * |H|)
  have hC : 0 ≤ C := mul_nonneg hτ.le (mul_nonneg hA.le (abs_nonneg _))
  obtain ⟨C',hC',convertLoad⟩ := classical_homotopy_load data compact geometry.interior C hC
  obtain ⟨k,hk,δ,hδ,contacts⟩ := modulus n C' V G hn hC' hV hG
  choose oldB positive barriers using (fun i : t =>
    cut_chart_log_contact D d hd (fun x hx => (edge x).mp hx) A hA.le (chart i) (closedBall 0 (S i))
      (isCompact_closedBall _ _) (convex_closedBall _ _) (fun x _ => hit i x) k δ hk hδ)
  let B := 1 + 1/δ + ∑ i, oldB i
  have sums : 0 ≤ ∑ i, oldB i := Finset.sum_nonneg fun i _ => (positive i).le
  have invpos : 0 < 1/δ := by positivity
  have hB : 0 < B := by dsimp only [B]; linarith only [sums,invpos]
  have wide : 1 ≤ B*δ := (div_le_iff₀ hδ).mp (by dsimp only [B]; linarith only [sums])
  have high (i : t) : oldB i ≤ B := by
    have le := Finset.single_le_sum (f := oldB) (fun j _ => (positive j).le) (Finset.mem_univ i)
    dsimp only [B]
    linarith only [le,invpos]
  let L := Real.toNNReal (B/k)
  let physical := ∑ i, Real.sqrt (Q i) * (L : ℝ)
  have nonneg (i : t) : 0 ≤ Real.sqrt (Q i) * (L : ℝ) := mul_nonneg (Real.sqrt_nonneg _) L.coe_nonneg
  refine ⟨physical,Finset.sum_nonneg (fun i _ => nonneg i),?_⟩
  intro s Z hZ holder vals grads F cont off pde
  obtain ⟨_,_,_,solve⟩ := prepared_closed_holder_classical_first seed (ProfileHomotopy.dataAt data s)
    c b r₁ r₂ rate geometry R T hR hT largeR largeT
  have growth (x : M) : |F x| ≤ A * |d x| := by
    by_cases hx : x ∈ D
    · exact (grow s Z F hZ holder vals grads cont off pde x hx).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le)
    · rw [off x (fun h => hx (interior_subset h)),abs_zero]
      exact mul_nonneg hA.le (abs_nonneg _)
  obtain ⟨H,_,_,smooth,_,uniq,_⟩ := solve Z hZ n τ hn hτ holder
  have eq := uniq F cont off pde
  subst H
  have reg := smooth.mono (show interior D ⊆ D from interior_subset)
  have load (x : M) (hx : x ∈ interior D) : |τ * F x| ≤ C := by
    rw [abs_mul,abs_of_nonneg hτ.le]
    apply mul_le_mul_of_nonneg_left _ hτ.le
    exact (growth x).trans (mul_le_mul_of_nonneg_left ((maxD x (interior_subset hx)).trans (le_abs_self _)) hA.le)
  have regular := convertLoad s n τ (by linarith only [hn]) Z F smooth pde load
  have controls (i : t) := (barriers i B (high i)).2 F growth
  have global := contacts B hB wide 0 le_rfl Z hZ vals grads F cont.continuousOn regular
    (fun i x hx y hy => (le_abs_self _).trans ((controls i).1 x ((regions i).2 hx) y ((regions i).2 hy)))
    (fun i x hx y hy face => (le_abs_self _).trans ((controls i).2 x ((regions i).2 hx) y ((regions i).2 hy) face))
  refine path_gradient_bound_on_closure data D unique dense F (smooth.of_le (by norm_num)) physical ?_
  intro p hp
  obtain ⟨i,hi⟩ := cover p (interior_subset hp)
  have lip : LipschitzOnWith L (F ∘ fromExpanded (e i)) (K i) := path_lipschitz_of_modulus hB hk (global i)
  have slope := norm_fderiv_le_of_lipschitzOn ℝ
    (mem_interior_iff_mem_nhds.mp (path_interior_inner_point _ D hr (raw i) hp hi)) lip
  let y := expanded (e i) p
  obtain ⟨member,back⟩ := inner_expanded_point (e i) D hr.1 p (interior_subset hp) hi
  have left : (chart i).chart.symm y = p := back
  have diff := ((reg p hp).contMDiffAt (isOpen_interior.mem_nhds hp)).mdifferentiableAt (by norm_num)
  have single := path_physical_slope_of_chart data (chart i) F y (hit i y) (left.symm ▸ diff)
    (hQ i) L.coe_nonneg (opBound i y member) slope
  rw [left] at single
  exact single.trans (Finset.single_le_sum (f := fun j => Real.sqrt (Q j)*(L:ℝ))
    (fun j _ => nonneg j) (Finset.mem_univ i))

end JSPPenrose.ChartComparison
