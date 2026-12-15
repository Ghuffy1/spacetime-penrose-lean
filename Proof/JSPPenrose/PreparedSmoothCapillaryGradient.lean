import JSPPenrose.PreparedCapillaryWeakC1
import JSPPenrose.SmoothPrescriptionRepresentative
import JSPPenrose.CapillaryClassicalRepresentative
import InteriorCapillaryExtension

/-! A smooth prescribed second field gives actual first-equation weak
solutions with a single Lipschitz bound for all positive viscosities. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold MeasureTheory CoupledWarp FixedProfileJet OuterAtlas
open ManifoldMixedGraph IntrinsicH1 SmoothCoordinateChart
open scoped Topology ContDiff Manifold NNReal Matrix.Norms.Elementwise RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance smoothGradientMeasurableSpace : MeasurableSpace M := borel M
local instance smoothGradientBorelSpace : BorelSpace M := ⟨rfl⟩

theorem prepared_smooth_first_uniform_gradient
    (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ (indices : Finset D) (charts : indices → SmoothCoordinateChart M), ∃ r ∈ Ioo (1/2:ℝ) 1,
    (∀ p ∈ D, ∃ i, p ∈ innerPatch (charts i)) ∧ ∃ L : ℝ≥0, ∀ ν > (0:ℝ),
    ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ,
      (∀ v : IntrinsicH1 data (interior D) hc,
        profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z
            ((hZ.of_le (by simp)).contMDiffOn) u) (valueMap data hc v)) ∧
      F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧ Continuous F ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) ∧ ClassicalCapillaryFirstOn data D Z F n ν τ ∧
      (∀ p ∉ interior D, F p = 0) ∧
      (∀ i, LipschitzOnWith L (F ∘ fromExpanded (charts i)) (expandedCut (charts i) D r)) ∧
      ∀ p ∈ interior D, ∃ i, p ∈ innerPatch (charts i) ∧
        ‖fderiv ℝ (F ∘ fromExpanded (charts i)) (expanded (charts i) p)‖ ≤ L := by
  classical
  intro D
  obtain ⟨hc,unique,inside,estimates⟩ := prepared_first_interior_classical_lipschitz
    seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  obtain ⟨_,_,_,_,_,_,_,solutions⟩ := prepared_weak_capillary_C1_solution
    seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,unique,inside,?_⟩
  intro Z hZ n τ hn hτ
  have hZ₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z := hZ.of_le (by simp)
  obtain ⟨indices,charts,r,hr,cover,L,bound⟩ := estimates Z hZ₁ n τ hn hτ
  obtain ⟨_,_,_,_,solve⟩ := solutions Z hZ₁ n τ hn hτ
  refine ⟨indices,charts,r,hr,cover,L,?_⟩
  intro ν hν
  obtain ⟨u,F,weak,rep,cont,_,outside,_⟩ := solve ν hν
  have intr (p : M) (_ : p ∈ interior D) := geometry.interior p
  have pos : 0 < n := by linarith only [hn]
  have reg := smooth_prescription_capillary_representative_C2 data isOpen_interior hc D unique inside
    Subset.rfl intr n pos Z hZ ν τ hν hτ u weak F cont.continuousOn rep
  have classicalEq := classical_capillary_of_weak_C2 data D hc unique inside intr n pos Z hZ ν τ u weak F reg rep
  let z : C(M,ℝ) := ⟨Z, hZ.continuous⟩
  have allBounds := bound ν hν u z (fun _ _ => rfl) weak F rep classicalEq
  have same : (interior D).indicator F = F := by
    funext p
    by_cases hp : p ∈ interior D
    · exact indicator_of_mem hp F
    · rw [indicator_of_notMem hp F, outside p hp]
  dsimp only at allBounds
  rw [same] at allBounds
  exact ⟨u,F,weak,rep,cont,reg,classicalEq,outside,allBounds.2.2.1,allBounds.2.2.2⟩

omit [T2Space M] in
private theorem physical_slope_of_chart (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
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

private theorem prepared_uniform_physical_interior (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ G ≥ (0:ℝ), ∀ ν > (0:ℝ), ∀ u : IntrinsicH1 data (interior D) hc, ∀ z : C(M,ℝ), EqOn z Z D →
      (∀ v : IntrinsicH1 data (interior D) hc,
        profileFluxFunctional data hc n (by linarith only [hn]) z z.continuous u v + ν*dirichletForm data hc u v +
          τ*inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z hZ.contMDiffOn u) (valueMap data hc v)) →
      ∀ F : M → ℝ, ContinuousOn F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) →
        (F =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ)) → ClassicalCapillaryFirstOn data D Z F n ν τ →
        ∀ p ∈ interior D, data.tangentNorm p (data.gradient F p) ≤ G := by
  classical
  intro D
  obtain ⟨hc,unique,inside,atlas⟩ := prepared_first_uniform_viscous_lipschitz seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  refine ⟨hc,unique,inside,?_⟩
  intro Z hZ n τ hn hτ
  obtain ⟨C,hC,loads⟩ := capillary_load_of_weak_first data D hc unique inside Z hZ.contMDiffOn n τ (by linarith) hτ
  obtain ⟨indices,e,r,hr,target,_,L,estimates⟩ := atlas Z hZ n τ C hn hτ hC
  let chart (i : indices) := expandedChart (e i)
  let K (i : indices) := expandedCut (e i) D r
  have targetRaw (i : indices) : closedBall 0 1 ⊆ (e i).chart.target := by rw [target i]; exact subset_univ _
  have hit (i : indices) (x : SpatialPoint) : x ∈ (chart i).chart.target := by
    rw [show (chart i).chart.target = univ from expandedChart_target _ (targetRaw i)]; trivial
  have coeff (i : indices) : ∃ B ≥ (0:ℝ), ∀ x ∈ K i, ‖coordinatePrincipal ((chart i).metricInCoordinates data) x‖ ≤ B := by
    let g := (chart i).metricInCoordinates data
    have inv : ContinuousOn (fun x => (g x)⁻¹) (K i) := fun x _ =>
      (contDiffAt_tensor_inverse ((chart i).metricInCoordinates_contDiffAt data (hit i x))
        ((chart i).metricInCoordinates_posDef data (hit i x)).det_pos.ne').continuousAt.continuousWithinAt
    have hP : ContinuousOn (coordinatePrincipal g) (K i) := RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn inv
    obtain ⟨B,bound⟩ := (expandedCut_compact (e i) D compact.isClosed hr.2 (targetRaw i)).exists_bound_of_continuousOn hP
    exact ⟨max 0 B,le_max_left _ _,fun x hx => (bound x hx).trans (le_max_right _ _)⟩
  choose B hB bound using coeff
  let G := ∑ i, Real.sqrt (B i)*(L:ℝ)
  have pos (i : indices) : 0 ≤ Real.sqrt (B i)*(L:ℝ) := mul_nonneg (Real.sqrt_nonneg _) L.coe_nonneg
  refine ⟨G,Finset.sum_nonneg (fun i _ => pos i),?_⟩
  intro ν hν u z same weak F cont hF rep classicalEq
  have reg := (loads ν hν.le u z weak F cont rep).2 classicalEq
  obtain ⟨_,_,deriv⟩ := estimates ν hν u z same weak F cont rep reg
  intro p hp
  obtain ⟨i,hi,slope⟩ := deriv p hp
  let y := expanded (e i) p
  obtain ⟨member,back⟩ := inner_expanded_point (e i) D hr.1 p (interior_subset hp) hi
  have left : (chart i).chart.symm y = p := back
  have diff := ((hF p hp).contMDiffAt (isOpen_interior.mem_nhds hp)).mdifferentiableAt (by norm_num)
  have result := physical_slope_of_chart data (chart i) F y (hit i y)
    (left.symm ▸ diff) (hB i) L.coe_nonneg (bound i y member) slope
  rw [left] at result
  exact result.trans (Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ i))

theorem prepared_smooth_first_physical_gradient
    (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ G ≥ (0 : ℝ), ∀ ν > (0 : ℝ),
    ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ,
      (∀ v : IntrinsicH1 data (interior D) hc,
        profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn]) Z
            ((hZ.of_le (by simp)).contMDiffOn) u) (valueMap data hc v)) ∧
      F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧ Continuous F ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) ∧ ClassicalCapillaryFirstOn data D Z F n ν τ ∧
      (∀ p ∉ interior D, F p = 0) ∧
      ∀ p ∈ interior D, data.tangentNorm p (data.gradient F p) ≤ G := by
  classical
  intro D
  obtain ⟨hc,unique,inside,estimate⟩ := prepared_uniform_physical_interior seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  obtain ⟨_,_,_,solutions⟩ := prepared_smooth_first_uniform_gradient seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,unique,inside,?_⟩
  intro Z hZ n τ hn hτ
  obtain ⟨G,hG,universal⟩ := estimate Z (hZ.of_le (by simp)) n τ hn hτ
  obtain ⟨_,_,_,_,_,_,solve⟩ := solutions Z hZ n τ hn hτ
  refine ⟨G,hG,?_⟩
  intro ν hν
  obtain ⟨u,F,weak,rep,cont,hC2,eqn,outside,_,_⟩ := solve ν hν
  let z : C(M,ℝ) := ⟨Z,hZ.continuous⟩
  exact ⟨u,F,weak,rep,cont,hC2,eqn,outside,
    universal ν hν u z (fun _ _ => rfl) weak F cont.continuousOn hC2 rep eqn⟩

end JSPPenrose.ChartComparison
