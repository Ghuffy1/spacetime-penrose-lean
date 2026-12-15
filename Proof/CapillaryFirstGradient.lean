import PreparedFirstGlobalGradient

/-! Derive the capillary load bound from the weak equation and control the
physical gradient, including its one-sided value at the two boundary faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold MeasureTheory CoupledWarp FixedProfileJet OuterAtlas
open ManifoldMixedGraph IntrinsicH1 SmoothCoordinateChart
open scoped Topology ContDiff Manifold NNReal Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance capillaryMeas : MeasurableSpace M := borel M
local instance capillaryBorel : BorelSpace M := ⟨rfl⟩

/-- The coordinate form of the first equation, with its actual capillary
right hand side, the algebraic height equation, and pointwise C² regularity. -/
def ClassicalCapillaryFirstOn (data : SmoothInitialData M) (D : Set M) (Z F : M → ℝ) (n ν τ : ℝ) : Prop :=
  ∀ e : SmoothCoordinateChart M, ∃ h : SpatialPoint → ℝ, ∀ x ∈ e.chart.target, e.chart.symm x ∈ interior D →
    let g := e.metricInCoordinates data
    let K := e.tensorInCoordinates data
    let f := F ∘ e.chart.symm
    ContDiffAt ℝ 2 f x ∧
    heightResidual (profileLapse n) (WarpedGraph.gradientPairing g f f x) (h x) = Z (e.chart.symm x) ∧
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, coordinateCoupledPrincipal g (profileLapse n) h f x i j *
      (K x i j + coordinateFluxWeight g (profileLapse n) h f x * coordinateHessian g f x i j)) +
      ν * (∑ i : SpatialIndex, ∑ j : SpatialIndex, (g x)⁻¹ i j * coordinateHessian g f x i j) = τ*f x

theorem capillary_load_of_weak_first (data : SmoothInitialData M) (D : Set M)
    (hc : IsCompact (closure (interior D))) (unique : UniqueMDiffOn (𝓡∂ 3) D) (inside : closure (interior D) ⊆ D)
    (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 0 < n) (hτ : 0 < τ) :
    ∃ C ≥ (0:ℝ), ∀ ν ≥ (0:ℝ), ∀ u : IntrinsicH1 data (interior D) hc, ∀ z : C(M,ℝ),
    (∀ v : IntrinsicH1 data (interior D) hc,
      profileFluxFunctional data hc n hn z z.continuous u v + ν*dirichletForm data hc u v +
        τ*inner ℝ (valueMap data hc u) (valueMap data hc v) =
        inner ℝ (profileSourceWithin data hc D unique inside n hn Z hZ u) (valueMap data hc v)) →
    ∀ F : M → ℝ, ContinuousOn F D → (F =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ)) →
      (∀ p ∈ interior D, |τ*F p| ≤ C) ∧
      (ClassicalCapillaryFirstOn data D Z F n ν τ → ClassicalFirstOn data D Z F n ν C) := by
  obtain ⟨C,hC,bound⟩ := exists_profileSourceWithin_ae_bound data hc D unique inside n hn Z hZ
  let : data.volume.IsOpenPosMeasure := data.volume_isOpenPosMeasure
  refine ⟨C,hC,?_⟩
  intro ν hν u z weak F cont rep
  have size := profile_weak_abs_value_le data hc n hn z z.continuous ν τ C hν hτ hC u _ (bound u) weak
  have ae : (fun x => min |F x| (C/τ)) =ᵐ[data.volume.restrict (interior D)] (fun x => |F x|) := by
    filter_upwards [rep,ae_restrict_of_ae size] with x same upper
    exact min_eq_left (same ▸ upper)
  have hf := (cont.mono interior_subset).abs
  have pointwise := Measure.eqOn_open_of_ae_eq ae isOpen_interior
    (continuous_min.comp_continuousOn (hf.prodMk continuousOn_const)) hf
  have load (p : M) (hp : p ∈ interior D) : |τ*F p| ≤ C := by
    rw [abs_mul,abs_of_pos hτ,mul_comm]
    exact (le_div_iff₀ hτ).mp (min_eq_left_iff.mp (pointwise hp))
  refine ⟨load,?_⟩
  intro classical e
  obtain ⟨height,equation⟩ := classical e
  refine ⟨height,fun x => τ*F (e.chart.symm x),?_⟩
  intro x hx hd
  obtain ⟨twice,implicitHeight,capillary⟩ := equation x hx hd
  exact ⟨twice,implicitHeight,load _ hd,capillary⟩

omit [T2Space M] in
private theorem gradient_from_coordinate_slope (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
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

theorem prepared_first_capillary_global_gradient (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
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
      ∀ F : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D →
        (F =ᵐ[data.volume.restrict (interior D)] (valueMap data hc u : M → ℝ)) → ClassicalCapillaryFirstOn data D Z F n ν τ →
        (∀ p ∈ frontier D, F p = 0) ∧ ∀ p ∈ D, data.tangentNorm p (data.gradientWithin D F p) ≤ G := by
  classical
  intro D
  obtain ⟨hc,unique,inside,atlas⟩ := prepared_first_uniform_viscous_lipschitz seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense : closure (interior D) = D := two_end_closure_interior c b geometry.disjoint R T hR hT core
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
  intro ν hν u z same weak F hF rep classicalEq
  have reg := (loads ν hν.le u z weak F hF.continuousOn rep).2 classicalEq
  obtain ⟨zeros,_,deriv⟩ := estimates ν hν u z same weak F hF.continuousOn rep reg
  refine ⟨zeros,?_⟩
  let q := fun p => data.tangentNorm p (data.gradientWithin D F p)
  have hq : ContinuousOn q D := data.gradientWithin_norm_continuousOn unique hF
  have interiorBound (p) (hp : p ∈ interior D) : q p ≤ G := by
    obtain ⟨i,hi,slope⟩ := deriv p hp
    let y := expanded (e i) p
    obtain ⟨member,back⟩ := inner_expanded_point (e i) D hr.1 p (interior_subset hp) hi
    have left : (chart i).chart.symm y = p := back
    have diff := ((hF p (interior_subset hp)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
      (mem_interior_iff_mem_nhds.mp hp)
    have result := gradient_from_coordinate_slope data (chart i) F y (hit i y)
      (left.symm ▸ diff) (hB i) L.coe_nonneg (bound i y member) slope
    rw [left] at result
    change data.tangentNorm p (data.gradientWithin D F p) ≤ G
    rw [data.gradientWithin_eq_gradient_of_mem_interior D F hp]
    exact result.trans (Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ i))
  have onClosure : ContinuousOn q (closure (interior D)) := dense.symm ▸ hq
  intro p hp
  exact le_on_closure interiorBound onClosure continuousOn_const (show p ∈ closure (interior D) by rwa [dense])

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.capillary_load_of_weak_first
#print axioms JSPPenrose.ChartComparison.prepared_first_capillary_global_gradient
