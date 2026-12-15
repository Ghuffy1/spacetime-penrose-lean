module
public import JSPPenrose.BoundaryLocalLpEstimate
public import PhysicalHalfGradient
public import UniformFrozenTrace
import all Freezing.FromValues

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open FlatDirichlet CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

private theorem second_sub_datum (f : SpatialPoint → ℝ) (b : ℝ) :
    iteratedFDeriv ℝ 2 (fun y => f y-b) = iteratedFDeriv ℝ 2 f := by
  have h : fderiv ℝ (fun y => f y-b) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
  funext y
  ext d
  simp only [iteratedFDeriv_two_apply,h]

private theorem restrict_closed_half_patch (K : Set SpatialPoint) :
    (volume : Measure SpatialPoint).restrict (K ∩ {x | 0≤x 0}) =
      volume.restrict (K ∩ spatialPositiveSide 0) := by
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null _ SmoothInitialData.coordinateBoundary_volume_zero
    rintro x ⟨⟨hK,hx⟩,hn⟩
    by_contra hne
    exact hn ⟨hK,lt_of_le_of_ne hx (Ne.symm hne)⟩
  · apply measure_mono_null _ (measure_empty : (volume : Measure SpatialPoint) ∅=0)
    rintro x ⟨⟨hK,hx⟩,hn⟩
    exact False.elim (hn ⟨hK,(show 0<x 0 from hx).le⟩)

/-- With a common Hölder modulus for the scalar value Z, the physical first trace
has a common Hessian L⁸ budget on positive half-balls of a common radius. All
constants precede the fields, their constant Dirichlet datum, and the ball center. -/
theorem uniform_first_trace_hessian_eight_on_closed_half_patch
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G)
    (hν : 0<ν) (hV : 0≤V) (hh : 0<h) :
    ∃ distortion > (0:ℝ), ∃ Rmax > (0:ℝ), ∀ R, 0<R → R≤Rmax →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      closedBall (0:SpatialPoint) (2*R) ⊆ c.chart.target →
    ∀ Hz β : ℝ, 0<β →
    ∃ r > (0:ℝ), r ≤ R/128 ∧ ∃ B ≥ (0:ℝ), ∀ (D : Set M) (F Z : M → ℝ)
      (a τ datum : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let O := U ∩ {y | 0<y 0}
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → ContDiffOn ℝ 2 f U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y∈U, y 0=0 → f y=datum) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h distortion τ hs z f y) →
      (∀ x∈upperClosedBall (R/32), ∀ y∈upperClosedBall (R/32), |z x-z y|≤Hz*dist x y^β) →
      ∀ x∈upperClosedBall (R/64),
        let μ := volume.restrict (closedBall x r ∩ {y | 0≤y 0})
        MemLp (iteratedFDeriv ℝ 2 f) 8 μ ∧ lpNorm (iteratedFDeriv ℝ 2 f) 8 μ ≤ B := by
  obtain ⟨d₁,hd₁,Rmax,hRmax,hder⟩ := first_trace_gradient_holder_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  obtain ⟨d₂,hd₂,_,_,_,S,hS,hsource⟩ := chart_cordes_bounds_of_floor (M:=M) scale floor ceiling M₀ hs hM
  obtain ⟨Dg,hDg,hgb⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨ell,hell,hellf⟩ := uniform_trace_quadratic_lower (M:=M) scale floor ceiling hs
  let _ : Fact ((1:ℝ≥0∞)≤8) := ⟨by norm_num⟩
  obtain ⟨δ,hδ,hLp⟩ := boundary_c2_frozen_lp (p:=8) (by norm_num) (by norm_num)
  let d := min d₁ (min d₂ (1/2))
  refine ⟨d,lt_min hd₁ (lt_min hd₂ (by norm_num)),Rmax,hRmax,?_⟩
  intro R hR hR' c data hc Hz β hβ
  obtain ⟨α,hα,_,_,_,Q,hQ,hH⟩ := hder R hR hR'
  let Vc := closedBall (0:SpatialPoint) (2*R)
  let W := upperClosedBall (R/32)
  have hWV : W ⊆ Vc := inter_subset_left.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨s,hs',hfreeze⟩ := chart_axial_matrix_freezes_uniformly scale floor ceiling Q Hz α β hs hα hβ
    c data Vc (isCompact_closedBall _ _) hc (ε:=δ*ell) (mul_pos hδ hell)
  let r := min (R/128) (s/4)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  have hrR : r≤R/128 := min_le_left _ _
  have hrs : 2*r<s := by have h := min_le_right (R/128) (s/4); dsimp [r]; linarith
  obtain ⟨B,hB,hbound⟩ := hLp r (2*r) ell M₀ (Dg*(R/32)) Dg (S*h) hr.le (by linarith) hell hM
    (by positivity) hDg (by positivity)
  refine ⟨r,hr,hrR,B,hB,?_⟩
  intro D F Z a τ datum U f z O hU hUt hVU hdom hF hz hf ha htrace hface hgeo hzH
  have hWU := hWV.trans hVU
  have hred (y) (hy : y∈U) (hy' : 0≤y 0) :
      interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h d₁ τ hs z f y := by
    have hyb := hgeo y hy hy'
    exact ⟨hyb.1.trans (min_le_left _ _),hyb.2⟩
  have hfh := (hH c data D F Z a τ datum U hU hUt hVU hdom hF hz hf ha htrace hface hred).2
  have hfields (y) (hy : y∈W) := hgeo y (hWU hy) hy.2
  have hgeo' (y) (hy : y∈W) : ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ 1/2 ∧
      floor ≤ c.profileHeightInChart data scale hs z f y ∧ z y ≤ ceiling := by
    obtain ⟨hm,_,_,_,_,hfl,hce,_⟩ := hfields y hy
    exact ⟨hm.trans ((min_le_right _ _).trans (min_le_right _ _)),hfl,hce⟩
  have hfg (y) (hy : y∈W) := hgb c data z f y (hc (hWV hy)) (hgeo' y hy).1 (hgeo' y hy).2.1 (hgeo' y hy).2.2
  have hmod (x) (hx : x∈W) (y) (hy : y∈W) (_ : dist x y<s) :
      ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ Q*dist x y^α ∧ |z x-z y|≤Hz*dist x y^β := by
    exact ⟨by simpa only [_root_.gradient,←map_sub,LinearIsometryEquiv.norm_map] using hfh x hx y hy,hzH x hx y hy⟩
  have hfr := hfreeze W f z hWV hgeo' hmod
  let A : TensorField := chartHeightAxial c data scale hs z f
  have hAc := (chart_axial_continuous c data scale hs hU hUt hz hf).2
  have hWconv : Convex ℝ W := (convex_closedBall (0:SpatialPoint) (R/32)).inter
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜:=ℝ) (ι:=SpatialIndex) 0).isLinear 0)
  have h0 : (0:SpatialPoint)∈W := ⟨mem_closedBall_self (by positivity),by simp⟩
  have hval (y) (hy : y∈W) : |f y-datum| ≤ Dg*(R/32) := by
    have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun j hj => ((hf.contDiffAt (hU.mem_nhds (hWU hj))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun j hj => (show ‖fderiv ℝ f j‖ ≤ Dg by simpa only [_root_.gradient,LinearIsometryEquiv.norm_map] using hfg j hj))
      hWconv h0 hy
    rw [sub_zero,Real.norm_eq_abs,hface 0 (hWU h0) (by simp)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by simpa using hy.1) hDg)
  intro x hx μ
  have hlarge (y : SpatialPoint) (hy : y∈closedBall x (2*r)) : y∈closedBall (0:SpatialPoint) (R/32) := by
    have ht := dist_triangle y x 0
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hx.1])
  have hK : closedBall x (2*r) ⊆ U := fun y hy => hVU (closedBall_subset_closedBall (by linarith) (hlarge y hy))
  have hKW (y) (hy : y ∈ closedBall x (2*r) ∩ spatialPositiveSide 0) : y∈W := ⟨hlarge y hy.1,(show 0 < y 0 from hy.2).le⟩
  have hxW : x∈W := ⟨closedBall_subset_closedBall (by linarith) hx.1,hx.2⟩
  have hsource' (y) (hy : y∈closedBall x (2*r) ∩ spatialPositiveSide 0) := by
    obtain ⟨hm,hi,_,_,_,hfl,hce,hK',hcap,hΓ,_⟩ := hfields y (hKW y hy)
    exact hsource c data z f (c.tensorInCoordinates data) a τ h y (hUt (hK hy.1)) ha hh.le
      (hm.trans ((min_le_right _ _).trans (min_le_left _ _))) hi hfl hce hK' hcap hΓ
  have hfd : fderiv ℝ (fun y => f y-datum) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
  have hresult := hbound 0 x U (fun y => f y-datum) A (A x) hU hK (hf.sub contDiffOn_const)
    (hellf c data f z x (hUt (hWU hxW)) (hgeo' x hxW).1 (hgeo' x hxW).2.1 (hgeo' x hxW).2.2)
    (fun y hy h0 => sub_eq_zero.mpr (hface y (hK hy) h0))
    (fun y hy => (hfr y (hKW y hy) x hxW ((mem_closedBall.mp hy.1).trans_lt hrs)).2.le)
    (fun i j => (hAc i j).mono (inter_subset_left.trans hK))
    (fun y hy => (hsource' y hy).2.1) (fun y hy => hval y (hKW y hy))
    (fun y hy => by simpa only [_root_.gradient,hfd] using hfg y (hKW y hy))
    (fun y hy => by
      have hO : y∈O := ⟨hK hy.1,hy.2⟩
      have ht := chart_trace_equation_of_classical_solution D data F Z a scale τ hs htrace c y (hUt hO.1) (hdom y hO)
      rw [principalValue_sub_constant, chart_principal_eq_ordinary_source c data scale τ a hs z f _ (hUt hO.1)
        (hf.contDiffAt (hU.mem_nhds hO.1)) ht]
      exact (hsource' y hy).2.2)
  simpa only [μ,restrict_closed_half_patch,second_sub_datum] using hresult

theorem first_trace_hessian_eight_on_closed_half_patch
    (scale floor ceiling M₀ G ν V h Hz β : ℝ) (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G)
    (hν : 0<ν) (hV : 0≤V) (hh : 0<h) (hβ : 0<β) :
    ∃ distortion > (0:ℝ), ∃ Rmax > (0:ℝ), ∀ R, 0<R → R≤Rmax →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      closedBall (0:SpatialPoint) (2*R) ⊆ c.chart.target →
    ∃ r > (0:ℝ), r ≤ R/128 ∧ ∃ B ≥ (0:ℝ), ∀ (D : Set M) (F Z : M → ℝ)
      (a τ datum : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let O := U ∩ {y | 0<y 0}
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → ContDiffOn ℝ 2 f U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y∈U, y 0=0 → f y=datum) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h distortion τ hs z f y) →
      (∀ x∈upperClosedBall (R/32), ∀ y∈upperClosedBall (R/32), |z x-z y|≤Hz*dist x y^β) →
      ∀ x∈upperClosedBall (R/64),
        let μ := volume.restrict (closedBall x r ∩ {y | 0≤y 0})
        MemLp (iteratedFDeriv ℝ 2 f) 8 μ ∧ lpNorm (iteratedFDeriv ℝ 2 f) 8 μ ≤ B := by
  obtain ⟨d,hd,Rmax,hRmax,hf⟩ := uniform_first_trace_hessian_eight_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  exact ⟨d,hd,Rmax,hRmax,fun R hR hR₁ c data hc => hf R hR hR₁ c data hc Hz β hβ⟩

end JSPPenrose.FixedAxisFreezing
