module
public import PhysicalFirstHessianLp
public import UniformStrongSecond
public import TensorPathTrace
public import JSPPenrose.HomotopyUniformStrong
public import JSPPenrose.WeightedCutoffEquation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- One quadratic load bound holds throughout the scaled-tensor homotopy. -/
theorem tensor_path_second_quadratic_load (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hcV : IsCompact V) (htV : V⊆c.chart.target) :
    ∃ Q ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (s e : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
      let A : TensorField := fun x i j => chartHeightAxial c data scale hs z f x i j
      e≤1/2 → (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) → ContDiffOn ℝ 2 z U →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ y∈U, y∈V → |LocalLpFreezing.classicalPrincipal A z y| ≤
        Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2) + Q*(∑ i : Fin 3, (partialD i z y)^2) := by
  obtain ⟨F₀,hF₀,hfirstBound⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  let B := 4+|floor|+|ceiling|+G+Vmax+h+W+F₀
  have hb : 0≤B := by dsimp [B]; positivity
  have hbg : G≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hV,hh,hW,hF₀]
  have hbV : Vmax≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hh,hW,hF₀]
  have hbh : h≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hW,hF₀]
  have hbW : W≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hF₀]
  have hbF : F₀≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW]
  have hb4 : 4≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
  obtain ⟨Q,hQ,hsrc⟩ := uniform_dataAt_second_trace_growth c data scale δ τ ε size floor ν B hs hν hb penalty hp V hcV htV
  refine ⟨Q,hQ,?_⟩
  intro tensorParameter D F Z s e U ρ P₀ P₁ f z A he hint hU ht hD hF hz hsecond hsRange hρ h₀ h₁ hweights hgeom y hy hyV
  let active := ProfileHomotopy.dataAt data tensorParameter
  let K := c.tensorInCoordinates active
  obtain ⟨hm,_,hdiag,hden,hden',hflo,hceil,hK,_,_,_⟩ := trace_bounds_on_tensor_path c data tensorParameter scale floor ceiling M₀ G ν Vmax h e τ hs z f y (hgeom y hy)
  have hnear := hm.trans (show e≤1/2 from he)
  have hi := (matrix_elementwise_norm_of_near hnear).trans (show (2:ℝ)≤B by linarith only [hb4])
  have hk : ‖K y‖≤B := (Matrix.norm_le_iff hb).2 (fun i j => (hK i j).trans hbh)
  have hbelow := hflo.trans (chart_height_le_second_value c active scale hs f z y (ht hy))
  have hzB : |z y|≤B := by
    apply abs_le.mpr
    dsimp only [B]
    constructor
    · linarith only [neg_abs_le floor,hbelow,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
    · linarith only [le_abs_self ceiling,hceil,abs_nonneg floor,hG,hV,hh,hW,hF₀]
  have hfB := (hfirstBound c active z f y (ht hy) hnear hflo hceil).trans hbF
  have hsB : |s|≤B := by rw [abs_of_nonneg hsRange.1]; exact hsRange.2.trans hb4
  obtain ⟨hρ',h₀',h₁'⟩ := hweights y hy
  have h := hsrc tensorParameter D F Z s U ρ P₀ P₁ hint hU ht hD hF hz hρ h₀ h₁ hsecond hsRange.1 hsB y hy hyV
    hi (fun i => (hdiag i).trans hbg) hden (hden'.trans hbV) hk hflo hzB hfB (hρ'.trans hbW) (h₀'.trans hbW) (h₁'.trans hbW)
  rw [LocalLpFreezing.classicalPrincipal_eq_partial A (hz.contDiffAt (hU.mem_nhds hy))]
  rw [principalValue,abs_neg,gradient_norm_sq_eq_sum] at h
  exact h.trans_eq (by ring)

/-- The source of the actual strong chart equation is a sum of its quadratic
gradient load and a forcing expressed solely in terms of the first Hessian. -/
theorem physical_second_quadratic_load (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hcV : IsCompact V) (htV : V⊆c.chart.target) :
    ∃ Q ≥ (0:ℝ), ∀ (D : Set M) (F Z : M → ℝ) (s e : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
      let A : TensorField := fun x i j => chartHeightAxial c data scale hs z f x i j
      e≤1/2 → (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) → ContDiffOn ℝ 2 z U →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ y∈U, y∈V → |LocalLpFreezing.classicalPrincipal A z y| ≤
        Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2) + Q*(∑ i : Fin 3, (partialD i z y)^2) := by
  obtain ⟨Q,hQ,heval⟩ := tensor_path_second_quadratic_load c data scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hG hν hV hh hW penalty hp V hcV htV
  refine ⟨Q,hQ,?_⟩
  simpa only [tensor_path_zero] using heval 0

theorem gradient_bound_from_partials {T : ℝ} (hT : 0≤T) {z : SpatialPoint → ℝ} {c : SpatialPoint}
    (hp : ∀ j : Fin 3, |partialD j z c|≤T) : ‖_root_.gradient z c‖≤3*T := by
  have hs : ‖_root_.gradient z c‖^2 ≤ 3*T^2 := by
    rw [gradient_norm_sq_eq_sum]
    have hi (i : Fin 3) : (partialD i z c)^2≤T^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hT).mpr (hp i)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  nlinarith only [hs,sq_nonneg T, norm_nonneg (_root_.gradient z c),hT]

theorem holder_amplitude_radius (H β m : ℝ) (hH : 0≤H) (hβ : 0<β) (hm : 0<m) :
    ∃ r> (0:ℝ), ∀ d, 0≤d → d<r → H*d^β≤m := by
  have hc : ContinuousAt (fun x : ℝ => H*x^β) 0 := continuousAt_const.mul
    (Real.continuousAt_rpow_const _ _ (.inr hβ.le))
  obtain ⟨r,hr,hrd⟩ := (Metric.continuousAt_iff.mp hc) m hm
  refine ⟨r,hr,?_⟩
  intro d hd hdr
  have h := hrd (x:=d) (by simpa [Real.dist_eq,abs_of_nonneg hd] using hdr)
  simpa [Real.dist_eq,Real.zero_rpow hβ.ne',abs_of_nonneg hH,abs_of_nonneg (Real.rpow_nonneg hd β)] using h.le

/-- Any order of local smoothness extends across a smaller concentric ball
without prescribing the function outside its original open set. -/
theorem extend_on_inner_chart_ball {n : ℕ∞} (z : SpatialPoint → ℝ) (U : Set SpatialPoint)
    (center : SpatialPoint) (r : ℝ) (hr : 0<r) (hU : IsOpen U) (hz : ContDiffOn ℝ n z U)
    (hsub : closedBall center (2*r)⊆U) :
    ∃ u : SpatialPoint → ℝ, ContDiff ℝ n u ∧
      ∀ x∈closedBall center r, u =ᶠ[𝓝 x] z := by
  obtain ⟨_,_,hc⟩ := exists_concentric_second_order_cutoff
  obtain ⟨η,hη,_,hηs,hone,_,_,_⟩ := hc center hr.le (show r<2*r by linarith)
  refine ⟨fun y => η y*z y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x∈tsupport η
    · exact (hη.contDiffAt.of_le (by simp)).mul (hz.contDiffAt (hU.mem_nhds (hsub (hηs hx))))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · intro x hx
    filter_upwards [hone x hx] with y hy
    simp [hy]

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.physical_second_quadratic_load

