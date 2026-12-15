module
public import JSPPenrose.WeakDirichletApproximation
public import WeakGradientOriginalLoad
import all UniformStrongSecond

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace JSPPenrose.FixedAxisFreezing
open Metric MeasureTheory Set Filter Manifold Matrix SmoothCoordinateChart NeumannReflection FixedProfileJet CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Uniform pre-division load and elliptic weight for the *actual* chart
equation. The constants are fixed before the tensor, fields and point. -/
theorem tensor_path_outer_weak_load_and_weight (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hcV : IsCompact V) (htV : V⊆c.chart.target) :
    ∃ C≥(0:ℝ), ∃ w₀>(0:ℝ), ∀ (t : ℝ) (F Z : M → ℝ) (s e : ℝ) (ρ P₀ P₁ : M → ℝ) (y : SpatialPoint),
    let active := ProfileHomotopy.dataAt data t
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let P := secondFluxStateMaps c active scale hs ∘ fieldFluxState f z
    let a : CoefficientEntries := fun i k x => (P x).1 i k
    let b : FluxEntries := fun k x => max (1-s) 0*(P x).2 k
    let S := canonicalCoordinateBulk c active scale s δ τ ε size hs f z (c.tensorInCoordinates active)
      (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
    e≤1/2 → y∈c.chart.target → y∈V → ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) →
    ContDiffAt ℝ 1 z y → s∈Icc 0 4 →
    |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W →
    interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y →
    w₀≤4*chartFluxWeight c active scale hs z f y ∧
    |weakSecondLoad a b z S y|≤ C*(1+‖_root_.gradient z y‖^2+‖iteratedFDeriv ℝ 2 f y‖^2) := by
  obtain ⟨F₀,hF₀,hfirstBound⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  let B := 4+|floor|+|ceiling|+G+Vmax+h+W+F₀
  have hb : 0≤B := by dsimp [B]; positivity
  have hbg : G≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hV,hh,hW,hF₀]
  have hbV : Vmax≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hh,hW,hF₀]
  have hbh : h≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hW,hF₀]
  have hbW : W≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hF₀]
  have hbF : F₀≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW]
  have hb4 : 4≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
  obtain ⟨C,hC,hload⟩ := uniform_dataAt_second_distributional_source_growth c data scale δ τ ε size B hs hb penalty hp V hcV htV
  let w₀ := 4*(ν*(Real.exp (2*floor)*profileLapse scale floor))
  have hw0 : 0<w₀ := mul_pos (by norm_num) (mul_pos hν (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)))
  refine ⟨C,hC,w₀,hw0,?_⟩
  intro t F Z s e ρ P₀ P₁ y active f z P a b S he ht hyV hF hz hsRange hweights hgeom
  let K := c.tensorInCoordinates active
  obtain ⟨hnear,_,hdiag,hden,hden',hflo,hceil,hK,_,_,_⟩ :=
    trace_bounds_on_tensor_path c data t scale floor ceiling M₀ G ν Vmax h e τ hs z f y hgeom
  have hnear' := hnear.trans he
  have hi := (matrix_elementwise_norm_of_near hnear').trans (show (2:ℝ)≤B by linarith only [hb4])
  have hk : ‖K y‖≤B := (Matrix.norm_le_iff hb).2 (fun i j => (hK i j).trans hbh)
  have hbelow := hflo.trans (chart_height_le_second_value c active scale hs f z y ht)
  have hzB : |z y|≤B := by
    apply abs_le.mpr
    dsimp only [B]
    constructor
    · linarith only [neg_abs_le floor,hbelow,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
    · linarith only [le_abs_self ceiling,hceil,abs_nonneg floor,hG,hV,hh,hW,hF₀]
  have hfB := (hfirstBound c active z f y ht hnear' hflo hceil).trans hbF
  have hsB : |s|≤B := by rw [abs_of_nonneg hsRange.1]; exact hsRange.2.trans hb4
  obtain ⟨hρ',h₀',h₁'⟩ := hweights
  have hsrc := hload t F z s (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) y hyV hF
    (hz.differentiableAt one_ne_zero) hi (fun i => (hdiag i).trans hbg)
    (hden'.trans hbV) hk hzB hfB hsRange.1 hsB (hρ'.trans hbW) (h₀'.trans hbW) (h₁'.trans hbW)
  have hf := c.scalar_contDiffAt_of_contMDiffAt_two F ht hF
  have hP : ContDiffAt ℝ 1 P y :=
    (second_flux_state_smooth c active scale hs (fieldFluxState f z y) ht).comp y
      (contDiffAt_id.prodMk (hz.prodMk (hf.fderiv_right (m:=1) (by norm_num))))
  have hpb (k) : partialD k (b k) y=max (1-s) 0*partialDerivative k (fun x => (P x).2 k) y := by
    have hh := ((contDiffAt_pi.mp hP.snd k).differentiableAt one_ne_zero).hasFDerivAt.const_mul (max (1-s) 0)
    exact congrArg (fun T : SpatialPoint →L[ℝ] ℝ => T (spatialDirection k)) hh.fderiv
  refine ⟨original_flux_weight_lower c active scale ν floor hs z f y ht hden hflo,?_⟩
  simpa only [weakSecondLoad,hpb,a,S,P,partialD_eq_partialDerivative,
    mul_comm (partialDerivative _ z y)] using hsrc

/-- The reflected weights coincide with the physical principal trace on the
strictly positive side. It suffices to match the coefficients at the one point. -/
theorem weighted_trace_of_chart_entries (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0<scale) (f z u : SpatialPoint → ℝ) (x : SpatialPoint) (a : CoefficientEntries)
    (hu : ContDiffAt ℝ 2 u x)
    (ha : ∀ i k, a i k x = (secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k) :
    weightedSecondTrace a u x = (4*chartFluxWeight c data scale hs z f x)*
      LocalLpFreezing.classicalPrincipal (chartHeightAxial c data scale hs z f) u x := by
  rw [LocalLpFreezing.classicalPrincipal_eq_partial _ hu,weightedSecondTrace,Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [ha i k,(second_flux_state_matches c data scale s hs f z x k).1 i,
    show partialD k (partialD i u) x=partialD i (partialD k u) x from partialD_commute_at hu k i]
  exact mul_assoc ..

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_outer_weak_load_and_weight
#print axioms JSPPenrose.FixedAxisFreezing.weighted_trace_of_chart_entries
