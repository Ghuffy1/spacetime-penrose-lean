module
public import WeakGradientPhysicalFlux
public import JSPPenrose.HomotopyC1SecondSource
import all UniformStrongSecond

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem abs_le_sub_add_abs (x y : ℝ) : |x|≤|x-y|+|y| := by
  simpa only [sub_add_cancel] using abs_add_le (x-y) y

private theorem compare_squared_jets (u z : SpatialPoint → ℝ) (x : SpatialPoint)
    (h : ∀ i, |partialD i u x-partialD i z x|≤1) :
    ‖_root_.gradient z x‖^2≤2*(∑ i : Fin 3, (partialD i u x)^2)+6 := by
  rw [gradient_norm_sq_eq_sum]
  have hh (i : Fin 3) : (partialD i z x)^2 ≤ 2*(partialD i u x)^2+2 := by
    have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (h i)
    rw [sq_abs,one_pow] at hs
    nlinarith only [hs,sq_nonneg (2*partialD i u x-partialD i z x)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans_eq
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]; ring

/-- On a smaller chart ball a C¹ fixed-point representative has smooth
approximations satisfying the required quadratic trace inequality with a
constant uniform over the two homotopy parameters. -/
theorem tensor_path_weak_second_approximation (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hcV : IsCompact V) (htV : V⊆c.chart.target) :
    ∃ Q ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (s e : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
      let A : TensorField := fun x i j => chartHeightAxial c data scale hs z f x i j
      e≤1/2 → (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) → ContDiffOn ℝ 1 z U →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ (center : SpatialPoint) (r m : ℝ), 0<r → 0<m → closedBall center (8*r)⊆U → closedBall center r⊆V →
      ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧ ∀ y∈closedBall center r,
        |u y-z y|≤m ∧ (∀ i, |partialD i u y-partialD i z y|≤1) ∧
        |LocalLpFreezing.classicalPrincipal A u y| ≤ Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2)+Q*∑ i : Fin 3, (partialD i u y)^2 := by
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
  let Q := (7*C+1)/w₀
  refine ⟨Q,div_nonneg (by positivity) hw0.le,?_⟩
  intro t D F Z s e U ρ P₀ P₁ f z A he hint hU ht hD hF hz hweak hsRange hρ h₀ h₁ hweights hgeom center r m hr hm hsub hv
  let active := ProfileHomotopy.dataAt data t
  let K := c.tensorInCoordinates active
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (ht hy) (hF y hy)).contDiffWithinAt
  obtain ⟨u,hu,happrox⟩ := smooth_approximation_of_canonical_balance c active scale s δ τ ε size hs hU ht
    f z (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty hf hz hρ h₀ h₁ hp (hweak c hint U hU ht hD)
    center r (min m 1) hr (lt_min hm zero_lt_one) hsub
  refine ⟨u,hu,?_⟩
  intro y hy
  obtain ⟨hvz,hder,herr⟩ := happrox y hy
  have hd (i) := (hder i).trans (min_le_right _ _)
  refine ⟨hvz.trans (min_le_left _ _),hd,?_⟩
  have hyU : y∈U := hsub (closedBall_subset_closedBall (by linarith only [hr]) hy)
  obtain ⟨hnear,_,hdiag,hden,hden',hflo,hceil,hK,_,_,_⟩ :=
    trace_bounds_on_tensor_path c data t scale floor ceiling M₀ G ν Vmax h e τ hs z f y (hgeom y hyU)
  have hnear' := hnear.trans he
  have hi := (matrix_elementwise_norm_of_near hnear').trans (show (2:ℝ)≤B by linarith only [hb4])
  have hk : ‖K y‖≤B := (Matrix.norm_le_iff hb).2 (fun i j => (hK i j).trans hbh)
  have hbelow := hflo.trans (chart_height_le_second_value c active scale hs f z y (ht hyU))
  have hzB : |z y|≤B := by
    apply abs_le.mpr
    dsimp only [B]
    constructor
    · linarith only [neg_abs_le floor,hbelow,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
    · linarith only [le_abs_self ceiling,hceil,abs_nonneg floor,hG,hV,hh,hW,hF₀]
  have hfB := (hfirstBound c active z f y (ht hyU) hnear' hflo hceil).trans hbF
  have hsB : |s|≤B := by rw [abs_of_nonneg hsRange.1]; exact hsRange.2.trans hb4
  obtain ⟨hρ',h₀',h₁'⟩ := hweights y hyU
  have hsrc := hload t F z s (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) y (hv hy) (hF y hyU)
    ((hz.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero) hi (fun i => (hdiag i).trans hbg)
    (hden'.trans hbV) hk hzB hfB hsRange.1 hsB (hρ'.trans hbW) (h₀'.trans hbW) (h₁'.trans hbW)
  let w := 4*chartFluxWeight c active scale hs z f y
  have hww : w₀≤w := original_flux_weight_lower c active scale ν floor hs z f y (ht hyU) hden hflo
  let p := LocalLpFreezing.classicalPrincipal A u y
  let H := ‖iteratedFDeriv ℝ 2 f y‖^2
  let S := ∑ i : Fin 3, (partialD i u y)^2
  have hsum : 0≤S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hH : 0≤H := sq_nonneg _
  have hraw : |w*p| ≤ 1+C*(1+‖_root_.gradient z y‖^2+H) :=
    (abs_le_sub_add_abs _ _).trans (add_le_add (herr.trans (min_le_right _ _)) hsrc)
  have hnum : w₀*|p|≤(7*C+1)*(1+H+S) := by
    apply (mul_le_mul_of_nonneg_right hww (abs_nonneg _)).trans
    rw [←abs_of_pos (hw0.trans_le hww),←abs_mul]
    apply hraw.trans
    have hdSq : ‖_root_.gradient z y‖^2≤2*S+6 := compare_squared_jets u z y hd
    nlinarith only [mul_nonneg hC (sub_nonneg.mpr hdSq),mul_nonneg hC hsum,mul_nonneg hC hH,hsum,hH]
  change |p|≤Q*(1+H)+Q*S
  rw [←mul_add]
  have heq : Q*(1+H+S)=(7*C+1)*(1+H+S)/w₀ := by dsimp only [Q]; ring
  rw [heq]
  exact (le_div_iff₀ hw0).mpr (by simpa only [mul_comm w₀] using hnum)

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_weak_second_approximation
