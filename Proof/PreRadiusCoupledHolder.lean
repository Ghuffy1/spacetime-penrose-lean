module
public import SecondAnalyticData
public import PreRadiusWeakHolder
public import TensorPathTrace
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- The weak second equation uses the scaled physical tensor. Its parameter is
chosen after the fixed geometry, Hölder exponent, and common constant. -/
theorem tensor_path_second_holder
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V⊆c.chart.target →
    ∃ γ > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (a s : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R)⊆U → closedBall center (2*R)⊆V →
      ∀ x∈ball center (R/32), ∀ y∈ball center (R/32), |z y-z x|≤C*dist y x^γ := by
  obtain ⟨F₀,hF₀,hfirstBound⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  let B := 4+|floor|+|ceiling|+G+Vmax+h+W+F₀
  have hb : 0≤B := by dsimp [B]; positivity
  have hbg : G≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hV,hh,hW,hF₀]
  have hbV : Vmax≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hh,hW,hF₀]
  have hbh : h≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hW,hF₀]
  have hbW : W≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hF₀]
  have hbF : F₀≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW]
  have hb4 : 4≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
  obtain ⟨κ,hκ,L,hL,hcoeff⟩ := uniform_original_second_coefficients (M:=M) scale floor ceiling ν B hs hν hb
  obtain ⟨Q,hQ,hsrc⟩ := uniform_original_coordinate_bulk (M:=M) scale δ τ ε size B hs hb penalty hp
  obtain ⟨e,he,r₀,hr₀,hholder⟩ := pre_radius_weak_second_holder (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hV hh κ L L Q B Q hκ hL hL hQ hb hQ
  let e' := min e (1/2)
  refine ⟨e',lt_min he (by norm_num),r₀,hr₀,?_⟩
  intro R hR hRR c data V hcV htV
  obtain ⟨γ,hγ,C,hC,heval⟩ := hholder R hR hRR c data V hcV htV
  refine ⟨γ,hγ,C,hC,?_⟩
  intro tensorParameter D F Z a s U center ρ P₀ P₁ f z hint hU ht hD hF hz ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom hOU hOV
  let O := ball center (R/16)
  let active := ProfileHomotopy.dataAt data tensorParameter
  let K := c.tensorInCoordinates active
  let A := originalSecondCoefficient c active scale hs f z
  let b := originalSecondDrift c active scale s hs f z K
  let S := canonicalCoordinateBulk c active scale s δ τ ε size hs f z K (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
  let H := fun y => c.volumeDensity active y*active.intrinsicTensorNormSq (active.hessianTensor F) (c.chart.symm y)
  have hsmall : closedBall center (R/16)⊆U := (closedBall_subset_closedBall (by linarith : R/16≤2*R)).trans hOU
  have sub : O⊆U := ball_subset_closedBall.trans hsmall
  have hgeom' (y) (hy : y∈U) : interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y :=
    ⟨(hgeom y hy).1.trans (min_le_left _ _),(hgeom y hy).2⟩
  have bound (y) (hy : y∈U) : ‖A y‖≤L ∧ (∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) ∧
      ‖b y‖≤L ∧ |z y|≤B ∧ |S y|≤Q*(1+‖_root_.gradient z y‖^2)+Q*H y := by
    obtain ⟨hm,_,hdiag,hden,hden',hflo,hceil,hK,_,_,_⟩ := trace_bounds_on_tensor_path c data
      tensorParameter scale floor ceiling M₀ G ν Vmax h e' τ hs z f y (hgeom y hy)
    have hnear := hm.trans (show e'≤1/2 from min_le_right _ _)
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
    obtain ⟨hpn,hpc,hd⟩ := hcoeff c active f z K s y (ht hy) hnear hden (hden'.trans hbV)
      hflo hceil hi hk hzB hfB hsB
    obtain ⟨hρ',h₀',h₁'⟩ := hweights y hy
    refine ⟨hpn,hpc,hd,hzB,?_⟩
    exact hsrc c active F z K s _ _ _ y (ht hy) (hF y hy) hi (fun i => (hdiag i).trans hbg)
      (hden'.trans hbV) hk hzB hfB hsB (hρ'.trans hbW) (h₀'.trans hbW) (h₁'.trans hbW)
  obtain ⟨drift,hDr,hA,hS,hH,hHm,hgrad,hw,heq⟩ := physical_second_analytic_data D c active F Z
    scale s δ τ ε size hs ρ P₀ P₁ penalty hsecond hint hU ht center (R/16) hsmall hD hF hz hρ h₀ h₁ hp
  have haeb := (ae_restrict_mem (μ:=volume) (s:=O) measurableSet_ball).mono (fun y hy => bound y (sub hy))
  have hresult := heval D F Z a τ U center hint hU ht hD hF hz ha hfirst hgeom' hOU hOV
    hH hHm A drift S hA (haeb.mono fun _ h => h.1) (haeb.mono fun _ h => h.2.1)
    hgrad hS hw heq (haeb.mono fun _ h => h.2.2.2.1) (haeb.mono fun _ h => h.2.2.2.2)
    (by filter_upwards [hDr,haeb] with y hDy hby; exact hDy ▸ hby.2.2.1)
  simpa only [show (R/16)/2=R/32 by ring] using hresult

/-- A physical solution of both original equations has a common interior Hölder
modulus for its second field. The source growth and all coordinate weak/PDE data
are derived inside the theorem. The constants precede both unknown fields. -/
theorem pre_radius_second_holder
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V⊆c.chart.target →
    ∃ γ > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a s : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R)⊆U → closedBall center (2*R)⊆V →
      ∀ x∈ball center (R/32), ∀ y∈ball center (R/32), |z y-z x|≤C*dist y x^γ := by
  obtain ⟨e,he,r₀,hr₀,hfamily⟩ := tensor_path_second_holder (M:=M) scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hM hG hν hV hh hW penalty hp
  refine ⟨e,he,r₀,hr₀,?_⟩
  intro R hR hRR c data V hcV htV
  obtain ⟨γ,hγ,C,hC,heval⟩ := hfamily R hR hRR c data V hcV htV
  refine ⟨γ,hγ,C,hC,?_⟩
  simpa only [tensor_path_zero] using heval 0

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_second_holder
#print axioms JSPPenrose.FixedAxisFreezing.pre_radius_second_holder


