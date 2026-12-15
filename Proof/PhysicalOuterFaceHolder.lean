module
public import OuterFaceHolder
public import PhysicalHalfSource
public import SecondAnalyticData
import all ProofAffine.GradientAffine
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Matrix Manifold SmoothCoordinateChart FixedProfileJet NeumannReflection
open FlatDirichlet CoupledWarp
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- Upper interior tests for the original second equation on a truncated outer chart. -/
theorem original_second_weak_on_outer_halfball
    (D : Set M) (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale s δ τ ε size : ℝ) (hs : 0<scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hweak : InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U⊆c.chart.target)
    (r : ℝ) (hc : closedBall (0:SpatialPoint) r⊆U)
    (hD : ∀ y∈ball (0:SpatialPoint) r ∩ upperHalfSpace 0, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M)
    (hf : ContDiffOn ℝ 2 (F ∘ c.chart.symm) U) (hz : ContDiffOn ℝ 1 (Z ∘ c.chart.symm) U) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let K := c.tensorInCoordinates data
    let A := originalSecondCoefficient c data scale hs f z
    let b := originalSecondDrift c data scale s hs f z K
    let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z K (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
    let O := ball (0:SpatialPoint) r ∩ upperHalfSpace 0
    ∀ t : SpatialPoint → ℝ, IsTestFn O t →
      (∫ y in O, inner ℝ (A y (_root_.gradient z y)+b y) (_root_.gradient t y)) = ∫ y in O, -S y*t y := by
  intro f z K A b S O t ht
  let W := (𝓡∂ 3).interior M
  have hW : IsOpen W := (𝓡∂ 3).isOpen_interior (M:=M) (n:=∞) (by simp)
  let c' : SmoothCoordinateChart M := {
    chart := c.chart.restrOpen W hW
    chart_smooth := c.chart_smooth.mono inter_subset_left
    inverse_smooth := c.inverse_smooth.mono inter_subset_left }
  have hint (x : M) (hx : x∈c'.chart.source) : (𝓡∂ 3).IsInteriorPoint x := hx.2
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)
  have sub : O⊆U := inter_subset_left.trans (ball_subset_closedBall.trans hc)
  have htar : O⊆c'.chart.target := fun y hy => ⟨hu (sub hy),(hD y hy).2⟩
  have key := hweak c' hint O hO htar hD t ht.1 ht.2.1 ht.2.2
  obtain ⟨hA,hb⟩ := original_second_coefficients_continuous c data scale s hs ho hu f z hf hz
  have hg : ContinuousOn (_root_.gradient z) U := fun y hy =>
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (((hz.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
  let flux := fun y => A y (_root_.gradient z y)+b y
  have hflux : ContinuousOn flux U := (hA.clm_apply hg).add hb
  have hi (i : SpatialIndex) (_ : i∈Finset.univ) :
      IntegrableOn (fun y => flux y i * partialDerivative i t y) O volume := by
    have hc' : ContinuousOn (fun y => flux y i) U := (EuclideanSpace.proj i).continuous.comp_continuousOn hflux
    have ht' : Continuous (partialDerivative i t) := (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (((hc'.mul ht'.continuousOn).mono hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (inter_subset_left.trans ball_subset_closedBall)
  calc
    _ = ∫ y in O, ∑ i, flux y i*partialDerivative i t y := by
      apply setIntegral_congr_fun hO.measurableSet
      intro y _
      simp only [flux,PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply,mul_comm]
    _ = ∑ i, ∫ y in O, flux y i*partialDerivative i t y := integral_finsetSum _ hi
    _ = _ := by
      apply Eq.trans _ key
      apply Finset.sum_congr rfl
      intro i _
      exact setIntegral_congr_fun hO.measurableSet (fun y hy => congrArg (fun v : ℝ => v*partialDerivative i t y)
        (original_second_flux_component c data scale s hs f z K y (hu (sub hy)) i))

/-- On each constant-Dirichlet outer face of the doubled problem, both original equations imply a uniform up-to-face Hölder bound for the physical second field. -/
theorem outer_second_holder_of_physical_equations
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V⊆c.chart.target →
    ∃ e > (0:ℝ), ∃ γ > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a s : ℝ) (U : Set SpatialPoint) (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let O := U ∩ upperHalfSpace 0
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U → closedBall (0:SpatialPoint) (2*R)⊆V →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 z U →
      (∀ y∈U, y 0=0 → f y=0 ∧ z y=0) → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈O, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ x∈upperClosedBall (R/1024), ∀ y∈upperClosedBall (R/1024), |z y-z x|≤C*dist y x^γ := by
  classical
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

  obtain ⟨r₀,hr₀,hfirstMass⟩ := first_trace_source_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hV hh
  refine ⟨min 1 r₀,lt_min zero_lt_one hr₀,?_⟩
  intro R hR hRR c data V hcV htV
  have hR1 := hRR.trans (min_le_left _ _)
  obtain ⟨e,he,α,hα,E,hE,_,_,mass⟩ := hfirstMass R hR (hRR.trans (min_le_right _ _)) c data V hcV htV
  let e' := min e (1/2)
  let β := min (2*α) 1
  have hβ : 0<β := lt_min (by positivity) zero_lt_one
  let r := R/256
  have hr : 0<r := by dsimp only [r]; positivity
  obtain ⟨γ,hγ,C,hC,reg⟩ := OuterFace.natural_growth_dirichlet_holder
    (R/64) (Q*E) β κ L L Q B r (by positivity) (by linarith) (by positivity) hβ
    ((min_le_right _ _).trans (by norm_num)) hκ hL hL hQ hb hr (by dsimp only [r]; linarith)
  refine ⟨e',lt_min he (by norm_num),γ,hγ,C,hC,?_⟩
  intro D F Z a s U ρ P₀ P₁ f z Upos hU ht hOU hOV hD hF hf hz htrace ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom
  let half := upperHalfSpace (0:SpatialIndex)
  let O := ball (0:SpatialPoint) r ∩ half
  have hhalf : MeasurableSet half := measurableSet_upperHalfSpace 0
  have hO : MeasurableSet O := measurableSet_ball.inter hhalf
  have hsmall : closedBall (0:SpatialPoint) r⊆U := (closedBall_subset_closedBall (by dsimp only [r]; linarith : r≤2*R)).trans hOU
  have hsU : ball (0:SpatialPoint) r⊆U := ball_subset_closedBall.trans hsmall
  have sub : O⊆Upos := inter_subset_inter_left _ hsU
  have hz1 : ContDiffOn ℝ 1 z U := hz.of_le (by norm_num)
  let K := c.tensorInCoordinates data
  let A := originalSecondCoefficient c data scale hs f z
  let b := originalSecondDrift c data scale s hs f z K
  let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z K (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
  let H := fun y => c.volumeDensity data y*data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)

  have bound (y) (hyp : y∈O) : ‖A y‖≤L ∧ (∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) ∧
      ‖b y‖≤L ∧ |z y|≤B ∧ |S y|≤Q*(1+‖_root_.gradient z y‖^2)+Q*H y := by
    have hy : y∈U := (sub hyp).1
    obtain ⟨hm,_,hdiag,hden,hden',hflo,hceil,hK,_,_,_⟩ := hgeom y hy (show 0<y 0 from hyp.2).le
    have hnear := hm.trans (show e'≤1/2 from min_le_right _ _)
    have hi := (matrix_elementwise_norm_of_near hnear).trans (show (2:ℝ)≤B by linarith only [hb4])
    have hk : ‖K y‖≤B := (Matrix.norm_le_iff hb).2 (fun i j => (hK i j).trans hbh)
    have hbelow := hflo.trans (chart_height_le_second_value c data scale hs f z y (ht hy))
    have hzB : |z y|≤B := by
      apply abs_le.mpr
      dsimp only [B]
      constructor
      · linarith only [neg_abs_le floor,hbelow,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
      · linarith only [le_abs_self ceiling,hceil,abs_nonneg floor,hG,hV,hh,hW,hF₀]
    have hfB := (hfirstBound c data z f y (ht hy) hnear hflo hceil).trans hbF
    have hsB : |s|≤B := by rw [abs_of_nonneg hsRange.1]; exact hsRange.2.trans hb4
    obtain ⟨hpn,hpc,hd⟩ := hcoeff c data f z K s y (ht hy) hnear hden (hden'.trans hbV)
      hflo hceil hi hk hzB hfB hsB
    obtain ⟨hρ',h₀',h₁'⟩ := hweights y (sub hyp)
    refine ⟨hpn,hpc,hd,hzB,?_⟩
    exact hsrc c data F z K s _ _ _ y (ht hy) (hF y (sub hyp)) hi (fun i => (hdiag i).trans hbg)
      (hden'.trans hbV) hk hzB hfB hsB (hρ'.trans hbW) (h₀'.trans hbW) (h₁'.trans hbW)

  have Hpos (x : SpatialPoint) (hx : x∈U) : 0≤H x := mul_nonneg (c.volumeDensity_pos data (ht hx)).le (data.intrinsicTensorNormSq_nonneg _ _)
  obtain ⟨hA,hb'⟩ := original_second_coefficients_continuous c data scale s hs hU ht f z hf hz1
  have hK : ContinuousOn K U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => fun y hy =>
    (chart_prepared_tensor_regular c data y (ht hy) i k).continuousAt.continuousWithinAt
  have hS := canonical_coordinate_bulk_continuousOn c data scale s δ τ ε size hs hU ht f z K hf hz1 hK
    _ _ _ penalty hρ h₀ h₁ hp
  have hg : ContinuousOn (_root_.gradient z) U := fun y hy =>
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (((hz1.contDiffAt (hU.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
  have hH : ContinuousOn H O := ((c.volumeDensity_continuousOn data).mono (fun _ hy => ht (sub hy).1)).mul
    (GradientAffine.chart_hessian_energy_continuous c data F (fun _ hy => ht (sub hy).1) (fun _ hy => hF _ (sub hy)))
  have weak := original_second_weak_on_outer_halfball D c data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty
    hsecond hU ht r hsmall (fun _ hy => hD _ (sub hy)) hf hz1
  have hgeo (y : SpatialPoint) (hy : y∈U) (hn : 0≤y 0) :
      interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y :=
    ⟨(hgeom y hy hn).1.trans (min_le_left _ _),(hgeom y hy hn).2⟩
  have hmass := mass D F Z a τ 0 U hU ht hOU hOV hD hF hz1 hf ha hfirst (fun y hy hn => (htrace y hy hn).1) hgeo
  have unscaled (x : SpatialPoint) (hx : x∈upperClosedBall (R/32)) (t : ℝ) (ht' : 0<t) (htR : t≤R/32) :
      (∫⁻ y in closedBall x t ∩ half, ENNReal.ofReal (H y))≤ENNReal.ofReal (E*t^(1+2*α)) := by
    have m := (hmass x hx t ht' htR).1
    change ((volume.withDensity (fun y => ENNReal.ofReal (H y))).restrict half) (closedBall x t) ≤ _ at m
    rwa [Measure.restrict_apply isClosed_closedBall.measurableSet,withDensity_apply _ (isClosed_closedBall.measurableSet.inter hhalf)] at m
  have zero : (0:SpatialPoint)∈upperClosedBall (R/32) := ⟨mem_closedBall.mpr (by simp; positivity),by simp⟩
  have hHint : IntegrableOn H O volume := by
    refine ⟨hH.aestronglyMeasurable hO,(hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hO).mono fun x hx => Hpos x (sub hx).1)).mpr ?_⟩
    exact ((lintegral_mono_set (inter_subset_inter_left half (ball_subset_closedBall (x:=0) (ε:=r)))).trans
      (unscaled 0 zero r hr (by dsimp only [r]; linarith))).trans_lt ENNReal.ofReal_lt_top
  have scaled (x : SpatialPoint) (hx : x∈O) (t : ℝ) (ht' : 0<t) (htR : t≤2*(R/64)) :
      (∫⁻ y in closedBall x t ∩ half, ENNReal.ofReal (Q*H y))≤ENNReal.ofReal ((Q*E)*t^(1+β)) := by
    have hx' : x∈upperClosedBall (R/32) :=
      ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp only [r]; linarith : r≤R/32))) hx.1,
        (show 0<x 0 from hx.2).le⟩
    simp_rw [ENNReal.ofReal_mul hQ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ENNReal.ofReal Q*ENNReal.ofReal (E*t^(1+2*α)) := mul_le_mul_of_nonneg_left (unscaled x hx' t ht' (by linarith)) bot_le
      _ = ENNReal.ofReal (Q*(E*t^(1+2*α))) := (ENNReal.ofReal_mul hQ).symm
      _ ≤ _ := by
        rw [←mul_assoc]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht' (by linarith) (by
          have := min_le_left (2*α) 1; dsimp only [β]; linarith)) (mul_nonneg hQ hE)
  have hmeas : Measurable (O.indicator A) := by
    apply measurable_of_restrict_of_restrict_compl hO
    · convert (continuousOn_iff_continuous_domRestrict.mp (hA.mono (fun _ hy => (sub hy).1))).measurable using 1
      funext y
      exact indicator_of_mem y.property A
    · convert (measurable_const (a := (0:SpatialPoint →L[ℝ] SpatialPoint)) :
        Measurable (fun _ : (Oᶜ : Set SpatialPoint) => (0:SpatialPoint →L[ℝ] SpatialPoint))) using 1
      funext y
      exact indicator_of_notMem y.property A
  have hmon := Measure.restrict_mono (μ:=volume) (ν:=volume) (show O⊆ball (0:SpatialPoint) r from inter_subset_left) le_rfl
  have res := reg A b z S (fun y => Q*H y) (hz.mono hsU) (fun x hx hn => (htrace x (hsU hx) hn).2) hmeas
    ((memLp_on_inner_ball hb' 0 r hsmall).mono_measure hmon)
    ((memLp_on_inner_ball hg 0 r hsmall).mono_measure hmon)
    ((memLp_on_inner_ball hS 0 r hsmall).mono_measure hmon) (hHint.const_mul Q)
    (measurable_indicator_of_continuousOn hO (continuousOn_const.mul hH))
    (fun y hy => by
      obtain ⟨h1,h2,h3,h4,h5⟩ := bound y hy
      exact ⟨h1,h2,h3,h4,mul_nonneg hQ (Hpos _ (sub hy).1),h5⟩) weak scaled
  have hinc : closedBall (0:SpatialPoint) (R/1024)⊆ball 0 (r/2) :=
    closedBall_subset_ball (by dsimp only [r]; linarith)
  intro x hx y hy
  exact res x (hinc hx.1) hx.2 y (hinc hy.1) hy.2

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.outer_second_holder_of_physical_equations



