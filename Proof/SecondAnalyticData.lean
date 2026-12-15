module
public import SecondWeakChart
public import SlopeMargin
import all ProofAffine.GradientAffine
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart GradientPhase
open EllipticPdes EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem chart_height_le_second_value (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0<scale) (f Z : SpatialPoint → ℝ) (x : SpatialPoint) (hx : x∈c.chart.target) :
    c.profileHeightInChart data scale hs Z f x ≤ Z x := by
  let G := (c.metricInCoordinates data x)⁻¹
  let j := joinChartJet (c.metricInCoordinates data) f Z x
  have hi := chart_slope_eq_coordinate_jet c data f Z x hx
  have ht : c.profileHeightInChart data scale hs Z f x = height G scale hs j := by
    unfold profileHeightInChart height; rw [hi]; rfl
  have he := height_eq_residual G scale hs j
  change height G scale hs j+Real.log (denominator G scale hs j)/8 = Z x at he
  have hd : 1≤denominator G scale hs j := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  rw [ht]
  linarith only [he,Real.log_nonneg hd]

theorem matrix_elementwise_norm_of_near {G : CovariantTensor} (hh : ‖Elliptic.matrixCLM G-1‖ ≤ 1/2) :
    ‖G‖≤2 := by
  have hn : ‖Elliptic.matrixCLM G‖≤2 := by
    simpa [sub_add_cancel] using (show ‖(Elliptic.matrixCLM G-1)+1‖≤2 from
      (norm_add_le _ _).trans (by have h1 : ‖(1:SpatialPoint →L[ℝ] SpatialPoint)‖≤1 := ContinuousLinearMap.norm_id_le; linarith))
  apply (Matrix.norm_le_iff (by norm_num : 0≤(2:ℝ))).2
  intro i j
  let e := EuclideanSpace.single j (1:ℝ)
  have he : ‖e‖=1 := by simp [e,EuclideanSpace.single]
  have hc : (Elliptic.matrixCLM G e) i=G i j := by change (G *ᵥ Pi.single j 1) i = G i j; simp
  rw [←hc]
  exact (PiLp.norm_apply_le _ _).trans (((Elliptic.matrixCLM G).le_opNorm _).trans (by simpa only [he,mul_one] using hn))

theorem memLp_on_inner_ball {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {U : Set SpatialPoint} {f : SpatialPoint → E} (hf : ContinuousOn f U)
    (center : SpatialPoint) (r : ℝ) (hc : closedBall center r ⊆ U) :
    MemLp f 2 (volume.restrict (ball center r)) := by
  let O := ball center r
  letI : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨C,hC⟩ := (isCompact_closedBall center r).exists_bound_of_continuousOn (hf.mono hc)
  exact (memLp_top_of_bound ((hf.mono (ball_subset_closedBall.trans hc)).aestronglyMeasurable measurableSet_ball)
    C ((ae_restrict_mem measurableSet_ball).mono fun y hy => hC y (ball_subset_closedBall hy))).mono_exponent le_top

theorem measurable_indicator_of_continuousOn {O : Set SpatialPoint} {f : SpatialPoint → ℝ}
    (hO : MeasurableSet O) (hf : ContinuousOn f O) : Measurable (O.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hO
  · convert (continuousOn_iff_continuous_domRestrict.mp hf).measurable using 1
    funext x
    exact Set.indicator_of_mem x.property f
  · convert (measurable_const (a := (0:ℝ)) : Measurable (fun _ : (Oᶜ : Set SpatialPoint) => (0:ℝ))) using 1
    funext x
    exact Set.indicator_of_notMem x.property f

/-- The L² drift embeds the continuous physical drift and, together with the
classical weak derivative, realizes the local analytic data required by the
second-equation regularity theorem. -/
theorem physical_second_analytic_data [T2Space M] (D : Set M) (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale s δ τ ε size : ℝ) (hs : 0<scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hweak : InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty)
    (hint : c.chart.source ⊆ (𝓡∂ 3).interior M)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U⊆c.chart.target)
    (center : SpatialPoint) (r : ℝ) (hc : closedBall center r⊆U)
    (hD : ∀ x∈U, c.chart.symm x∈interior D ∩ (𝓡∂ 3).interior M)
    (hF : ∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y))
    (hz : ContDiffOn ℝ 1 (Z ∘ c.chart.symm) U)
    (hρ : ContinuousOn (ρ ∘ c.chart.symm) U) (h₀ : ContinuousOn (P₀ ∘ c.chart.symm) U)
    (h₁ : ContinuousOn (P₁ ∘ c.chart.symm) U) (hp : Continuous penalty) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let K := c.tensorInCoordinates data
    let A := originalSecondCoefficient c data scale hs f z
    let B := originalSecondDrift c data scale s hs f z K
    let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z K (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
    let density := fun y => c.volumeDensity data y * data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
    let O := ball center r
    ∃ drift : Lp SpatialPoint 2 (volume.restrict O),
      (drift : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict O] B ∧
      AEStronglyMeasurable A (volume.restrict O) ∧ Integrable S (volume.restrict O) ∧
      Integrable density (volume.restrict O) ∧ Measurable (O.indicator density) ∧
      MemLp (_root_.gradient z) 2 (volume.restrict O) ∧
      HasWeakFDerivOn ⟨O,isOpen_ball⟩ z (fun y => innerSL ℝ (_root_.gradient z y)) volume ∧
      (∀ t : testFunctions O, (∫ y in O, inner ℝ (A y (_root_.gradient z y)+drift y)
        (_root_.gradient (t : SpatialPoint → ℝ) y))=∫ y in O, -S y*(t:SpatialPoint → ℝ) y) := by
  intro f z K A B S density O
  have hOU : O⊆U := ball_subset_closedBall.trans hc
  have hf : ContDiffOn ℝ 2 f U := fun y hy => (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (hF y hy)).contDiffWithinAt
  obtain ⟨hA,hB⟩ := original_second_coefficients_continuous c data scale s hs ho hu f z hf hz
  have hBm := memLp_on_inner_ball hB center r hc
  let drift := hBm.toLp B
  have hDr : (drift : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict O] B := hBm.coeFn_toLp
  have hK : ContinuousOn K U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => fun y hy =>
    (chart_prepared_tensor_regular c data y (hu hy) i k).continuousAt.continuousWithinAt
  have hS := canonical_coordinate_bulk_continuousOn c data scale s δ τ ε size hs ho hu f z K hf hz hK
    _ _ _ penalty hρ h₀ h₁ hp
  have hdens : ContinuousOn density U := ((c.volumeDensity_continuousOn data).mono hu).mul
    (GradientAffine.chart_hessian_energy_continuous c data F hu hF)
  have hg : ContinuousOn (_root_.gradient z) U := fun y hy =>
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (((hz.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
  refine ⟨drift,hDr,(hA.mono hOU).aestronglyMeasurable measurableSet_ball,
    ((hS.mono hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,
    ((hdens.mono hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,
    measurable_indicator_of_continuousOn measurableSet_ball (hdens.mono hOU),memLp_on_inner_ball hg center r hc,?_,?_⟩
  · have h := EllipticPdes.hasWeakFDerivOn_fderiv (Ω:=⟨O,isOpen_ball⟩) (μ:=volume) (hz.mono hOU)
    apply h.congr_ae Filter.EventuallyEq.rfl
    exact Eventually.of_forall fun y => by ext v; exact inner_gradient_left.symm
  · intro t
    apply Eq.trans _ (original_second_weak_on_ball D c data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty
      hweak hint ho hu center r hc (fun y hy => hD y (hOU hy)) hf hz t)
    apply integral_congr_ae
    filter_upwards [hDr] with y hy
    rw [hy]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_second_analytic_data
