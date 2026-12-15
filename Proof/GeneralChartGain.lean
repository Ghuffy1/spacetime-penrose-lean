module
public import ChartAffineGain
public import BudgetedGradientHolder
public import JSPPenrose.AlignedChartRemainder
import all Freezing.FromValues
import all ProofAffine.GradientAffine

/-! One centered affine improvement for an arbitrary incoming slope in the actual chart. -/
@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian TopologicalSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem transport_normalized_gain_through_isometry
    (E : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint) (w : SpatialPoint → ℝ)
    {ρ β : ℝ} (m : SpatialPoint →L[ℝ] ℝ) (k : ℝ) (hm : ‖m‖≤4/ρ)
    (herr : ∀ x ∈ closedBall (0:SpatialPoint) ρ, |(w ∘ E) x-(m x+k)| ≤ ρ^(1+β)) :
    ∃ n : SpatialPoint →L[ℝ] ℝ, ‖n‖≤4/ρ ∧
      ∀ x ∈ closedBall (0:SpatialPoint) ρ, |w x-(n x+k)| ≤ ρ^(1+β) := by
  let n := m.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hn : ‖n‖≤‖m‖ := by
    apply n.opNorm_le_bound (norm_nonneg _)
    intro x
    change ‖m (E.symm x)‖ ≤ _
    simpa only [E.symm.norm_map] using m.le_opNorm (E.symm x)
  refine ⟨n,hn.trans hm,?_⟩
  intro x hx
  have hp : E.symm x ∈ closedBall (0:SpatialPoint) ρ := by
    simpa only [mem_closedBall,dist_zero_right,E.symm.norm_map] using hx
  change |w x - (m (E.symm x) + k)| ≤ _
  simpa only [Function.comp_apply,E.apply_symm_apply] using herr (E.symm x) hp

theorem local_chart_affine_improvement {ℓ S : ℝ} (hℓ : 0<ℓ) (hℓ1 : ℓ≤1) (hS : 0≤S) :
    ∃ β > (0:ℝ), β<1 ∧ ∃ ρ > (0:ℝ), ρ<1/16 ∧ ∃ δ > (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall 0 1 ⊆ U → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤δ → σ≤δ →
      let O := closedBall (0:SpatialPoint) 1
      let χ := axialCoefficient c data scale hs Z f
      let s := fun y => σ⁻¹ * ordinarySource c data scale τ a hs Z f K y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) → (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      ∃ (p' : SpatialPoint →L[ℝ] ℝ) (b' : ℝ), 1/4≤‖p'‖ ∧ ‖p'-p‖+|b'-b| ≤ (4/ρ+2)*σ ∧
        ∀ x ∈ closedBall (0:SpatialPoint) ρ, |f x - (p' x + b')| ≤ σ*ρ^(1+β) := by
  let r := (1/2 : ℝ)
  have hr : 0<r := by norm_num [r]
  have hr1 : r<1 := by norm_num [r]
  obtain ⟨L,hL,hbudget⟩ := local_chart_aligned_budgeted_signed_remainder (M:=M) 0 hr.le hr1 hℓ hℓ1 hS
  obtain ⟨R,hR,hRr,α,hα,C,hC,hholder⟩ := exists_holder_remainder_of_coordinate_budget (r:=r) (ℓ:=ℓ) (S:=S) (L:=L) 0 hr hℓ hS hL
  let cscale := ((2*Real.pi)^2 : ℝ)⁻¹
  have hcscale : 0≤cscale := by dsimp only [cscale]; positivity
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρR,ε,hε,hε1,hgain⟩ := FixedAxis.exists_affine_gain_scales hR hα hC hcscale
  obtain ⟨tol,htol,hcorrect⟩ := hbudget ε hε hε1
  let δ := min tol (ρ/16)
  refine ⟨β,hβ,hβ1,ρ,hρ,hρ16,δ,lt_min htol (by positivity),?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp0 hσ he heℓ heδ hσδ O χ s hmetric hlow hflat hsBd htrace
  let w := normalizedAffineError f p b σ
  let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
  let E := axisAligningIsometry (normalize v)
  have hcor := hcorrect c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp0 hσ he heℓ
    (heδ.trans (min_le_left _ _)) (hσδ.trans (min_le_left _ _)) hmetric hlow hflat hsBd htrace
  change BudgetedChartRemainder (E.symm 0) r (spatialDirection 0) (w ∘ E) (χ ∘ E) (s ∘ E) ε S L at hcor
  rw [map_zero] at hcor
  have hEO (x : SpatialPoint) (hx : x ∈ ball (0:SpatialPoint) r) : E x ∈ O := by
    apply closedBall_subset_closedBall hr1.le
    apply ball_subset_closedBall
    simpa only [mem_ball,dist_zero_right,E.norm_map] using hx
  have hχc := (chart_axial_continuous c data scale hs ho hu hZ hf).1
  have hcm : AEStronglyMeasurable (χ ∘ E) (volume.restrict (ball 0 r)) :=
    (hχc.comp E.continuous.continuousOn (fun x hx => hOU (hEO x hx))).aestronglyMeasurable isOpen_ball.measurableSet
  have hcr (x : SpatialPoint) (hx : x ∈ ball 0 r) : ℓ≤(χ ∘ E) x ∧ (χ ∘ E) x≤1 :=
    ⟨hlow (E x) (hEO x hx), (chart_axial_factorization c data scale hs Z f (E x) (hu (hOU (hEO x hx)))).2.1⟩
  obtain ⟨q,hclose,hqC,hh⟩ := hholder ε hε1 0 (w ∘ E) (χ ∘ E) (s ∘ E) hcm
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx => hcr x hx) hcor
  have hval (x : SpatialPoint) (hx : x ∈ closedBall (0:SpatialPoint) ρ) : |(w ∘ E) x|≤1 := by
    have hER : E x ∈ closedBall (0:SpatialPoint) ρ := by simpa only [mem_closedBall,dist_zero_right,E.norm_map] using hx
    exact normalizedAffineError_value_bound f p b hσ (E x) (hflat _ (closedBall_subset_closedBall (by linarith : ρ≤1) hER))
  obtain ⟨m,k,hm,hk,herr⟩ := FixedAxis.uniform_affine_approximation_of_close_holder_remainder hα hC hβ hρ
    (by linarith) hρR hgain hqC hh hclose hval
  obtain ⟨n,hn,hw⟩ := transport_normalized_gain_through_isometry E w m k hm herr
  exact lift_normalized_affine_gain hρ hσ (hσδ.trans (min_le_right _ _)) f p n b k hp0 hn hk hw
end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.local_chart_affine_improvement
