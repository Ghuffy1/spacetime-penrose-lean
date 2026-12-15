module
public import ChartWithRemainder
public import JSPPenrose.LocalAxialRotation
import all RealChartResidualCorrection
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Metric Set TopologicalSpace CompactFlatHessian NormedSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem local_chart_aligned_budgeted_signed_remainder (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) :
    ∃ L ≥ (0:ℝ), ∀ ε : ℝ, 0<ε → ε≤1 →
      ∃ tolerance > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤tolerance → σ≤tolerance →
      let O := closedBall center R
      let I := closedBall center r
      let χ := axialCoefficient c data scale hs Z f
      let w := normalizedAffineError f p b σ
      let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
      let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
      let s := fun y => σ⁻¹*ordinarySource c data scale τ a hs Z f K y
      let res := fun y => principalValue B w y-s y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) →
      (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      let rotation := axisAligningIsometry (normalize v)
      BudgetedChartRemainder (rotation.symm center) r (spatialDirection 0)
        (w ∘ rotation) (χ ∘ rotation) (s ∘ rotation) ε S L := by
  obtain ⟨_,_,D,hD,hfreeze⟩ := local_chart_freezing_from_values (M:=M) center hr hrR hℓ hℓ₁ hS
  let L := Real.sqrt D + ((2*Real.pi)^2 : ℝ)⁻¹ * (2*Real.pi)
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  intro ε hε hε₁
  obtain ⟨ξ,hξ,hsmall⟩ := small_real_axial_solution hℓ hℓ₁ hε
  obtain ⟨t,ht,hresidual⟩ := local_chart_uniform_squared_residual_from_values (M:=M)
    center hr hrR hℓ hℓ₁ hS hξ
  refine ⟨t,ht,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ het hσt
    O I χ w v B s res hmetric hlow hflat hsBd htrace
  let rotation := axisAligningIsometry (normalize v)
  let J := closedBall (rotation.symm center) r
  let domain := rotation ⁻¹' U
  let χ' := χ ∘ rotation
  let w' := w ∘ rotation
  let s' := s ∘ rotation
  let res' := fun y => principalValue (fun z => axialPrincipalMatrix (χ' z) (spatialDirection 0)) w' y - s' y
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hIU := hIO.trans hOU
  have hm := rotation.measurePreserving.restrict_preimage_emb rotation.toHomeomorph.measurableEmbedding I
  have hpre : rotation ⁻¹' I = J := rotation.preimage_closedBall center r
  rw [hpre] at hm
  have hj (y : SpatialPoint) (hy : y ∈ J) : rotation y ∈ I := by
    change y ∈ rotation ⁻¹' I
    rwa [hpre]
  have hnorm : ‖v‖ = ‖p‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map p
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; linarith only [hp])
  have hd := norm_normalize hne
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  have hloc : ContDiffOn ℝ 2 w' domain := hw.comp rotation.contDiff.contDiffOn (fun _ h => h)
  have heq (y : SpatialPoint) (hy : y ∈ J) : res' y = res (rotation y) := by
    exact congrArg (fun t => t-s (rotation y)) (LocalAxis.axial_principal_value_aligned_pullback
      χ (normalize v) hd w y (hw.contDiffAt (ho.mem_nhds (hIU (hj y hy)))))
  obtain ⟨hmem,hresBound⟩ := hresidual c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ het hσt
    hmetric hlow hflat hsBd htrace
  have hae : res' =ᵐ[volume.restrict J] (res ∘ rotation) :=
    (ae_restrict_mem isClosed_closedBall.measurableSet).mono fun y hy => heq y hy
  have hmem' : MemLp res' 2 (volume.restrict J) :=
    (memLp_congr_ae hae).mpr (hmem.comp_measurePreserving hm)
  have hres' : (∫ y in J, res' y^2) ≤ ξ := by
    calc
      _ = ∫ y in J, (res (rotation y))^2 :=
        integral_congr_ae (hae.mono fun y h => congrArg (fun t : ℝ => t^2) h)
      _ = ∫ y in I, res y^2 := hm.integral_comp rotation.toHomeomorph.measurableEmbedding (fun y => res y^2)
      _ ≤ _ := hresBound
  have hχc := (chart_axial_continuous c data scale hs ho hu hZ hf).1
  have hχ' : ContinuousOn χ' J := hχc.comp rotation.continuous.continuousOn (fun y hy => hIU (hj y hy))
  have hcorr := hsmall J isClosed_closedBall.measurableSet (spatialDirection 0) (by simp [spatialDirection])
    χ' res' (hχ'.aestronglyMeasurable isClosed_closedBall.measurableSet)
    (fun y hy => ⟨hlow _ (hIO (hj y hy)), (chart_axial_factorization c data scale hs Z f _
      (hu (hIU (hj y hy)))).2.1⟩) hmem' hres'
  have hgrad := (hfreeze c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ
    hmetric hlow hflat hsBd htrace).2.1
  have hnormGrad (x : SpatialPoint) : ‖gradient w' x‖ = ‖gradient w (rotation x)‖ := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (w ∘ rotation.toContinuousLinearEquiv) x‖ = _
    rw [rotation.toContinuousLinearEquiv.comp_right_fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _
  have hgrad' : (∫ x in J, ‖gradient w' x‖^2) ≤ D := by
    simp_rw [hnormGrad]
    exact (hm.integral_comp rotation.toHomeomorph.measurableEmbedding (fun x => ‖gradient w x‖^2)).le.trans hgrad
  obtain ⟨q,correction,first,second,hq,hc,hcont,hpt,happrox,hweak,hweak2,hl1,hl2,
    ⟨G,hG,hG0,hGj,hGb⟩,hEq,hbound⟩ :=
    RealChartCorrection.signed_remainder (ho.preimage rotation.continuous)
      (fun x hx => hIU (hj x hx)) hloc (spatialDirection 0)
      (fun x hx => hsBd _ (hIO (hj x (ball_subset_closedBall hx)))) hcorr
  obtain ⟨hg₁,hg₂⟩ := hGb D hgrad'
  have hL : Real.sqrt D + ((2*Real.pi)^2 : ℝ)⁻¹ * ((2*Real.pi)*ε) ≤ L := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left hε₁ (by positivity)).trans_eq (mul_one _)
  exact ⟨q,correction,first,second,hq,hc,hcont,hpt,happrox,hweak,hweak2,hl1,hl2,
    ⟨G,hG,hG0,hGj,fun i => (hg₁ i).trans hL,hg₂.trans (mul_le_mul_of_nonneg_left hL (by norm_num))⟩,hEq,hbound⟩

end JSPPenrose.FixedAxisFreezing
