module
public import ScreenedAffineGain
public import ChartFreezing
import all ChartFreezing
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

/-! One affine-improvement step of the original chart equation when the incoming slope is aligned. -/
@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian TopologicalSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem lift_normalized_affine_gain {ρ β σ : ℝ} (hp : 0<ρ) (hσ : 0<σ) (hc : σ≤ρ/16)
    (f : SpatialPoint → ℝ) (p m : SpatialPoint →L[ℝ] ℝ) (b k : ℝ)
    (hp0 : 1/2 ≤ ‖p‖) (hm : ‖m‖≤4/ρ) (hk : |k|≤2)
    (herr : ∀ x ∈ closedBall (0:SpatialPoint) ρ,
      |normalizedAffineError f p b σ x - (m x + k)| ≤ ρ^(1+β)) :
    ∃ (p' : SpatialPoint →L[ℝ] ℝ) (b' : ℝ), 1/4≤‖p'‖ ∧ ‖p'-p‖+|b'-b| ≤ (4/ρ+2)*σ ∧
      ∀ x ∈ closedBall (0:SpatialPoint) ρ, |f x - (p' x + b')| ≤ σ*ρ^(1+β) := by
  let p' := p+σ•m
  let b' := b+σ*k
  have hstep : ‖p'-p‖ ≤ σ*(4/ρ) := by
    simpa only [p',add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hσ.le] using
      mul_le_mul_of_nonneg_left hm hσ.le
  have hsmall : σ*(4/ρ)≤1/4 := by rw [← mul_div_assoc,div_le_iff₀ hp]; linarith
  have hmin : 1/4≤‖p'‖ := by
    have ht := norm_sub_norm_le p p'
    rw [norm_sub_rev] at ht
    linarith
  refine ⟨p',b',hmin,?_,?_⟩
  · have hb : |b'-b| ≤ σ*2 := by
      simpa only [b',add_sub_cancel_left,abs_mul,abs_of_pos hσ] using mul_le_mul_of_nonneg_left hk hσ.le
    linarith
  · intro x hx
    have hi : f x-(p' x+b') = σ * (normalizedAffineError f p b σ x-(m x+k)) := by
      simp only [p',b',ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,normalizedAffineError]
      field_simp [hσ.ne'] <;> ring
    rw [hi,abs_mul,abs_of_pos hσ]
    exact mul_le_mul_of_nonneg_left (herr x hx) hσ.le

theorem local_chart_affine_improvement_aligned {ℓ S : ℝ} (hℓ : 0<ℓ) (hℓ1 : ℓ≤1) (hS : 0≤S) :
    ∃ β > (0:ℝ), β<1 ∧ ∃ ρ > (0:ℝ), ρ<1/16 ∧ ∃ δ > (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ) (axis : Fin 3),
      IsOpen U → U ⊆ c.chart.target → closedBall 0 1 ⊆ U → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤δ → σ≤δ →
      normalize ((InnerProductSpace.toDual ℝ SpatialPoint).symm p) = spatialDirection axis →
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
  obtain ⟨_,_,D,_,freeze⟩ := local_chart_freezing_from_values (M:=M) 0 hr.le hr1 hℓ hℓ1 hS
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρr,ε,hε,hε1,hgain⟩ := exists_coordinate_axis_affine_gain (D:=D) hr hℓ hS
  obtain ⟨tol,htol,correct⟩ := local_chart_small_real_weak_jet_correction (M:=M) 0 hr.le hr1 hℓ hℓ1 hS hε
  let δ := min tol (ρ/16)
  refine ⟨β,hβ,hβ1,ρ,hρ,hρ16,δ,lt_min htol (by positivity),?_⟩
  intro c data scale τ a hs Z f K U p b σ e axis ho hu hOU hZ hf hp0 hσ he heℓ heδ hσδ haxis O χ s
    hmetric hlow hflat hsBd htrace
  let w := normalizedAffineError f p b σ
  have hIO : closedBall (0:SpatialPoint) r ⊆ O := closedBall_subset_closedBall hr1.le
  have hIU := hIO.trans hOU
  have hbo : ball (0:SpatialPoint) r ⊆ O := ball_subset_closedBall.trans hIO
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  obtain ⟨hχ,hA⟩ := chart_axial_continuous c data scale hs ho hu hZ hf
  let A := FixedProfileJet.chartHeightAxial c data scale hs Z f
  have hclass (y : SpatialPoint) (hy : y ∈ O) : principalValue A w y=s y := by
    have hsrc := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (hu (hOU hy))
      (hf.contDiffAt (ho.mem_nhds (hOU hy))) (htrace y hy)
    exact (normalized_principal_at A ho hf (hOU hy) p b σ).trans (congrArg (σ⁻¹*·) hsrc)
  have hsc : ContinuousOn s O := (principal_continuous_local ho hw hOU (fun i j => (hA i j).mono hOU)).congr
    (fun y hy => (hclass y hy).symm)
  have hcor := correct c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp0 hσ he heℓ
    (heδ.trans (min_le_left _ _)) (hσδ.trans (min_le_left _ _)) hmetric hlow hflat hsBd htrace
  dsimp only at hcor
  rw [haxis] at hcor
  have hgrad := (freeze c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp0 hσ he heℓ
    hmetric hlow hflat hsBd htrace).2.1
  obtain ⟨m,k,hm,hk,herr⟩ := hgain axis U w χ s ho hIU hw
    (fun x hx => normalizedAffineError_value_bound f p b hσ x (hflat x (hIO hx))) hgrad
    ((hχ.mono (hbo.trans hOU)).aestronglyMeasurable isOpen_ball.measurableSet)
    (fun x hx => ⟨hlow x (hbo hx), (chart_axial_factorization c data scale hs Z f x (hu (hOU (hbo hx)))).2.1⟩)
    ((hsc.mono hbo).aestronglyMeasurable isOpen_ball.measurableSet) (fun x hx => hsBd x (hbo hx)) hcor
  exact lift_normalized_affine_gain hρ hσ (hσδ.trans (min_le_right _ _)) f p m b k hp0 hm hk herr
end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.local_chart_affine_improvement_aligned
