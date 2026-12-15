module

public import JSPPenrose.LocalC2HigherMoment
public import ChartFreezing
import all ChartFreezing
public import PowerFreezing
import all PowerFreezing
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem local_chart_hessian_moment_from_values (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) :
    ∃ β > (0:ℝ), ∃ momentBound ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 →
      let O := closedBall center R
      let I := closedBall center r

      let χ := axialCoefficient c data scale hs Z f
      let w := normalizedAffineError f p b σ
      let s := fun y => σ⁻¹*ordinarySource c data scale τ a hs Z f K y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) →
      (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      (∫ y in I, hessianMagnitude w y^(2+β)) ≤ momentBound := by
  let d := 1-ℓ/2
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hℓ₁]
  have hd' : d < 1 := by dsimp only [d]; linarith only [hℓ]
  obtain ⟨β,hβ,momentBound,hbound,hm⟩ := local_cordes_higher_moment 3 d (by norm_num) hd hd' center
    (amplitude:=1) (sourceBound:=S) hr hrR (by norm_num) hS
  refine ⟨β,hβ,momentBound,hbound,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ O I χ w s hmetric hlow hflat hsBd htrace
  let A : TensorField := FixedProfileJet.chartHeightAxial c data scale hs Z f
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  obtain ⟨hχ,hA⟩ := chart_axial_continuous c data scale hs ho hu hZ hf
  have hA₁ (i j : SpatialIndex) : ContinuousOn (fun y => A y i j) O := (hA i j).mono hOU
  let A' : TensorField := fun y i j => O.indicator (fun x => A x i j) y
  have hAe (y : SpatialPoint) (hy : y ∈ O) : A' y = A y := by ext i j; exact indicator_of_mem hy _
  have hAm (i j : SpatialIndex) : AEStronglyMeasurable (fun y => A' y i j) volume :=
    (aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((hA₁ i j).aestronglyMeasurable isClosed_closedBall.measurableSet)
  have hclass (y : SpatialPoint) (hy : y ∈ O) : principalValue A w y=s y := by
    have hsrc := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (hu (hOU hy))
      (hf.contDiffAt (ho.mem_nhds (hOU hy))) (htrace y hy)
    exact (normalized_principal_at A ho hf (hOU hy) p b σ).trans (congrArg (σ⁻¹ * ·) hsrc)
  have hclass' (y : SpatialPoint) (hy : y ∈ O) : principalValue A' w y=s y := by
    simpa only [principalValue,hAe y hy] using hclass y hy
  have hsc : ContinuousOn s O := (principal_continuous_local ho hw hOU hA₁).congr (fun y hy => (hclass y hy).symm)
  have hf' (y : SpatialPoint) (hy : y ∈ O) : |w y| ≤ 1 := normalizedAffineError_value_bound f p b hσ y (hflat y hy)
  have hdef (y : SpatialPoint) (hy : y ∈ O) : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (A' y i j - (1:CovariantTensor) i j)^2) ≤ d^2 := by
    obtain ⟨_,hc,ha⟩ := chart_axial_factorization c data scale hs Z f y (hu (hOU hy))
    rw [hAe y hy]
    change (∑ i : SpatialIndex, ∑ j : SpatialIndex, ((fun i j => FixedProfileJet.chartHeightAxial c data scale hs Z f y i j) i j-(1:CovariantTensor) i j)^2) ≤ _
    simp_rw [ha]
    exact metric_axial_cordes_defect_le _ _ ℓ hℓ (hlow y hy) hc _ e he heℓ (hmetric y hy)
  have hentries (y : SpatialPoint) (hy : y ∈ O) (i j : SpatialIndex) : |A' y i j| ≤ 3 := by
    let L := fun i j : SpatialIndex => (A' y i j-(1:CovariantTensor) i j)^2
    have hi : L i j ≤ ∑ k : SpatialIndex, L i k :=
      Finset.single_le_sum (f:=L i) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have hj : (∑ k : SpatialIndex, L i k) ≤ ∑ m : SpatialIndex, ∑ k : SpatialIndex, L m k :=
      Finset.single_le_sum (f:=fun m => ∑ k : SpatialIndex, L m k) (fun m _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hsmall : |A' y i j-(1:CovariantTensor) i j| ≤ d := (sq_le_sq₀ (abs_nonneg _) hd).mp
      (by rw [sq_abs]; exact hi.trans (hj.trans (hdef y hy)))
    have hone : |(1:CovariantTensor) i j| ≤ 1 := by by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
    have hx : |A' y i j| ≤ |A' y i j-(1:CovariantTensor) i j|+|(1:CovariantTensor) i j| := by
      simpa only [sub_zero] using abs_sub_le (A' y i j) ((1:CovariantTensor) i j) 0
    exact hx.trans ((add_le_add hsmall hone).trans (by linarith only [hd']))
  have hAc' (i j : SpatialIndex) : ContinuousOn (fun y => A' y i j) O :=
    (hA₁ i j).congr fun y hy => by rw [hAe y hy]
  have h := hm A' w U ho hOU hw hAm hAc' hf' (fun y hy => (hclass' y hy).symm ▸ hsBd y hy) hdef hentries
  have hnorm (y : SpatialPoint) : hessianMagnitude w y = ‖frobeniusHessian w y‖ := by
    rw [hessianMagnitude, ←norm_frobeniusHessian_sq, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hnorm] using h

end JSPPenrose.FixedAxisFreezing
