module
public import RealMatrixCorrection
public import ChartResidualCorrection
public import JSPPenrose.AxialPrincipalBounds
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian TopologicalSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding SmoothCoordinateChart CoupledWarp ScreenedLaplacian
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The forcing is zero off I. The value and both real weak jets belong to the same solution. -/
def RealChartCorrection (I : Set SpatialPoint) (d : SpatialPoint) (χ res : SpatialPoint → ℝ) (ε : ℝ) : Prop :=
  ∃ (f : SpatialPoint → ℝ) (first : Fin 3 → EnergySpace) (H : Fin 3 → Fin 3 → EnergySpace),
    Continuous f ∧ (∀ x, |f x| ≤ ε) ∧ (∀ i, ‖first i‖ ≤ (2*Real.pi)*ε) ∧
    EllipticPdes.HasWeakFDerivOn (⊤ : Opens SpatialPoint) f (gradCLM (fun i x => (first i x).re)) volume ∧
    (∀ i, EllipticPdes.HasWeakFDerivOn (⊤ : Opens SpatialPoint) (fun x => (first i x).re)
      (gradCLM (fun j x => (H j i x).re)) volume) ∧
    (∑ i, ∑ j, ∫ x, |((2*Real.pi)^2 : ℝ)⁻¹ * (H i j x).re|^2) ≤ ε^2 ∧
    (∀ᵐ x ∂volume, f x - ((2*Real.pi)^2 : ℝ)⁻¹ * (∑ i, ∑ j,
      axialPrincipalMatrix (1 + I.indicator (fun z => χ z - 1) x) d i j * (H i j x).re) = I.indicator res x)

private theorem small_real_axial_solution {ℓ ε : ℝ} (hℓ : 0<ℓ) (hℓ1 : ℓ≤1) (hε : 0<ε) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ (I : Set SpatialPoint) (_ : MeasurableSet I) (d : SpatialPoint) (_ : ‖d‖=1)
      (χ res : SpatialPoint → ℝ) (_ : AEStronglyMeasurable χ (volume.restrict I)) (_ : ∀ y∈I, ℓ≤χ y ∧ χ y≤1)
      (_ : MemLp res 2 (volume.restrict I)) (_ : (∫ y in I, res y^2) ≤ ξ), RealChartCorrection I d χ res ε := by
  classical
  obtain ⟨C,hC,hsolve⟩ := exists_uniform_real_continuous_matrix_correction
  let t := ε*ℓ/(C+1)
  have ht : 0<t := div_pos (mul_pos hε hℓ) (by linarith)
  refine ⟨t^2,sq_pos_of_pos ht,?_⟩
  intro I hi d hd χ res hm hχ hmem hsmall
  let coeff := fun x => 1 + I.indicator (fun z => χ z - 1) x
  have hcm : AEStronglyMeasurable coeff volume := aestronglyMeasurable_const.add
    ((aestronglyMeasurable_indicator_iff hi).mpr (hm.sub aestronglyMeasurable_const))
  have hcr (x : SpatialPoint) : ℓ ≤ coeff x ∧ coeff x ≤ 1 := by
    by_cases hx : x ∈ I
    · simpa [coeff,Set.indicator_of_mem hx] using hχ x hx
    · simp [coeff,Set.indicator_of_notMem hx,hℓ1]
  let A := fun i j x => axialPrincipalMatrix (coeff x) d i j
  have hA (i j : Fin 3) : AEStronglyMeasurable (A i j) volume := by
    have hw := (aestronglyMeasurable_const (b := (1 : ℝ))).sub hcm
    simpa only [A,axialPrincipalMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,axialProjection,Pi.sub_def,Pi.mul_def]
      using (aestronglyMeasurable_const (b := (1 : CovariantTensor) i j)).sub (hw.mul_const (d i * d j))
  have hdef : ∀ᵐ x ∂volume,
      (∑ p : Fin 3 × Fin 3, |A p.1 p.2 x - (if p.1=p.2 then 1 else 0)|^2) ≤ (1-ℓ)^2 := by
    apply Eventually.of_forall
    intro x
    simpa only [A,Fintype.sum_prod_type,sq_abs,Matrix.one_apply] using
      axial_principal_defect_le (coeff x) ℓ (hcr x).1 (hcr x).2 d hd.le
  have hext : MemLp (I.indicator res) 2 volume := (memLp_indicator_iff_restrict hi.nullMeasurableSet).mpr hmem
  let src := hext.toLp (I.indicator res)
  have hn : ‖src‖ ≤ t := by
    rw [show ‖src‖ = lpNorm res 2 (volume.restrict I) by
      rw [Lp.norm_toLp, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hi.nullMeasurableSet]]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hmem.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).2 ⟨ht.le,hsmall⟩
  obtain ⟨f,first,H,hf,hfn,h1,hweak,h2,hen,he⟩ := hsolve A hA (1-ℓ) (sub_nonneg.mpr hℓ1) (by linarith) hdef src
  simp only [sub_sub_cancel] at hfn h1 hen
  have ht' : t*(C+1)=ε*ℓ := div_mul_cancel₀ _ (by linarith)
  have hsize : ‖src‖/ℓ ≤ ε := (div_le_iff₀ hℓ).2 (by nlinarith only [ht',mul_nonneg ht.le hC,hn])
  have hvalue : C*(‖src‖/ℓ) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ hℓ]
    nlinarith only [mul_le_mul_of_nonneg_left hn hC,ht',ht]
  refine ⟨f,first,H,hf,fun x => (hfn x).trans hvalue,
    fun i => (h1 i).trans (mul_le_mul_of_nonneg_left hsize (by positivity)),hweak,h2,
    hen.trans (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hℓ.le) hsize 2),?_⟩
  filter_upwards [he,hext.coeFn_toLp] with x he hs
  exact he.trans hs

/-- Given a required sup tolerance, produce value/metric tolerances that suffice
for the whole-space screened correction of the actual frozen chart residual. -/
theorem local_chart_small_real_weak_jet_correction (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) {ε : ℝ} (hε : 0<ε) :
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
      RealChartCorrection I (normalize v) χ res ε := by
  obtain ⟨ξ,hξ,hsmall⟩ := small_real_axial_solution hℓ hℓ₁ hε
  obtain ⟨tol,htol,hfreeze⟩ := local_chart_uniform_squared_residual_from_values (M:=M)
    center hr hrR hℓ hℓ₁ hS hξ
  refine ⟨tol,htol,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ heTol hσTol
    O I χ w v B s res hmetric hlow hflat hsBd htrace
  obtain ⟨hmem,hn⟩ := hfreeze c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ heTol hσTol
    hmetric hlow hflat hsBd htrace
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hIU := hIO.trans hOU
  have hnorm : ‖v‖ = ‖p‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map p
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; linarith only [hp])
  have hχc := (chart_axial_continuous c data scale hs ho hu hZ hf).1
  apply hsmall I isClosed_closedBall.measurableSet (normalize v) (norm_normalize hne) χ res
    ((hχc.mono hIU).aestronglyMeasurable isClosed_closedBall.measurableSet) _ hmem hn
  intro y hy
  exact ⟨hlow y (hIO hy), (chart_axial_factorization c data scale hs Z f y (hu (hIU hy))).2.1⟩

end JSPPenrose.FixedAxisFreezing

#print axioms JSPPenrose.FixedAxisFreezing.local_chart_small_real_weak_jet_correction
