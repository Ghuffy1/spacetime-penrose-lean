module

public import HessianPotential
public import DiscreteAlternatives
public import IntrinsicCoordinateHessianBound
import all ProofAffine.GradientAffine

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The actual Riemannian Hessian energy density, including the chart volume
factor, obeys the same Morrey growth whenever the first profile has the indicated
single-ball affine error. Constants may depend on the chosen compact chart. -/
theorem chart_intrinsic_hessian_morrey
    (scale floor ceiling matrixBound α L h : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound)
    (hα1 : α ≤ 1) (hL : 0 ≤ L) (hh : 0 ≤ h) (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (V : Set SpatialPoint) (hV : IsCompact V) (hVt : V ⊆ c.chart.target) :
    ∃ distortion > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (Z : SpatialPoint → ℝ) (F : M → ℝ) (K : TensorField) (a τ : ℝ)
      (U : Set SpatialPoint) (center : SpatialPoint) (r : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      let f := F ∘ c.chart.symm
      IsOpen U → U ⊆ c.chart.target → closedBall center (2*r) ⊆ U → closedBall center (2*r) ⊆ V →
      0 < r → r ≤ 1 → |a| ≤ 1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center (2*r),
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧ |f y - (p y + b)| ≤ L*(2*r)^(1+α) ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      (∫⁻ y in closedBall center r, ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y))) ≤
        ENNReal.ofReal (C*r^(1+2*α)) := by
  obtain ⟨δ,hδ,E,hE,henergy⟩ := chart_hessian_morrey_of_affine_values (M:=M)
    scale floor ceiling matrixBound α L h hs hM hα1 hL hh
  obtain ⟨G,hG,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨T,hT,hcov⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hV hVt
  obtain ⟨D,hD⟩ := hV.exists_bound_of_continuousOn ((c.volumeDensity_continuousOn data).mono hVt)
  let A := max 0 D * T
  have hA : 0 ≤ A := mul_nonneg (le_max_left _ _) hT.le
  let ν := Real.pi*4/3
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),A*(E+ν*G^2),by positivity,?_⟩
  intro Z F K a τ U center r p b f hU ht hOU hOV hr hr1 ha hZ hf hchart
  let I := closedBall center r
  have hIO : I ⊆ closedBall center (2*r) := closedBall_subset_closedBall (by linarith)
  have he := henergy c data Z f K a τ U center r p b hU ht hOU hr hr1 ha hZ hf (by
    intro y hy
    obtain ⟨hg,hd,hfl,hce,hK,hcap,hΓ,ht,hflat,_⟩ := hchart y hy
    exact ⟨hg.trans (min_le_left _ _),hd,hfl,hce,hK,hcap,hΓ,ht,hflat⟩)
  have hpt (y : SpatialPoint) (hy : y ∈ I) :
      c.volumeDensity data y * data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y) ≤
        A*(hessianSquare f y+G^2) := by
    obtain ⟨hg,_,hfl,hce,_,_,_,_,_,hF⟩ := hchart y (hIO hy)
    have hyV := hOV (hIO hy)
    have hg' := hgrad c data Z f y (hVt hyV) (hg.trans (min_le_right _ _)) hfl hce
    have hhess := hcov F y hyV hF
    have hv : c.volumeDensity data y ≤ max 0 D := (le_abs_self _).trans ((hD y hyV).trans (le_max_right _ _))
    have hvs : 0 ≤ c.volumeDensity data y := c.volumeDensity_nonneg data y
    calc
      _ ≤ c.volumeDensity data y * (T*(hessianSquare f y+G^2)) :=
        mul_le_mul_of_nonneg_left (hhess.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hg' 2)) hT.le)) hvs
      _ ≤ max 0 D * (T*(hessianSquare f y+G^2)) :=
        mul_le_mul_of_nonneg_right hv (mul_nonneg hT.le (add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _)))
      _ = _ := by dsimp only [A]; ring
  have hi := ((GradientAffine.hessianSquare_continuousOn hU hf).mono (hIO.trans hOU)).integrableOn_compact
    (μ:=volume) (isCompact_closedBall center r)
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hc := integrable_const (μ:=volume.restrict I) (G^2)
  have hind := (hi.add hc).const_mul A
  have hn (y : SpatialPoint) : 0 ≤ A*(hessianSquare f y+G^2) :=
    mul_nonneg hA (add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _))
  have hvol : volume.real I = ν*r^(3:ℕ) := by
    dsimp only [I,ν]
    rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hsmall : r^(3:ℕ) ≤ r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α ≤ (3:ℝ) by linarith)
  calc
    _ ≤ ∫⁻ y in I, ENNReal.ofReal (A*(hessianSquare f y+G^2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) isClosed_closedBall.measurableSet] with y hy
      exact ENNReal.ofReal_le_ofReal (hpt y hy)
    _ = ENNReal.ofReal (∫ y in I, A*(hessianSquare f y+G^2)) :=
      (ofReal_integral_eq_lintegral_ofReal hind (Eventually.of_forall hn)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul,integral_add hi hc,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,hvol]
      calc
        _ ≤ A*(E*r^(1+2*α)+ν*r^(1+2*α)*G^2) :=
          mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsmall hν) (sq_nonneg _))) hA
        _ = _ := by ring

/-- A geometric grid of either small slopes or affine approximations suffices
for the physical squared Hessian to contribute O(r^(2α)) to the local
Newtonian potential. The cutoffs and asymptotic exponent are uniform across
the profiles in this compact chart. -/
theorem intrinsic_potential_from_discrete_alternatives
    (scale floor ceiling matrixBound α L h ratio : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound)
    (hα : 0 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hh : 0 ≤ h) (hρ : 0 < ratio) (hρ1 : ratio < 1)
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint)
    (hV : IsCompact V) (hVt : V ⊆ c.chart.target) :
    ∃ distortion > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (Z : SpatialPoint → ℝ) (F : M → ℝ) (K : TensorField) (a τ : ℝ)
      (U : Set SpatialPoint) (center : SpatialPoint) (R : ℝ), let f := F ∘ c.chart.symm
      IsOpen U → U ⊆ c.chart.target → closedBall center (2*R) ⊆ U → closedBall center (2*R) ⊆ V →
      0 < R → R ≤ 1 → |a| ≤ 1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center (2*R),
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      (∀ n : ℕ, let s := 2 * R * ratio^n
        (∀ y ∈ closedBall center s, ‖fderiv ℝ f y‖ ≤ L*s^α) ∨
        ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
          ∀ y ∈ closedBall center s, |f y-(p y+b)| ≤ L*s^(1+α)) →
      let μ := volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))
      ∀ r, 0 < r → r ≤ R → (∫⁻ y in ball center r, ENNReal.ofReal ((dist center y)⁻¹) ∂μ) ≤
          ENNReal.ofReal (C*r^(2*α)) := by
  let L' := L/ratio^(1+α)
  obtain ⟨δ,hδ,E,hE,henergy⟩ := chart_intrinsic_hessian_morrey scale floor ceiling matrixBound α L' h
    hs hM hα1 (by dsimp only [L']; positivity) hh c data V hV hVt
  have hden : 0 < 1-(1/2:ℝ)^(2*α) := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨δ,hδ,2*E/(1-(1/2:ℝ)^(2*α)),div_nonneg (by positivity) hden.le,?_⟩
  intro Z F K a τ U center R f hU ht hOU hOV hR hR1 ha hZ hf hchart hstep μ r hr hrR
  have hflat := affine_values_from_discrete_alternatives f center R ratio α L hR hρ hρ1 hα.le hL
    (fun y hy => (hf.contDiffAt (hU.mem_nhds (hOU hy))).differentiableAt (by norm_num)) hstep
  have hm (s : ℝ) (hs0 : 0 < s) (hsR : s ≤ R) :
      μ (closedBall center s) ≤ ENNReal.ofReal (E*s^(1+2*α)) := by
    obtain ⟨p,b,hpb⟩ := hflat s hs0 hsR
    have hsub : closedBall center (2*s) ⊆ closedBall center (2*R) :=
      closedBall_subset_closedBall (by linarith)
    rw [show μ = volume.withDensity _ by rfl, withDensity_apply _ isClosed_closedBall.measurableSet]
    apply henergy Z F K a τ U center s p b hU ht (hsub.trans hOU) (hsub.trans hOV)
      hs0 (hsR.trans hR1) ha hZ hf
    intro y hy
    obtain ⟨hg,hd,hfl,hceil,hK,hcap,hΓ,ht,hF⟩ := hchart y (hsub hy)
    exact ⟨hg,hd,hfl,hceil,hK,hcap,hΓ,ht,hpb y hy,hF⟩
  have hp := newtonian_potential_le_of_morrey_radius μ center R E (2*α) hR hE (by positivity)
    hm hr hrR
  convert hp using 2
  ring


end JSPPenrose.FixedAxisFreezing

