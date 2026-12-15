module

public import ChartMorrey
public import ChartFreezing
import all ChartFreezing
import all Freezing.FromValues

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A scale-explicit Hessian energy estimate for the actual first equation, relative
to an arbitrary affine comparison. All constants precede the local solution and the
radii. The geometric forcing involves Christoffels, the extrinsic tensor, and τf. -/
theorem chart_hessian_from_affine_values
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0:ℝ), ∃ E > (0:ℝ), ∃ forcing ≥ (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ h : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (r R amplitude : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      0 ≤ r → r < R → 0 ≤ amplitude → |a| ≤ 1 → 0 ≤ h →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center R,
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧ |f y - (p y + b)| ≤ amplitude) →
      (∫ y in closedBall center r, hessianSquare f y) ≤
        E * volume.real (closedBall center R) * ((forcing*h)^2 + amplitude^2/(R-r)^4) := by
  obtain ⟨δ,hδ,d,hd,hd1,C,hC,hbounds⟩ :=
    chart_cordes_bounds_of_floor (M:=M) scale floor ceiling matrixBound hs hM
  obtain ⟨E,hE,henergy⟩ := exists_local_cordes_hessian_from_values matrixBound d hM hd hd1
  refine ⟨δ,hδ,E,hE,C,hC,?_⟩
  intro c data Z f K a τ h U center r R amplitude p b hU htarget hOU hr hrR ha ha1 hh hZ hf hgiven
  let O := closedBall center R
  let I := closedBall center r
  let A : TensorField := chartHeightAxial c data scale hs Z f
  let A' : TensorField := fun y i j => O.indicator (fun x => A x i j) y
  let w := normalizedAffineError f p b 1
  have hw : ContDiffOn ℝ 2 w U :=
    contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  have hsubset : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hAe (y : SpatialPoint) (hy : y ∈ O) : A' y = A y := by
    ext i j
    exact indicator_of_mem hy _
  obtain ⟨_,hA⟩ := chart_axial_continuous c data scale hs hU htarget hZ hf
  have hAc (i j : SpatialIndex) : ContinuousOn (fun y => A y i j) O := (hA i j).mono hOU
  have hm (i j : SpatialIndex) : AEStronglyMeasurable (fun y => A' y i j) volume :=
    (aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((hAc i j).aestronglyMeasurable isClosed_closedBall.measurableSet)
  have hc (i j : SpatialIndex) : ContinuousOn (fun y => A' y i j) O :=
    (hAc i j).congr (fun y hy => by rw [hAe y hy])
  have heq (y : SpatialPoint) (hy : y ∈ O) :
      principalValue A' w y = ordinarySource c data scale τ a hs Z f K y := by
    have hnorm := normalized_principal_at A' hU hf (hOU hy) p b 1
    rw [inv_one,one_mul] at hnorm
    have htrace := chart_principal_eq_ordinary_source c data scale τ a hs Z f K
      (htarget (hOU hy)) (hf.contDiffAt (hU.mem_nhds (hOU hy))) (hgiven y hy).2.2.2.2.2.2.2.1
    simpa only [w,principalValue,hAe y hy] using hnorm.trans
      (by simpa only [principalValue,hAe y hy] using htrace)
  have hphys (y : SpatialPoint) (hy : y ∈ O) := by
    obtain ⟨hg,hdiag,hfloor,hceil,hK,hcap,hΓ,_,_⟩ := hgiven y hy
    exact hbounds c data Z f K a τ h y (htarget (hOU hy)) ha1 hh hg hdiag hfloor hceil hK hcap hΓ
  have henergy' := henergy A' w U center r R amplitude (C*h) hr hrR ha (mul_nonneg hC hh)
    hU hOU hw hm hc (fun y hy => by simpa [w,normalizedAffineError] using (hgiven y hy).2.2.2.2.2.2.2.2)
    (fun y hy => (heq y hy) ▸ (hphys y hy).2.2)
    (fun y hy => by rw [hAe y hy]; exact (hphys y hy).1)
    (fun y hy => by rw [hAe y hy]; exact (hphys y hy).2.1)
  have he (y : SpatialPoint) (hy : y ∈ I) : hessianSquare w y = hessianSquare f y := by
    simp only [w,hessianSquare,normalized_partial_at hU hf (hOU (hsubset hy)) p b,inv_one,one_mul]
  exact (le_of_eq (setIntegral_congr_fun isClosed_closedBall.measurableSet
    (fun y hy => (he y hy).symm))).trans henergy'

/-- An affine value approximation of order 1+α yields the physical Hessian
Morrey exponent 1+2α in dimension three. The envelope is uniform over all
balls and solutions with the stated forcing size and approximation constant. -/
theorem chart_hessian_morrey_of_affine_values
    (scale floor ceiling matrixBound α L h : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound)
    (hα1 : α ≤ 1) (hL : 0 ≤ L) (hh : 0 ≤ h) :
    ∃ distortion > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (r : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center (2*r) ⊆ U →
      0 < r → r ≤ 1 → |a| ≤ 1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center (2*r),
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧ |f y - (p y + b)| ≤ L*(2*r)^(1+α)) →
      (∫ y in closedBall center r, hessianSquare f y) ≤ C*r^(1+2*α) := by
  obtain ⟨δ,hδ,E,hE,S,hS,henergy⟩ := chart_hessian_from_affine_values (M:=M)
    scale floor ceiling matrixBound hs hM
  let V := 8 * (Real.pi * 4 / 3)
  refine ⟨δ,hδ,E*V*((S*h)^2 + L^2*(2:ℝ)^(2+2*α)), by dsimp only [V]; positivity, ?_⟩
  intro c data Z f K a τ U center r p b hU htarget hOU hr hr1 ha hZ hf hchart
  have hmain := henergy c data Z f K a τ h U center r (2*r) (L*(2*r)^(1+α)) p b
    hU htarget hOU hr.le (by linarith) (by positivity) ha hh hZ hf hchart
  have hvol : volume.real (closedBall center (2*r)) = V*r^(3:ℕ) := by
    simp only [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
    dsimp only [V]
    ring
  have hscaled : ((2*r)^(1+α))^(2:ℕ) = (2:ℝ)^(2+2*α)*r^(2+2*α) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, mul_pow,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul_natCast hr.le]
    rw [show (1+α)*(2:ℕ)=(2:ℝ)+2*α by ring]
  have hpow : r^(3:ℕ)*((2*r)^(1+α))^(2:ℕ)/r^(4:ℕ) =
      (2:ℝ)^(2+2*α)*r^(1+2*α) := by
    rw [hscaled,Real.rpow_add hr 2 (2*α),Real.rpow_add hr 1 (2*α),Real.rpow_two,Real.rpow_one]
    field_simp [hr.ne']
  have hsmall : r^(3:ℕ) ≤ r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α ≤ (3:ℝ) by linarith)
  rw [hvol,show 2*r-r=r by ring,mul_pow] at hmain
  calc
    _ ≤ _ := hmain
    _ = E*V*((S*h)^2*r^(3:ℕ)+L^2*(r^(3:ℕ)*((2*r)^(1+α))^(2:ℕ)/r^(4:ℕ))) := by ring
    _ ≤ E*V*((S*h)^2*r^(1+2*α)+L^2*((2:ℝ)^(2+2*α)*r^(1+2*α))) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)) le_rfl) (by dsimp only [V]; positivity)
    _ = _ := by ring


end JSPPenrose.FixedAxisFreezing

