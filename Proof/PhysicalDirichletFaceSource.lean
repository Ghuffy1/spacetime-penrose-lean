module
public import PhysicalDirichletFaceEnergy
public import IntrinsicCoordinateHessianBound
public import JSPPenrose.MorreyNewtonianPotential
import all ProofAffine.GradientAffine

/-! Intrinsic Hessian source measure, its face potential, and adjacent off-face ball masses. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity FlatDirichlet
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ENNReal

private theorem closed_positive_measure_bound
    (W f : SpatialPoint → ℝ) (U : Set SpatialPoint) (c : SpatialPoint) {r α E A G : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hα : α≤1) (hA : 0≤A) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hIU : closedBall c r⊆U)
    (he : (∫ y in {y : SpatialPoint | 0<y 0} ∩ closedBall c r, hessianSquare f y)≤E*r^(1+2*α))
    (hw : ∀ x ∈ {y : SpatialPoint | 0<y 0} ∩ closedBall c r, W x≤A*(hessianSquare f x+G^2)) :
    let μ := (volume.withDensity (fun y => ENNReal.ofReal (W y))).restrict {y : SpatialPoint | 0<y 0}
    μ (closedBall c r) ≤ ENNReal.ofReal ((A*(E+(Real.pi*4/3)*G^2))*r^(1+2*α)) := by
  intro μ
  let half := {y : SpatialPoint | 0<y 0}
  let I := half ∩ closedBall c r
  let n : SpatialPoint →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  have hm : MeasurableSet I := (isOpen_lt continuous_const n.continuous).measurableSet.inter isClosed_closedBall.measurableSet
  have hiB := ((GradientAffine.hessianSquare_continuousOn hU hf).mono hIU).integrableOn_compact
    (μ:=volume) (isCompact_closedBall c r)
  have hi : IntegrableOn (hessianSquare f) I := hiB.mono_set inter_subset_right
  have hfinite := measure_mono (μ:=volume) (show I⊆closedBall c r from inter_subset_right)
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (isCompact_closedBall c r).measure_ne_top hfinite)
  have hconst := integrable_const (μ:=volume.restrict I) (G^2)
  have hind := (hi.add hconst).const_mul A
  have hn (y : SpatialPoint) : 0≤A*(hessianSquare f y+G^2) :=
    mul_nonneg hA (add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _))
  have hvol : volume.real I ≤ (Real.pi*4/3)*r^3 := by
    have hh := ENNReal.toReal_mono (isCompact_closedBall c r).measure_ne_top hfinite
    simpa only [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3),
      mul_comm] using hh
  have hn3 : r^(3:ℕ)≤r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α≤(3:ℝ) by linarith)
  have hV := hvol.trans (mul_le_mul_of_nonneg_left hn3 (show 0≤Real.pi*4/3 by positivity))
  change ((volume.withDensity (fun y => ENNReal.ofReal (W y))).restrict half) _ ≤ _
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet,inter_comm (closedBall c r) half,
    withDensity_apply _ hm]
  calc _ ≤ ∫⁻ y in I, ENNReal.ofReal (A*(hessianSquare f y+G^2)) := by
         apply lintegral_mono_ae
         filter_upwards [ae_restrict_mem (μ:=volume) hm] with y hy
         exact ENNReal.ofReal_le_ofReal (hw y hy)
       _ = ENNReal.ofReal (∫ y in I, A*(hessianSquare f y+G^2)) :=
         (ofReal_integral_eq_lintegral_ofReal hind (Eventually.of_forall hn)).symm
       _ ≤ _ := by
         apply ENNReal.ofReal_le_ofReal
         rw [integral_const_mul,integral_add hi hconst,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
         have hg := mul_le_mul_of_nonneg_right hV (sq_nonneg G)
         have hb := mul_le_mul_of_nonneg_left (add_le_add he hg) hA
         calc _ ≤ A*(E*r^(1+2*α)+((Real.pi*4/3)*r^(1+2*α))*G^2) := hb
              _ = _ := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem physical_dirichlet_intrinsic_hessian_source (scale floor ceiling matrixBound H R : ℝ)
    (hs : 0<scale) (hM : 0≤matrixBound) (hH : 0≤H) (hR : 0<R) (hR1 : R≤1)
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint)
    (hV : IsCompact V) (hVt : V⊆c.chart.target) :
    ∃ distortion > (0:ℝ), ∃ α > (0:ℝ), α≤1/2 ∧ ∃ E ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
    ∀ (Z : SpatialPoint → ℝ) (F : M → ℝ) (K : TensorField)
      (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint) (datum : ℝ),
      let f := F ∘ c.chart.symm
      let closedHalf := {y : SpatialPoint | 0≤y 0}
      let half := {y : SpatialPoint | 0<y 0}
      IsOpen U → U⊆c.chart.target → center 0=0 → closedBall center R⊆U → closedBall center R⊆V →
      |a|≤1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y∈closedBall center R, y 0=0 → f y=datum) →
      (∀ y∈closedHalf ∩ closedBall center R,
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i≤matrixBound) ∧
        floor≤c.profileHeightInChart data scale hs Z f y ∧ Z y≤ceiling ∧
        (∀ i j, |K y i j|≤H) ∧ |τ*f y|≤H ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j|≤H)) →
      (∀ y∈half ∩ closedBall center R, ChartTraceEquation c data scale τ a hs Z f K y ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      let μ := (volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))).restrict half
      (∀ r : ℝ, 0<r → 2*r≤R → μ (closedBall center r)≤ENNReal.ofReal (E*r^(1+2*α)) ∧
        (∫⁻ y in ball center r, ENNReal.ofReal ((dist center y)⁻¹) ∂μ) ≤ ENNReal.ofReal (P*r^(2*α))) ∧
      (∀ (z : SpatialPoint) (r : ℝ), 0<r → 4*r≤R → dist z center≤r →
        μ (closedBall z r)≤ENNReal.ofReal ((E*(2:ℝ)^(1+2*α))*r^(1+2*α))) := by
  obtain ⟨δ,hδ,α,hα,hα1,E,hE,energy⟩ := physical_dirichlet_face_hessian_morrey (M:=M)
    scale floor ceiling matrixBound H R hs hM hH hR hR1
  obtain ⟨G,hG,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨T,hT,hcov⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hV hVt
  obtain ⟨D,hD⟩ := hV.exists_bound_of_continuousOn ((c.volumeDensity_continuousOn data).mono hVt)
  let A := max 0 D*T
  have hA : 0≤A := mul_nonneg (le_max_left _ _) hT.le
  let C := A*(E+(Real.pi*4/3)*G^2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hden : 0<1-(1/2:ℝ)^(2*α) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),α,hα,hα1,C,hC,2*C/(1-(1/2:ℝ)^(2*α)),by positivity,?_⟩
  intro Z F K a τ U center datum f closedHalf half hU ht hc0 hOU hOV ha hZ hf hface hgeo htrace μ
  have he := energy c data Z f K a τ U center datum hU ht hc0 hOU ha hZ hf hface
    (fun y hy => by obtain ⟨hm,h⟩ := hgeo y hy; exact ⟨hm.trans (min_le_left _ _),h⟩)
    (fun y hy => (htrace y hy).1)
  have hm (r : ℝ) (hr : 0<r) (hrR : 2*r≤R) : μ (closedBall center r)≤ENNReal.ofReal (C*r^(1+2*α)) := by
    have hsub : closedBall center r⊆closedBall center R := closedBall_subset_closedBall (by linarith)
    apply closed_positive_measure_bound _ f U center hr (by linarith) (by linarith : α≤1) hA hU hf
      (hsub.trans hOU) (he r hr hrR)
    intro y hy
    have houter := hsub hy.2
    have hv := hOV houter
    obtain ⟨hnear,_,hfl,hce,_,_,_⟩ := hgeo y ⟨(show 0<y 0 from hy.1).le,houter⟩
    have hg := hgrad c data Z f y (hVt hv) (hnear.trans (min_le_right _ _)) hfl hce
    have hHess := hcov F y hv (htrace y ⟨hy.1,houter⟩).2
    have hVbound : c.volumeDensity data y≤max 0 D :=
      (le_abs_self _).trans ((hD y hv).trans (le_max_right _ _))
    calc
      _ ≤ c.volumeDensity data y*(T*(hessianSquare f y+G^2)) :=
        mul_le_mul_of_nonneg_left (hHess.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hg 2)) hT.le)) (c.volumeDensity_nonneg data y)
      _ ≤ max 0 D*(T*(hessianSquare f y+G^2)) := mul_le_mul_of_nonneg_right hVbound
        (mul_nonneg hT.le (add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _)))
      _ = A*(hessianSquare f y+G^2) := by dsimp only [A]; ring
  constructor
  · intro r hr hrR
    refine ⟨hm r hr hrR,?_⟩
    have hp := newtonian_potential_le_of_morrey_radius μ center (R/2) C (2*α)
      (by positivity) hC (by positivity) (fun s hsp hsR => hm s hsp (by linarith)) hr (by linarith)
    convert hp using 2
    ring
  · intro z r hr hrR hz
    have hsub : closedBall z r⊆closedBall center (2*r) := by
      intro x hx
      exact mem_closedBall.mpr ((dist_triangle x z center).trans (by linarith [mem_closedBall.mp hx]))
    calc _ ≤ μ (closedBall center (2*r)) := measure_mono hsub
         _ ≤ ENNReal.ofReal (C*(2*r)^(1+2*α)) := hm _ (by positivity) (by linarith)
         _ = _ := by rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hr.le]; ring_nf

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.physical_dirichlet_intrinsic_hessian_source
