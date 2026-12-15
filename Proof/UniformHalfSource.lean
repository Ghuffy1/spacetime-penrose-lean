module
public import PhysicalHalfSource
import all PhysicalDirichletFaceEnergy
import all PhysicalDirichletFaceSource
import all ProofAffine.GradientAffine
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open FlatDirichlet CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem uniform_chart_hessian_morrey_of_affine_values
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0:ℝ), ∀ (α L h : ℝ), α ≤ 1 → 0 ≤ L → 0 ≤ h → ∃ C ≥ (0:ℝ),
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
  refine ⟨δ,hδ,?_⟩
  intro α L h hα1 hL hh
  let V := 8 * (Real.pi * 4 / 3)
  refine ⟨E*V*((S*h)^2 + L^2*(2:ℝ)^(2+2*α)), by dsimp only [V]; positivity, ?_⟩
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


private theorem uniform_chart_intrinsic_hessian_morrey
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0:ℝ), ∀ (α L h : ℝ), α ≤ 1 → 0 ≤ L → 0 ≤ h →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
    IsCompact V → V ⊆ c.chart.target → ∃ C ≥ (0:ℝ),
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
  obtain ⟨δ,hδ,dataBound⟩ := uniform_chart_hessian_morrey_of_affine_values (M:=M) scale floor ceiling matrixBound hs hM
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
  intro α L h hα1 hL hh c data V hV hVt
  obtain ⟨E,hE,henergy⟩ := dataBound α L h hα1 hL hh
  obtain ⟨G,hG,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨T,hT,hcov⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hV hVt
  obtain ⟨D,hD⟩ := hV.exists_bound_of_continuousOn ((c.volumeDensity_continuousOn data).mono hVt)
  let A := max 0 D * T
  have hA : 0 ≤ A := mul_nonneg (le_max_left _ _) hT.le
  let ν := Real.pi*4/3
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  refine ⟨A*(E+ν*G^2),by positivity,?_⟩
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

private theorem uniform_physical_dirichlet_face_hessian_morrey (scale floor ceiling matrixBound H : ℝ)
    (hs : 0<scale) (hM : 0≤matrixBound) (hH : 0≤H) :
    ∃ distortion > (0:ℝ), ∀ R : ℝ, 0<R → R≤1 → ∃ α > (0:ℝ), α≤1/2 ∧ ∃ E ≥ (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint) (datum : ℝ),
      let closedHalf := {y : SpatialPoint | 0≤y 0}
      let half := {y : SpatialPoint | 0<y 0}
      IsOpen U → U⊆c.chart.target → center 0=0 → closedBall center R ⊆ U →
      |a|≤1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center R, y 0=0 → f y=datum) →
      (∀ y ∈ closedHalf ∩ closedBall center R,
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i≤matrixBound) ∧
        floor≤c.profileHeightInChart data scale hs Z f y ∧ Z y≤ceiling ∧
        (∀ i j, |K y i j|≤H) ∧ |τ*f y|≤H ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j|≤H)) →
      (∀ y∈half ∩ closedBall center R, ChartTraceEquation c data scale τ a hs Z f K y) →
      ∀ r : ℝ, 0<r → 2*r≤R →
        (∫ y in half ∩ closedBall center r, hessianSquare f y) ≤ E*r^(1+2*α) := by
  obtain ⟨δ,hδ,β,hβ,C,hC,B,_,taylor⟩ := physical_dirichlet_face_normal_taylor (M:=M)
    scale floor ceiling matrixBound H hs hM hH
  obtain ⟨δ',hδ',d,hd,hd1,S,hS,cut,hcut,energy⟩ := positive_chart_hessian_from_affine_values
    (M:=M) scale floor ceiling matrixBound hs hM
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro R hR hR1
  let α := min β (1/2:ℝ)
  have hα : 0<α := lt_min hβ (by norm_num)
  have hα1 : α≤1/2 := min_le_right _ _
  let t := (1-d)^2/2
  have ht : 0<t := by dsimp [t]; positivity [sub_pos.mpr hd1]
  let P := 5184*matrixBound^2
  let Q := 37*P+3*P^2/t
  let V := 8*(Real.pi*4/3)
  let L := C/R^α
  have hL : 0<L := div_pos hC (Real.rpow_pos_of_pos hR _)
  have hQ : 0≤Q := by dsimp [Q,P]; positivity
  let E := V*((2*(S*H))^2+Q*cut^4*L^2*(2:ℝ)^(2+2*α))/t
  have hE : 0≤E := by dsimp only [E,V]; positivity
  refine ⟨α,hα,hα1,E,hE,?_⟩
  intro c data Z f K a τ U center datum closedHalf half hU htarget hc0 hOU ha hZ hf hface hgeo htrace
  have hcenter (x : SpatialPoint) (hx : x∈upperClosedBall R) :
      center+x∈closedHalf ∩ closedBall center R := by
    exact ⟨by change 0≤center 0+x 0; rw [hc0,zero_add]; exact hx.2,
      mem_closedBall.mpr (by simpa [dist_eq_norm] using hx.1)⟩
  obtain ⟨s,_,hfit⟩ := taylor c data Z f K a τ U center R datum hU htarget hc0
    (fun x hx => hOU (hcenter x hx).2) hR hR1 ha hZ hf
    (fun x hx => hface _ (hcenter x hx).2)
    (fun x hx => by
      obtain ⟨hm,rest⟩ := hgeo _ (hcenter x hx)
      exact ⟨hm.trans (min_le_left _ _),rest⟩)
    (fun x hx => htrace _ ⟨by change 0<center 0+x 0; rw [hc0,zero_add]; exact hx.2,
      (hcenter x (upperBall_subset_closed R hx)).2⟩)
  let n : SpatialPoint →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  let p := s • n
  intro r hr hrR
  have hsub : closedBall center (2*r)⊆closedBall center R := closedBall_subset_closedBall hrR
  let amplitude := L*(2*r)^(1+α)
  have hflat (y : SpatialPoint) (hy : y∈half ∩ closedBall center (2*r)) : |f y-(p y+datum)|≤amplitude := by
    let x := y-center
    have hyx : center+x=y := by dsimp only [x]; abel
    have hxn : ‖x‖≤2*r := by simpa [x,dist_eq_norm] using hy.2
    have hx0 : x 0=y 0 := by change y 0-center 0=y 0; rw [hc0,sub_zero]
    have hxpos : 0<x 0 := hx0.symm ▸ hy.1
    have hxR : x∈upperClosedBall R := ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hxn.trans hrR),hxpos.le⟩
    have h := hfit x hxR
    rw [hyx,hx0,add_comm] at h
    change |f y-(s*y 0+datum)|≤amplitude
    apply h.trans
    have hxN : 0<‖x‖ := hxpos.trans_le ((le_abs_self _).trans (PiLp.norm_apply_le x 0))
    have hrat := Real.rpow_le_rpow_of_exponent_ge (div_pos hxN hR)
      ((div_le_one hR).mpr (hxn.trans hrR)) (min_le_left β (1/2:ℝ))
    have hy0 : y 0≤2*r := hx0 ▸ (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hxn)
    have hscl := Real.rpow_le_rpow (norm_nonneg x) hxn hα.le
    have hrat' : (‖x‖/R)^β≤(2*r)^α/R^α := by
      apply hrat.trans
      rw [Real.div_rpow (norm_nonneg _) hR.le]
      exact div_le_div_of_nonneg_right hscl (Real.rpow_nonneg hR.le _)
    calc _ ≤ C*((2*r)^α/R^α)*(2*r) := mul_le_mul
             (mul_le_mul_of_nonneg_left hrat' hC.le) hy0 (show 0≤y 0 from le_of_lt hy.1) (by positivity)
         _ = _ := by dsimp only [amplitude,L]; rw [Real.rpow_add (show 0<2*r by positivity),Real.rpow_one]; ring
  have hm := energy c data Z f K a τ H U center r (2*r) amplitude p datum hU htarget
    (hsub.trans hOU) hr.le (by linarith) ha hH hZ hf
    (fun y hy hy0 => by rw [hface y (hsub hy) hy0]; change datum=s*y 0+datum; rw [hy0,mul_zero,zero_add])
    (fun y hy => by
      obtain ⟨hm,hdg,hfl,hce,hK,hcap,hΓ⟩ := hgeo y ⟨(show 0<y 0 from hy.1).le,hsub hy.2⟩
      exact ⟨hm.trans (min_le_right _ _),hdg,hfl,hce,hK,hcap,hΓ,htrace y ⟨hy.1,hsub hy.2⟩,hflat y hy⟩)
  apply positive_hessian_scale_algebra hr (by linarith) (by linarith : α≤1) ht hQ
  simpa only [EuclideanSpace.volume_closedBall_fin_three,measureReal_def,amplitude,Q,t,P,
    show (2*(S*H))^2=4*(S*H)^2 by ring] using hm

private theorem uniform_physical_dirichlet_intrinsic_hessian_source (scale floor ceiling matrixBound H : ℝ)
    (hs : 0<scale) (hM : 0≤matrixBound) (hH : 0≤H) :
    ∃ distortion > (0:ℝ), ∀ R : ℝ, 0<R → R≤1 →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
    IsCompact V → V⊆c.chart.target →
    ∃ α > (0:ℝ), α≤1/2 ∧ ∃ E ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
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
  obtain ⟨δ,hδ,est⟩ := uniform_physical_dirichlet_face_hessian_morrey (M:=M) scale floor ceiling matrixBound H hs hM hH
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
  intro R hR hR1 c data V hV hVt
  obtain ⟨α,hα,hα1,E,hE,energy⟩ := est R hR hR1
  obtain ⟨G,hG,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨T,hT,hcov⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hV hVt
  obtain ⟨D,hD⟩ := hV.exists_bound_of_continuousOn ((c.volumeDensity_continuousOn data).mono hVt)
  let A := max 0 D*T
  have hA : 0≤A := mul_nonneg (le_max_left _ _) hT.le
  let C := A*(E+(Real.pi*4/3)*G^2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hden : 0<1-(1/2:ℝ)^(2*α) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨α,hα,hα1,C,hC,2*C/(1-(1/2:ℝ)^(2*α)),by positivity,?_⟩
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

variable [T2Space M]

theorem uniform_first_trace_source_on_closed_half_patch
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G)
    (hν : 0<ν) (hV : 0≤V) (hh : 0<h) :
    ∃ e > (0:ℝ), ∃ Rmax > (0:ℝ), ∀ R, 0<R → R≤Rmax →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Vchart : Set SpatialPoint),
    IsCompact Vchart → Vchart⊆c.chart.target →
    ∃ α > (0:ℝ), ∃ E ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a τ datum : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let half := {y : SpatialPoint | 0<y 0}
      let O := U ∩ half
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U →
      closedBall (0:SpatialPoint) (2*R)⊆Vchart →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → ContDiffOn ℝ 2 f U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y∈U, y 0=0 → f y=datum) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h
        e τ hs z f y) →
      let μ := (volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))).restrict half
      ∀ x∈upperClosedBall (R/32), ∀ r : ℝ, 0<r → r≤R/32 →
        μ (closedBall x r)≤ENNReal.ofReal (E*r^(1+2*α)) ∧
        (∫⁻ y in ball x r, ENNReal.ofReal ((dist x y)⁻¹) ∂μ)≤ENNReal.ofReal (P*r^(2*α)) := by
  obtain ⟨e₁,he₁,Rmax,hRmax,halfEst⟩ := first_trace_gradient_holder_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  obtain ⟨e₂,he₂,interiorMass⟩ := uniform_chart_intrinsic_hessian_morrey (M:=M) scale floor ceiling M₀ hs hM
  obtain ⟨e₃,he₃,faceMass⟩ := uniform_physical_dirichlet_intrinsic_hessian_source (M:=M) scale floor ceiling M₀ h hs hM hh.le
  let e := min e₁ (min e₂ e₃)
  refine ⟨e,lt_min he₁ (lt_min he₂ he₃),min 1 Rmax,lt_min zero_lt_one hRmax,?_⟩
  intro R hR hRs c data Vchart hcomp htar
  have hR1 := hRs.trans (min_le_left _ _)
  obtain ⟨γ,hγ,hγ1,L,hL,_,_,values⟩ := halfEst R hR (hRs.trans (min_le_right _ _))
  obtain ⟨J,hJ,interiorEst⟩ := interiorMass γ L h hγ1 hL hh.le c data Vchart hcomp htar
  obtain ⟨β,hβ,_,B,hB,_,_,faceEst⟩ := faceMass R hR hR1 c data Vchart hcomp htar
  let α := min γ β
  have hα : 0<α := lt_min hγ hβ
  let E := max J (B*3^(1+2*β))
  have hE : 0≤E := hJ.trans (le_max_left _ _)
  have hden : 0<1-(1/2:ℝ)^(2*α) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  have he₁' : e≤e₁ := min_le_left _ _
  have he₂' : e≤e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have he₃' : e≤e₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨α,hα,E,hE,2*E/(1-(1/2:ℝ)^(2*α)),by positivity,?_⟩
  intro D F Z a τ datum U f z half O hU ht hOU hOV hdom hF hz hf ha hfirst hzero hg μ
  have hbounds := (values c data D F Z a τ datum U hU ht hOU hdom hF hz hf ha hfirst hzero
    (fun y hy hp => by obtain ⟨hm,rest⟩ := hg y hy hp; exact ⟨hm.trans he₁',rest⟩)).1
  have htrace (y : SpatialPoint) (hy : y∈O) := chart_trace_equation_of_classical_solution
    D data F Z a scale τ hs hfirst c y (ht hy.1) (hdom y hy)
  intro x hx
  have hxN : ‖x‖≤R/32 := by simpa using hx.1
  have hx0 : 0≤x 0 := hx.2
  have hxL : x 0≤R/32 := (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hxN)
  have hx8 : x∈upperClosedBall (R/8) := upperClosedBall_mono (by linarith) hx
  have mass (r : ℝ) (hr : 0<r) (hrr : r≤R/32) :
      μ (closedBall x r)≤ENNReal.ofReal (E*r^(1+2*α)) := by
    have hr1 : r≤1 := by linarith
    have hsub : closedBall x (2*r)⊆closedBall (0:SpatialPoint) (2*R) := by
      intro y hy
      exact mem_closedBall.mpr ((dist_triangle y x 0).trans (by rw [dist_zero_right]; linarith [mem_closedBall.mp hy]))
    by_cases hnear : x 0≤2*r
    · let n := spatialDirection (0:SpatialIndex)
      let foot := x-x 0 • n
      have hdist : dist x foot=x 0 := by
        rw [dist_eq_norm,show x-foot=x 0 • n by dsimp only [foot]; abel,norm_smul,Real.norm_of_nonneg hx0]
        simp [n,spatialDirection]
      have hf0 : foot 0=0 := by change x 0-x 0*(spatialDirection 0) 0=0; simp [spatialDirection]
      have hN : ‖foot‖≤R/16 := by
        have h := dist_triangle foot x 0
        rw [dist_zero_right,dist_zero_right,dist_comm foot x,hdist] at h
        linarith
      have hfoot : closedBall foot R⊆closedBall (0:SpatialPoint) (2*R) := by
        intro y hy
        exact mem_closedBall.mpr ((dist_triangle y foot 0).trans (by rw [dist_zero_right]; linarith [mem_closedBall.mp hy]))
      have hfMass := (faceEst z F (c.tensorInCoordinates data) a τ U foot datum hU ht hf0
        (hfoot.trans hOU) (hfoot.trans hOV) ha hz hf (fun y hy => hzero y (hOU (hfoot hy)))
        (fun y hy => by
          obtain ⟨hm,hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y (hOU (hfoot hy.2)) hy.1
          exact ⟨hm.trans he₃',hd,hfl,hce,hK,hcap,hΓ⟩)
        (fun y hy => ⟨htrace y ⟨hOU (hfoot hy.2),hy.1⟩,hF y ⟨hOU (hfoot hy.2),hy.1⟩⟩)).1
      have hs3 : closedBall x r⊆closedBall foot (3*r) := by
        intro y hy
        exact mem_closedBall.mpr ((dist_triangle y x foot).trans (by rw [hdist]; linarith [mem_closedBall.mp hy]))
      calc _ ≤ μ (closedBall foot (3*r)) := measure_mono hs3
           _ ≤ ENNReal.ofReal (B*(3*r)^(1+2*β)) := (hfMass (3*r) (by positivity) (by linarith)).1
           _ ≤ _ := by
             apply ENNReal.ofReal_le_ofReal
             rw [Real.mul_rpow (by norm_num : 0≤(3:ℝ)) hr.le,←mul_assoc]
             exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hr hr1
               (by have := min_le_right γ β; dsimp only [α]; linarith)) (Real.rpow_nonneg hr.le _) hE
    · have hpos (y : SpatialPoint) (hy : y∈closedBall x (2*r)) : 0<y 0 := by
        have hcoord : |y 0-x 0| ≤ dist y x := by
          simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) 0
        linarith [(abs_le.mp (hcoord.trans (mem_closedBall.mp hy))).1]
      obtain ⟨p,b,hfit⟩ := hbounds x hx8 (2*r) (by positivity) (by linarith)
      have hmass := interiorEst z F (c.tensorInCoordinates data) a τ U x r p b hU ht
        (hsub.trans hOU) (hsub.trans hOV) hr hr1 ha hz hf (fun y hy => by
          have yy : y∈O := ⟨hOU (hsub hy),hpos y hy⟩
          obtain ⟨hm,hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y yy.1 (hpos y hy).le
          exact ⟨hm.trans he₂',hd,hfl,hce,hK,hcap,hΓ,htrace y yy,hfit y hy (hpos y hy).le,hF y yy⟩)
      calc _ ≤ (volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
                  data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))) (closedBall x r) :=
                  Measure.restrict_le_self _
           _ ≤ ENNReal.ofReal (J*r^(1+2*γ)) := by rw [withDensity_apply _ isClosed_closedBall.measurableSet]; exact hmass
           _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hr hr1
                   (by have := min_le_left γ β; dsimp only [α]; linarith)) (Real.rpow_nonneg hr.le _) hE)
  intro r hr hrr
  refine ⟨mass r hr hrr,?_⟩
  have hp := newtonian_potential_le_of_morrey_radius μ x (R/32) E (2*α) (by positivity) hE
    (by positivity) mass hr hrr
  convert hp using 2
  ring

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.uniform_first_trace_source_on_closed_half_patch
