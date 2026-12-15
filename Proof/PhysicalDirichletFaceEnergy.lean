module
public import PhysicalDirichletFaceTaylor
public import PositiveChartEnergy
public import JSPPenrose.EllipticOscillationIteration

/-! Half-ball Hessian energy at all physical face scales, with a scale-uniform source bound. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity FlatDirichlet
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem positive_hessian_scale_algebra
    {r α E t F Q cutoff L : ℝ} (hr : 0<r) (hr1 : r≤1) (ha : α≤1)
    (ht : 0<t) (hQ : 0≤Q)
    (hbound : t*E ≤ volume.real (closedBall (0:SpatialPoint) (2*r))*
      (F^2 + Q*(cutoff/(2*r-r))^4*(L*(2*r)^(1+α))^2)) :
    let V := 8*(Real.pi*4/3)
    E ≤ V*(F^2+Q*cutoff^4*L^2*(2:ℝ)^(2+2*α))/t*r^(1+2*α) := by
  intro V
  have hvol : volume.real (closedBall (0:SpatialPoint) (2*r)) = V*r^(3:ℕ) := by
    simp only [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0≤2*r),
      ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
    dsimp only [V]
    ring
  have hscaled : ((2*r)^(1+α))^(2:ℕ) = (2:ℝ)^(2+2*α)*r^(2+2*α) := by
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hr.le,mul_pow,
      ← Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)),← Real.rpow_mul_natCast hr.le,
      show (1+α)*(2:ℕ)=(2:ℝ)+2*α by ring]
  have hpow : r^(3:ℕ)*((2*r)^(1+α))^(2:ℕ)/r^(4:ℕ) =
      (2:ℝ)^(2+2*α)*r^(1+2*α) := by
    rw [hscaled,Real.rpow_add hr 2 (2*α),Real.rpow_add hr 1 (2*α),Real.rpow_two,Real.rpow_one]
    field_simp [hr.ne']
  have hsmall : r^(3:ℕ)≤r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α≤(3:ℝ) by linarith)
  have hV : 0≤V := by dsimp [V]; positivity
  rw [hvol,show 2*r-r=r by ring] at hbound
  have htE : t*E ≤ V*(F^2+Q*cutoff^4*L^2*(2:ℝ)^(2+2*α))*r^(1+2*α) := by
    calc
      _ ≤ _ := hbound
      _ = V*(F^2*r^3 + Q*cutoff^4*L^2*(r^3*((2*r)^(1+α))^2/r^4)) := by ring
      _ ≤ V*(F^2*r^(1+2*α) + Q*cutoff^4*L^2*((2:ℝ)^(2+2*α)*r^(1+2*α))) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)) le_rfl) hV
      _ = _ := by ring
  rw [div_mul_eq_mul_div,(le_div_iff₀ ht)]
  linarith only [htE]

theorem physical_dirichlet_face_hessian_morrey (scale floor ceiling matrixBound H R : ℝ)
    (hs : 0<scale) (hM : 0≤matrixBound) (hH : 0≤H) (hR : 0<R) (hR1 : R≤1) :
    ∃ distortion > (0:ℝ), ∃ α > (0:ℝ), α≤1/2 ∧ ∃ E ≥ (0:ℝ),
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
  refine ⟨min δ δ',lt_min hδ hδ',α,hα,hα1,E,hE,?_⟩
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

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.physical_dirichlet_face_hessian_morrey
