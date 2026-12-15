module
public import DirichletFaceTaylor
public import ChartMorrey
import all ChartFreezing
import all Freezing.FromValues

/-! The physical first scalar and its actual constant Dirichlet data on either face. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity FlatDirichlet
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The physical chart equation gives a power-rate normal affine approximation
at every flat Dirichlet face center. The constants precede the chart, fields,
radius, face value and point. The PDE acts only on the positive side. -/
theorem physical_dirichlet_face_normal_taylor (scale floor ceiling matrixBound H : ℝ)
    (hs : 0<scale) (hM : 0≤matrixBound) (hH : 0≤H) :
    ∃ distortion > (0:ℝ), ∃ α > (0:ℝ), ∃ C > (0:ℝ), ∃ slopeBound > (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint) (r datum : ℝ),
      IsOpen U → U ⊆ c.chart.target → center 0=0 → (∀ x∈upperClosedBall r, center+x∈U) →
      0<r → r≤1 → |a|≤1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ x∈upperClosedBall r, (center+x) 0=0 → f (center+x)=datum) →
      (∀ x∈upperClosedBall r, let y := center+x
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i≤matrixBound) ∧
        floor≤c.profileHeightInChart data scale hs Z f y ∧ Z y≤ceiling ∧
        (∀ i j, |K y i j|≤H) ∧ |τ*f y|≤H ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j|≤H)) →
      (∀ x∈upperBall r, ChartTraceEquation c data scale τ a hs Z f K (center+x)) →
      ∃ slope : ℝ, |slope|≤slopeBound ∧ ∀ x∈upperClosedBall r,
        |f (center+x)-(datum+slope*x 0)| ≤ C*(‖x‖/r)^α*x 0 := by
  obtain ⟨δ,hδ,d,hd,hd1,S,hS,phys⟩ := chart_cordes_bounds_of_floor (M:=M)
    scale floor ceiling matrixBound hs hM
  obtain ⟨G,hG,gradientEstimate⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨α,hα,C,hC,ε,hε,taylor⟩ := constant_dirichlet_normal_taylor hd hd1
  let B := G+1+S*H/ε
  have hB : 0<B := by dsimp [B]; positivity
  have hGB : G≤B := by dsimp only [B]; linarith [div_nonneg (mul_nonneg hS hH) hε.le]
  have hBbudget : S*H ≤ (B-(-B))*ε := by
    have h := (div_le_iff₀ hε).mp (show S*H/ε ≤ B by dsimp only [B]; linarith)
    nlinarith only [h,mul_nonneg hB.le hε.le]
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),α,hα,C*(B-(-B)),mul_pos hC (by linarith),B,hB,?_⟩
  intro c data Z f K a τ U center r datum hU ht hc0 hOU hr hr1 ha hZ hf hface hgeom heq
  let T := fun x : SpatialPoint => center+x
  let u := gradientRescale f center 1
  let v := normalizedAffineError u 0 datum 1
  let A := chartHeightAxial c data scale hs Z f
  let A' := fun x : SpatialPoint => A (T x)
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hTU : IsOpen (T ⁻¹' U) := hU.preimage hT
  have hDU : upperClosedBall r ⊆ T ⁻¹' U := fun _ hx => hOU _ hx
  have hOU' : upperBall r ⊆ T ⁻¹' U := (upperBall_subset_closed r).trans hDU
  have hut (x : SpatialPoint) : u x=f (T x) := by simp [u,gradientRescale,T]
  have hv (x : SpatialPoint) : v x=f (T x)-datum := by simp [v,normalizedAffineError,hut]
  have hu : ContDiffOn ℝ 2 u (T ⁻¹' U) := by
    have hTC : ContDiff ℝ 2 T := by dsimp only [T]; fun_prop
    exact (hf.comp hTC.contDiffOn (fun _ hx => hx)).congr (fun x _ => hut x)
  have hν : ContDiffOn ℝ 2 v (T ⁻¹' U) := contDiffOn_const.mul
    (hu.sub ((0 : SpatialPoint →L[ℝ] ℝ).contDiff.contDiffOn.add contDiffOn_const))
  obtain ⟨_,hAc⟩ := chart_axial_continuous c data scale hs hU ht hZ hf
  have hg (x : SpatialPoint) (hx : x∈upperClosedBall r) :=
    hgeom x hx
  have hphys (x : SpatialPoint) (hx : x∈upperClosedBall r) := by
    obtain ⟨hm,hdiag,hfl,hce,hK,hcap,hΓ⟩ := hg x hx
    exact phys c data Z f K a τ H (T x) (ht (hDU hx)) ha hH
      (hm.trans (min_le_left _ _)) hdiag hfl hce hK hcap hΓ
  have hsym (x : SpatialPoint) (hx : x∈upperBall r) :
      (Elliptic.matrixCLM (A' x) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    have hxt := ht (hOU' hx)
    have hmatrix : A' x = metricAxialPrincipal (c.metricInCoordinates data (T x))⁻¹
        (axialCoefficient c data scale hs Z f (T x)) (gradient f (T x)) :=
      (chart_axial_factorization c data scale hs Z f (T x) hxt).2.2
    rw [hmatrix]
    exact FlatDirichlet.metricAxialPrincipal_isSymmetric _
      (c.metricInCoordinates_posDef data hxt).inv.isHermitian _ _
  have hdata : HalfBallCordesData A' v r d :=
    ⟨hν.mono hOU',hν.continuousOn.mono hDU,
      fun i j => (hAc i j).comp hT.continuousOn (fun _ hx => hOU' hx),
      hsym,fun x hx => (hphys x (upperBall_subset_closed r hx)).1⟩
  have hgrad (x : SpatialPoint) (hx : x∈upperClosedBall r) : ‖gradient u x‖≤G := by
    obtain ⟨hm,_,hfl,hce,_,_,_⟩ := hg x hx
    have h := gradientEstimate c data Z f (T x) (ht (hDU hx)) (hm.trans (min_le_right _ _)) hfl hce
    simpa only [u,gradientRescale_gradient f center (by norm_num : (0:ℝ)<1),one_smul,T] using h
  have hbr := bracket_of_constant_dirichlet_gradient u r datum G
    (fun x hx => (hu.contDiffAt (hTU.mem_nhds (hDU hx))).differentiableAt (by norm_num)) hgrad
    (fun x hx hx0 => by rw [hut]; exact hface x hx (by change center 0+x 0=0; rw [hc0,hx0,add_zero]))
  have hbr' (x : SpatialPoint) (hx : x∈upperClosedBall r) :
      -B*x 0≤v x ∧ v x≤B*x 0 := by
    obtain ⟨l,h⟩ := hbr x hx
    rw [hut] at l h
    rw [hv]
    have hn := mul_le_mul_of_nonneg_right hGB (show 0≤x 0 from hx.2)
    exact ⟨by linarith,by linarith⟩
  have hsource (x : SpatialPoint) (hx : x∈upperBall r) :
      r*|principalValue A' v x|≤(B-(-B))*ε := by
    have hn := normalized_principal_at A' hTU hu (hOU' hx) 0 datum 1
    have ht' := gradientRescale_principal (A' x) f center (by norm_num : (0:ℝ)<1) x
      (by rw [one_smul]; exact hf.contDiffAt (hU.mem_nhds (hOU' hx)))
    have htrace := chart_principal_eq_ordinary_source c data scale τ a hs Z f K
      (ht (hOU' hx)) (hf.contDiffAt (hU.mem_nhds (hOU' hx))) (heq x hx)
    have hp : principalValue A' v x=principalValue A f (T x) := by
      calc _ = principalValue A' u x := by simpa only [v,inv_one,one_mul] using hn
           _ = _ := by simpa only [A',u,T,principalValue,one_mul,one_smul] using ht'
    rw [hp,htrace]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans
      ((hphys x (upperBall_subset_closed r hx)).2.2.trans hBbudget)
  obtain ⟨s,hsi,hs'⟩ := taylor A' v r (-B) B hr (by linarith) hdata hbr' hsource
  refine ⟨s,abs_le.mpr hsi,fun x hx => ?_⟩
  have h := hs' x hx
  rw [hv,sub_sub] at h
  exact h

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.physical_dirichlet_face_normal_taylor
