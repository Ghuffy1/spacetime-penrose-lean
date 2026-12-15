module
public import JSPPenrose.HessianMorreyClosedHalf
public import JSPPenrose.DirichletPatchGradient
public import JSPPenrose.DirichletHessianFromCoefficients
public import HalfspacePointwise
public import SecondGradientCutoff
public import PhysicalSecondGradientInputs
public import PhysicalHalfGradient
import all JSPPenrose.CompactQuadraticAbsorption

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open FlatDirichlet LocalLpFreezing MeasureTheory Filter Set Metric FixedProfileJet CompactFlatHessian EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff ENNReal

/-- A closed positive patch with genuine L⁸ control of the first Hessian gives a
uniform quarter-Hölder modulus of the second gradient, including pairs of points on the plane. -/
theorem local_dirichlet_quarter_holder_from_first_hessian (ell Q Λ : ℝ) (hell : 0<ell) (hQ : 0≤Q) (hΛ : 0≤Λ) :
    ∃ δ>(0:ℝ), ∃m>(0:ℝ), ∀ (r rh B : ℝ), 0<r → r≤rh → ∃T≥(0:ℝ),
    ∀ (U : Set SpatialPoint) (z f : SpatialPoint → ℝ) (A : TensorField) (A₀ : CovariantTensor),
      IsOpen U → ContDiffOn ℝ 2 z U → closedBall (0:SpatialPoint) (2*r)⊆U →
      (∀ y∈U, y 0=0 → z y=0) → (∀ ξ : SpatialPoint, ell*‖ξ‖^2≤A₀.toQuadraticForm' ξ.ofLp) →
      (∀ y∈upperClosedBall r, ‖Elliptic.matrixCLM (A y)-Elliptic.matrixCLM A₀‖≤δ*ell) →
      (∀ y∈upperClosedBall r, |z y|≤m) → (∀ y∈upperClosedBall r, ∀ i j,|A y i j|≤Λ) →
      (∀ i j, ContinuousOn (fun y => A y i j) U) →
      MemLp (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (upperClosedBall rh)) →
      lpNorm (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (upperClosedBall rh)) ≤ B →
      (∀ y∈upperClosedBall r, 0<y 0 → |classicalPrincipal A z y| ≤
        Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2) + Q*∑ i : Fin 3, (partialD i z y)^2) →
      ∀ x∈upperClosedBall (r/2), ∀ y∈upperClosedBall (r/2), dist x y≤1/2 →
        dist (fderiv ℝ z x) (fderiv ℝ z y) ≤ T*dist x y^(1/4:ℝ) := by
  obtain ⟨δ,hδ,m,hm,hest⟩ := dirichlet_quadratic_hessian_from_coefficients ell Q Λ hell hQ hΛ
  obtain ⟨C,hC,hh⟩ := upper_gradient_quarter_of_upper_hessian_four
  refine ⟨δ,hδ,m,hm,?_⟩
  intro r rh B hr hrr
  obtain ⟨L,hL,D,hD,V,hV,hcut⟩ := uniform_second_gradient_cutoff r hr
  let J := 8*Q^4*(volume.real (closedBall (0:SpatialPoint) rh)+B^8)
  have hJ : 0≤J := by dsimp only [J]; positivity
  obtain ⟨T,hT,henergy⟩ := hest L D V J hL hD hV hJ
  refine ⟨C*(1+T),by positivity,?_⟩
  intro U z f A A₀ ho hz hU hface hco hnear hamp hentry hAc hfm hfB hsrc
  obtain ⟨η,hη,hc,hS,hone,hvol,hcost,hv,h1,h2⟩ := hcut 0
  obtain ⟨u,hu,hzero,heq⟩ := local_dirichlet_zero_extension U z r hr ho hz hU hface
  let w := cutProfile η (fun y => u y-0)
  let b := fun y => Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2)
  have hs (x) (hx : x∈tsupport η) (hxp : x∈posSide) : x∈upperClosedBall r :=
    ⟨hS hx,(show 0<x 0 from hxp).le⟩
  have hteq (y) (hy : y∈tsupport η) := heq y (hS hy)
  have hvol' : posVolume.real (tsupport η)≤V := (ENNReal.toReal_mono hc.measure_ne_top
    (Measure.restrict_le_self (s:=posSide) (μ:=volume) (tsupport η))).trans hvol
  have hcost' (j : Fin 3) : (∫ y, (partialD j η y)^8 ∂posVolume) ≤ D := by
    have hηc : Continuous (partialD j η) := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
    have hI : Integrable (fun y => (partialD j η y)^8) (volume : Measure SpatialPoint) :=
      integrable_compact_power _ hηc (hasCompactSupport_partialD hc j) 8 (by norm_num)
    exact (setIntegral_le_integral hI (ae_of_all _ (fun _ => by positivity))).trans (hcost j)
  obtain ⟨hbi,hbi'⟩ := physical_half_cutoff_forcing (tsupport η) hc rh B Q
    (hS.trans (closedBall_subset_closedBall hrr)) hfm hfB
  have hsrc' (y) (hy : y∈tsupport η) (hyp : y∈posSide) : |classicalPrincipal A u y|≤b y+Q*∑ i : Fin 3, (partialD i u y)^2 := by
    have he := (hteq y hy).fderiv (𝕜:=ℝ)
    simpa only [classicalPrincipal,he.fderiv_eq,partialD,(hteq y hy).fderiv_eq,b] using hsrc y (hs y hy hyp) hyp
  have hB (y) (hy : y∈tsupport η) (hyp : y∈posSide) : |u y-0|≤m := by
    simpa only [(hteq y hy).self_of_nhds,sub_zero] using hamp y (hs y hy hyp)
  have hE := henergy A₀ A u η b 0 hco hu hη hc hvol' hcost'
    (fun y hyp hy => hnear y (hs y hy hyp)) hzero (fun y hy hyp => ⟨hv y,hB y hy hyp,h1 y,h2 y⟩)
    (fun y hy hyp => hentry y (hs y hy hyp)) hbi hbi' (fun y _ _ => by dsimp only [b]; positivity) hsrc'
    (fun i j => (hAc i j).mono (inter_subset_left.trans (hS.trans ((closedBall_subset_closedBall (by linarith)).trans hU))))
  have hw : ContDiff ℝ 2 w := ((hη.of_le (by simp)).mul (hη.of_le (by simp))).mul (hu.sub contDiff_const)
  have hwc : HasCompactSupport w := (hc.mul_right (f':=η)).mul_right
  have agree (y) (hy : y∈upperClosedBall (r/2)) : w =ᶠ[𝓝 y] z := by
    filter_upwards [hone y hy.1,heq y (closedBall_subset_closedBall (by linarith only [hr]) hy.1)] with x hx hz'
    simp [w,cutProfile,hx,hz']
  intro x hx y hy hd
  simpa only [(agree x hx).fderiv_eq,(agree y hy).fderiv_eq] using hh 0 w hw hwc T hE x hx.2 y hy.2 hd

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.local_dirichlet_quarter_holder_from_first_hessian
