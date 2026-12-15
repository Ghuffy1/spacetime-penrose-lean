module
public import PreRadiusCoupledHolder
public import PhysicalCoupledHolder
public import UniformFrozenTrace
public import JSPPenrose.LocalLpEstimate
import all Freezing.FromValues

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

private theorem hessian_sub_scalar {f : SpatialPoint → ℝ} {y : SpatialPoint} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) :
    iteratedFDeriv ℝ 2 (fun z => f z-a) y = iteratedFDeriv ℝ 2 f y := by
  have h := iteratedFDeriv_sub_apply (i:=2) (g:=fun _ : SpatialPoint => a) hf contDiffAt_const
  simpa only [Pi.sub_def,iteratedFDeriv_const_of_ne (𝕜:=ℝ) (show 2 ≠ 0 by decide),Pi.zero_apply,sub_zero] using h

/-- The first Hessian has a common local L⁸ bound along the scaled-tensor homotopy. -/
theorem tensor_path_first_hessian_eight
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V⊆c.chart.target →
    ∃ r > (0:ℝ), 2*r≤R/64 ∧ ∃ C ≥ (0:ℝ),
    ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (a s : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R)⊆U → closedBall center (2*R)⊆V →
      MemLp (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (closedBall center r)) ∧
        lpNorm (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (closedBall center r)) ≤ C := by
  obtain ⟨α,hα,_,eF,heF,rF,hrF,hfreg⟩ := pre_radius_first_trace_regularities (M:=M) scale floor ceiling M₀ G ν Vmax h
    hs hM hG hν hV hh
  obtain ⟨eZ,heZ,rZ,hrZ,hzreg⟩ := tensor_path_second_holder (M:=M) scale floor ceiling
    M₀ G ν Vmax h W δ τ ε size hs hM hG hν hV hh hW penalty hp
  let _ : Fact (1≤(8:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨d,hd,hLp⟩ := interior_c2_frozen_lp (p:=8) (by norm_num) (by norm_num)
  obtain ⟨Fg,hFg,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨d₀,hd₀,_,_,_,force,hforce,hsource⟩ := chart_cordes_bounds_of_floor (M:=M) scale floor ceiling M₀ hs hM
  let e := min (min eF eZ) (min d₀ (1/2))
  have he : 0<e := lt_min (lt_min heF heZ) (lt_min hd₀ (by norm_num))
  have heF' : e≤eF := (min_le_left _ _).trans (min_le_left _ _)
  have heZ' : e≤eZ := (min_le_left _ _).trans (min_le_right _ _)
  have hed : e≤d₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hehalf : e≤1/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,he,min rF rZ,lt_min hrF hrZ,?_⟩
  intro R hR hRR c data V hcV htV
  obtain ⟨Hf,_,_,_,_,_,hevalF⟩ := hfreg R hR (hRR.trans (min_le_left _ _)) c data V hcV htV
  obtain ⟨β,hβ,Hz,_,hevalZ⟩ := hzreg R hR (hRR.trans (min_le_right _ _)) c data V hcV htV
  obtain ⟨ell,hEll,hfreeze⟩ := uniform_frozen_trace_matrices (M:=M) scale floor ceiling Hf Hz α β hs hα hβ
  obtain ⟨rFreeze,hFreeze,near⟩ := hfreeze c data V hcV htV d hd
  let r := min (R/128) (rFreeze/4)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  have hrR : 2*r≤R/64 := by linarith only [show r≤R/128 from min_le_left _ _]
  have hrfr : 2*r<rFreeze := by linarith only [show r≤rFreeze/4 from min_le_right _ _,hFreeze]
  obtain ⟨C,hC,hlp⟩ := hLp r (2*r) ell M₀ (Fg*(2*r)) Fg (force*h) hr.le (by linarith) hEll
    hM (by positivity) hFg (mul_nonneg hforce hh.le)
  refine ⟨r,hr,hrR,C,hC,?_⟩
  intro tensorParameter D F Z a s U center ρ P₀ P₁ f z hint hU ht hD hF hz ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom hOU hOV
  let K := c.tensorInCoordinates data
  let A := chartHeightAxial c data scale hs z f
  let O := closedBall center (2*r)
  have hsub : O⊆closedBall center (2*R) := closedBall_subset_closedBall (by linarith)
  have subU := hsub.trans hOU
  have subV := hsub.trans hOV
  have hsmall : O⊆ball center (R/32) := closedBall_subset_ball (by linarith)
  have hc : center∈O := mem_closedBall_self (by positivity)
  have hsm (b : ℝ) (heb : e≤b) (y) (hy : y∈U) : interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h b τ hs z f y :=
    ⟨(hgeom y hy).1.trans heb,(hgeom y hy).2⟩
  have hfholder := (hevalF D F Z a τ U hint hU ht hD hF hz ha hfirst (hsm eF heF')).1
  have hzholder := hevalZ tensorParameter D F Z a s U center ρ P₀ P₁ hint hU ht hD hF hz ha hfirst hsecond hsRange
    hρ h₀ h₁ hweights (hsm eZ heZ') hOU hOV
  have hpoint (x) (hx : x∈O) : closedBall x R⊆U := by
    apply Subset.trans _ hOU
    apply closedBall_subset_closedBall'
    have hhx : dist x center≤2*r := hx
    linarith
  have hdata (y) (hy : y∈O) :
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2 ∧
      floor≤c.profileHeightInChart data scale hs z f y ∧ z y≤ceiling := by
    obtain ⟨hm,_,_,_,_,hfl,hce,_⟩ := hgeom y (subU hy)
    exact ⟨hm.trans hehalf,hfl,hce⟩
  have hmod (x) (hx : x∈O) (y) (hy : y∈O) (_ : dist x y<rFreeze) :
      ‖fderiv ℝ f x-fderiv ℝ f y‖≤Hf*dist x y^α ∧ |z x-z y|≤Hz*dist x y^β := by
    have hx' : dist x center ≤ 2*r := hx
    have hy' : dist center y ≤ 2*r := (dist_comm center y) ▸ (show dist y center≤2*r from hy)
    refine ⟨hfholder x y (hpoint x hx) (hpoint y hy) (by linarith only [dist_triangle x center y,hx',hy',hrR,hR]),?_⟩
    simpa only [dist_comm y x] using hzholder y (hsmall hy) x (hsmall hx)
  obtain ⟨hell,hn⟩ := near O f z subV hdata hmod center hc
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (ht hy) (hF y hy)).contDiffWithinAt
  have hac := (chart_axial_continuous c data scale hs hU ht hz hf).2
  have hg (y) (hy : y∈O) : ‖_root_.gradient f y‖≤Fg := by
    obtain ⟨hn,hfl,hce⟩ := hdata y hy
    exact hgrad c data z f y (ht (subU hy)) hn hfl hce
  have hb (y) (hy : y∈O) :
      (∀ i j, |A y i j|≤M₀) ∧ |principalValue A f y|≤force*h := by
    obtain ⟨hm,hdiag,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hgeom y (subU hy)
    have hsrc := hsource c data z f K a τ h y (ht (subU hy)) ha hh.le (hm.trans hed) hdiag hfl hce hK hcap hΓ
    refine ⟨hsrc.2.1,?_⟩
    rw [show principalValue A f y=_ from chart_principal_eq_ordinary_source c data scale τ a hs z f K
      (ht (subU hy)) (hf.contDiffAt (hU.mem_nhds (subU hy)))
      (chart_trace_equation_of_classical_solution D data F Z a scale τ hs hfirst c y (ht (subU hy)) (hD y (subU hy)))]
    exact hsrc.2.2
  let u := fun y => f y-f center
  have huf : ContDiffOn ℝ 2 u U := hf.sub contDiffOn_const
  have hv (y) (hy : y∈O) : |u y|≤Fg*(2*r) := by
    have hh := (convex_closedBall center (2*r)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜:=ℝ) (f:=f) (fun y hy => (hf.contDiffAt (hU.mem_nhds (subU hy))).differentiableAt (by norm_num))
      (fun y hy => by rw [←toDual_gradient,LinearIsometryEquiv.norm_map]; exact hg y hy) hc hy
    exact hh.trans (mul_le_mul_of_nonneg_left (show ‖y-center‖≤2*r from (dist_eq_norm y center) ▸ hy) hFg)
  have hpartial (i : SpatialIndex) : partialD i u=partialD i f := by funext y; simp [partialD,u,fderiv_sub_const]
  have huG (y) : _root_.gradient u y=_root_.gradient f y := by simp [u,_root_.gradient,fderiv_sub_const]
  obtain ⟨hm,hLp'⟩ := hlp center U u A (A center) hU subU huf hell
    (fun y hy => hn y hy (lt_of_le_of_lt (show dist y center ≤ 2*r from hy) hrfr))
    (fun i j => (hac i j).mono subU) (fun y hy => (hb y hy).1) hv
    (fun y hy => (huG y) ▸ hg y hy) (fun y hy => by simpa only [principalValue,hpartial] using (hb y hy).2)
  have heq : iteratedFDeriv ℝ 2 u =ᵐ[volume.restrict (closedBall center r)] iteratedFDeriv ℝ 2 f := by
    have hi : closedBall center r⊆O := closedBall_subset_closedBall (by linarith only [hr])
    exact (ae_restrict_mem (μ:=volume) (s:=closedBall center r) measurableSet_closedBall).mono
      fun y hy => hessian_sub_scalar (f:=f) (y:=y) (f center) (hf.contDiffAt (hU.mem_nhds (subU (hi hy))))
  refine ⟨(memLp_congr_ae heq).mp hm,?_⟩
  exact (congrArg ENNReal.toReal (eLpNorm_congr_ae heq (p:=8))).symm.le.trans hLp'

/-- Local L⁸ control of the actual first Hessian, from both original equations.
The radius, distortion and norm bound precede the solutions. Centering the
cutoff removes any requirement for an absolute bound on the first value. -/
theorem pre_radius_first_hessian_L8
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V⊆c.chart.target →
    ∃ r > (0:ℝ), 2*r≤R/64 ∧ ∃ C ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a s : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) → IsOpen U → U⊆c.chart.target →
      (∀ y∈U, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R)⊆U → closedBall center (2*R)⊆V →
      MemLp (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (closedBall center r)) ∧
        lpNorm (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (closedBall center r)) ≤ C := by
  obtain ⟨e,he,r₀,hr₀,hfamily⟩ := tensor_path_first_hessian_eight (M:=M) scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hM hG hν hV hh hW penalty hp
  refine ⟨e,he,r₀,hr₀,?_⟩
  intro R hR hRR c data V hcV htV
  obtain ⟨r,hr,hrR,C,hC,heval⟩ := hfamily R hR hRR c data V hcV htV
  refine ⟨r,hr,hrR,C,hC,?_⟩
  simpa only [tensor_path_zero] using heval 0

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_first_hessian_eight
#print axioms JSPPenrose.FixedAxisFreezing.pre_radius_first_hessian_L8


