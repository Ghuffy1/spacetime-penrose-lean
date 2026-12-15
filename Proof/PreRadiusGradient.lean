module
public import PreRadiusHessian
public import PhysicalSecondGradientInputs
public import JSPPenrose.C2InteriorGradient
public import SecondGradientCutoff
import all Freezing.FromValues

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- One interior gradient estimate holds across the whole tensor homotopy. -/
theorem tensor_path_second_gradient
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
      ContDiffOn ℝ 2 z U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R)⊆U → closedBall center (2*R)⊆V →
      ∀ x∈closedBall center (r/2), ‖_root_.gradient z x‖≤C := by
  obtain ⟨α,hα,_,eF,heF,rF,hrF,hfreg⟩ := pre_radius_first_trace_regularities (M:=M) scale floor ceiling M₀ G ν Vmax h
    hs hM hG hν hV hh
  obtain ⟨eZ,heZ,rZ,hrZ,hzreg⟩ := tensor_path_second_holder (M:=M) scale floor ceiling
    M₀ G ν Vmax h W δ τ ε size hs hM hG hν hV hh hW penalty hp
  obtain ⟨eH,heH,rH,hrH,hHess⟩ := tensor_path_first_hessian_eight (M:=M) scale floor ceiling
    M₀ G ν Vmax h W δ τ ε size hs hM hG hν hV hh hW penalty hp
  obtain ⟨d₀,hd₀,_,_,_,_,_,hsource⟩ := chart_cordes_bounds_of_floor (M:=M) scale floor ceiling M₀ hs hM
  let e := min (min eF eZ) (min eH (min d₀ (1/2)))
  have he : 0<e := lt_min (lt_min heF heZ) (lt_min heH (lt_min hd₀ (by norm_num)))
  have heF' : e≤eF := (min_le_left _ _).trans (min_le_left _ _)
  have heZ' : e≤eZ := (min_le_left _ _).trans (min_le_right _ _)
  have heH' : e≤eH := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e≤d₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hehalf : e≤1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e,he,min (min rF rZ) rH,lt_min (lt_min hrF hrZ) hrH,?_⟩
  intro R hR hRR c data V hcV htV
  have hRR' := hRR.trans (min_le_left _ _)
  obtain ⟨Hf,_,_,_,_,_,hevalF⟩ := hfreg R hR (hRR'.trans (min_le_left _ _)) c data V hcV htV
  obtain ⟨β,hβ,Hz,hHz,hevalZ⟩ := hzreg R hR (hRR'.trans (min_le_right _ _)) c data V hcV htV
  obtain ⟨rh,hrh,_,B,hB,hevalH⟩ := hHess R hR (hRR.trans (min_le_right _ _)) c data V hcV htV
  obtain ⟨Q,hQ,hsr⟩ := tensor_path_second_quadratic_load c data scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hG hν hV hh hW penalty hp V hcV htV
  obtain ⟨ell,hEll,hfreeze⟩ := uniform_frozen_trace_matrices (M:=M) scale floor ceiling Hf Hz α β hs hα hβ
  obtain ⟨d,hd,m,hm,hestimate⟩ := LocalLpFreezing.interior_quadratic_gradient_c2 ell Q M₀ hEll hQ hM
  obtain ⟨rFreeze,hFreeze,near⟩ := hfreeze c data V hcV htV d hd
  obtain ⟨rAmp,hAmp,haAmp⟩ := holder_amplitude_radius Hz β m hHz hβ hm
  let r := min (min (R/128) rh) (min (rFreeze/2) (rAmp/2))
  have hr : 0<r := lt_min (lt_min (by positivity) hrh) (lt_min (by positivity) (by positivity))
  have hrR : 2*r≤R/64 := by linarith only [show r≤R/128 from (min_le_left _ _).trans (min_le_left _ _)]
  have hrfr : r<rFreeze := by linarith only [show r≤rFreeze/2 from (min_le_right _ _).trans (min_le_left _ _),hFreeze]
  have hram : r<rAmp := by linarith only [show r≤rAmp/2 from (min_le_right _ _).trans (min_le_right _ _),hAmp]
  have hrh' : r≤rh := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨L,hL,D₀,hD₀,V₀,hV₀,hcut⟩ := uniform_second_gradient_cutoff r hr
  let J := 8*Q^4*(volume.real (closedBall (0:SpatialPoint) rh)+B^8)
  have hJ : 0≤J := by dsimp [J]; positivity
  obtain ⟨T,hT,htest⟩ := hestimate L D₀ V₀ J hL hD₀ hV₀ hJ
  refine ⟨r,hr,hrR,3*T,by positivity,?_⟩
  intro tensorParameter D F Z a s U center ρ P₀ P₁ f z hint hU ht hD hF hz ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom hOU hOV
  have hz1 := hz.of_le (m:=1) (by norm_num)
  have hz2 := hz
  let K := c.tensorInCoordinates data
  let A : TensorField := fun y i j => chartHeightAxial c data scale hs z f y i j
  let O := closedBall center r
  have hsub : O⊆closedBall center (2*R) := closedBall_subset_closedBall (by linarith only [hrR,hR])
  have subU := hsub.trans hOU
  have subV := hsub.trans hOV
  have hsmall : O⊆ball center (R/32) := closedBall_subset_ball (by linarith only [hrR,hR])
  have hc : center∈O := mem_closedBall_self hr.le
  have hsm (b : ℝ) (heb : e≤b) (y) (hy : y∈U) : interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h b τ hs z f y :=
    ⟨(hgeom y hy).1.trans heb,(hgeom y hy).2⟩
  have hfholder := (hevalF D F Z a τ U hint hU ht hD hF hz1 ha hfirst (hsm eF heF')).1
  have hzholder := hevalZ tensorParameter D F Z a s U center ρ P₀ P₁ hint hU ht hD hF hz1 ha hfirst hsecond hsRange
    hρ h₀ h₁ hweights (hsm eZ heZ') hOU hOV
  obtain ⟨hHm,hHl⟩ := hevalH tensorParameter D F Z a s U center ρ P₀ P₁ hint hU ht hD hF hz1 ha hfirst hsecond hsRange
    hρ h₀ h₁ hweights (hsm eH heH') hOU hOV
  have hpoint (x) (hx : x∈O) : closedBall x R⊆U := by
    apply Subset.trans _ hOU
    apply closedBall_subset_closedBall'
    have hhx : dist x center≤r := hx
    linarith
  have hdata (y) (hy : y∈O) :
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2 ∧
      floor≤c.profileHeightInChart data scale hs z f y ∧ z y≤ceiling := by
    obtain ⟨hm,_,_,_,_,hfl,hce,_⟩ := hgeom y (subU hy)
    exact ⟨hm.trans hehalf,hfl,hce⟩
  have hmod (x) (hx : x∈O) (y) (hy : y∈O) (_ : dist x y<rFreeze) :
      ‖fderiv ℝ f x-fderiv ℝ f y‖≤Hf*dist x y^α ∧ |z x-z y|≤Hz*dist x y^β := by
    have hx' : dist x center ≤ r := hx
    have hy' : dist center y ≤ r := (dist_comm center y) ▸ (show dist y center≤r from hy)
    refine ⟨hfholder x y (hpoint x hx) (hpoint y hy) (by linarith only [dist_triangle x center y,hx',hy',hrR,hR]),?_⟩
    simpa only [dist_comm y x] using hzholder y (hsmall hy) x (hsmall hx)
  obtain ⟨hell,hn⟩ := near O f z subV hdata hmod center hc
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (ht hy) (hF y hy)).contDiffWithinAt
  have hac := (chart_axial_continuous c data scale hs hU ht hz1 hf).2
  have hentry (y) (hy : y∈O) : ∀ i j, |A y i j|≤M₀ := by
    obtain ⟨hnear,hdiag,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hgeom y (subU hy)
    exact (hsource c data z f K a τ h y (ht (subU hy)) ha hh.le (hnear.trans hed) hdiag hfl hce hK hcap hΓ).2.1
  obtain ⟨η,hη,hηcomp,hηs,hone,hvol,hcost,hv,h₁η,h₂η⟩ := hcut center
  let base := fun y => Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2)
  obtain ⟨hbint,hin⟩ := nested_ball_second_forcing center rh B Q (tsupport η) (hηs.trans (closedBall_subset_closedBall hrh')) hHm hHl
  obtain ⟨u,hu,huEq⟩ := extend_on_inner_chart_ball z U center r hr hU hz
    ((closedBall_subset_closedBall (by linarith only [hrR,hR])).trans hOU)
  have hprincipal := hsr tensorParameter D F Z s e U ρ P₀ P₁ hehalf hint hU ht hD hF hz2 hsecond hsRange hρ h₀ h₁ hweights hgeom
  have hpd (x) (hx : x∈O) (j) : partialD j u x=partialD j z x := by simp only [partialD,(huEq x hx).fderiv_eq]
  have hsrc (x) (hx : x∈tsupport η) : |LocalLpFreezing.classicalPrincipal A u x|≤base x+Q*∑ i : Fin 3, (partialD i u x)^2 := by
    have heq := ((huEq x (hηs hx)).fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    simpa only [LocalLpFreezing.classicalPrincipal,heq,hpd x (hηs hx),base] using hprincipal x (subU (hηs hx)) (subV (hηs hx))
  have hosc (x) (hx : x∈tsupport η) : |u x-z center|≤m := by
    rw [(huEq x (hηs hx)).self_of_nhds]
    exact (hzholder center (hsmall hc) x (hsmall (hηs hx))).trans (haAmp (dist x center) dist_nonneg
      (lt_of_le_of_lt (show dist x center≤r from hηs hx) hram))
  have hpt := htest (A center) A u η base (z center) hell hu hη hηcomp hvol hcost
    (ae_of_all _ fun x hx => hn x (hηs hx) (lt_of_le_of_lt (show dist x center≤r from hηs hx) hrfr))
    (fun x hx => ⟨hv x,hosc x hx,h₁η x,h₂η x⟩)
    (fun x hx => hentry x (hηs hx)) hbint hin (fun x _ => by dsimp [base]; positivity) hsrc
    (fun i j => (hac i j).mono (hηs.trans subU))
  intro x hx
  apply gradient_bound_from_partials hT
  intro j
  exact (hpd x (closedBall_subset_closedBall (by linarith only [hr]) hx) j) ▸ hpt x (hone x hx) j

/-- A uniform local pointwise gradient estimate for the actual second field.
The constants are fixed before the solution and the center. -/
theorem pre_radius_second_gradient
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
      ContDiffOn ℝ 2 z U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈U, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R)⊆U → closedBall center (2*R)⊆V →
      ∀ x∈closedBall center (r/2), ‖_root_.gradient z x‖≤C := by
  obtain ⟨e,he,r₀,hr₀,hfamily⟩ := tensor_path_second_gradient (M:=M) scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hM hG hν hV hh hW penalty hp
  refine ⟨e,he,r₀,hr₀,?_⟩
  intro R hR hRR c data V hcV htV
  obtain ⟨r,hr,hrR,C,hC,heval⟩ := hfamily R hR hRR c data V hcV htV
  refine ⟨r,hr,hrR,C,hC,?_⟩
  simpa only [tensor_path_zero] using heval 0

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_second_gradient
#print axioms JSPPenrose.FixedAxisFreezing.pre_radius_second_gradient



