module
public import JSPPenrose.DirichletPatchGradient
public import JSPPenrose.PhysicalHalfLp
public import JSPPenrose.PhysicalC1DirichletApproximation
public import JSPPenrose.WeakDirichletPatchGradient
public import TensorPathC1Holder
import all Freezing.FromValues

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open EllipticPdes.Sobolev FlatDirichlet NeumannReflection
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- The two original equations with homogeneous Dirichlet data imply a uniform
pointwise bound for the second gradient on a closed upper neighborhood of the
flattened face. A single distortion tolerance precedes all radii and charts. -/
theorem tensor_path_outer_second_c1_gradient
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V⊆c.chart.target →
    ∃ r > (0:ℝ), r≤R/1024 ∧ ∃ C ≥ (0:ℝ),
    ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (a s : ℝ) (U : Set SpatialPoint) (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let O := U ∩ upperHalfSpace 0
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U → closedBall (0:SpatialPoint) (2*R)⊆V →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 z U →
      (∀ y∈U, y 0=0 → ∀ i k : SpatialIndex, ¬(i=0 ↔ k=0) → (c.metricInCoordinates data y)⁻¹ i k=0) →
      (∀ y∈U, y 0=0 → f y=0 ∧ z y=0) → |a|≤1 → SolvesFirstTrace D (ProfileHomotopy.dataAt data tensorParameter) F Z a scale τ hs →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈O, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ y∈upperClosedBall (r/2), ‖_root_.gradient z y‖≤C := by
  obtain ⟨eF,heF,rF,hrF,hfirstMod⟩ := first_trace_gradient_holder_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hV hh
  obtain ⟨eH,heH,rH,hrH,hfirstH⟩ := uniform_first_trace_hessian_eight_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hV hh
  obtain ⟨eZ,heZ,rZ,hrZ,hsecondMod⟩ := tensor_path_outer_second_holder_of_c1 (M:=M) scale floor ceiling
    M₀ G ν Vmax h W δ τ ε size hs hM hG hν hV hh hW penalty hp
  obtain ⟨d₀,hd₀,_,_,_,_,_,hsource⟩ := chart_cordes_bounds_of_floor (M:=M) scale floor ceiling M₀ hs hM
  obtain ⟨ell,hell,hco⟩ := uniform_trace_quadratic_lower (M:=M) scale floor ceiling hs
  let e := min (min eF eZ) (min eH (min d₀ (1/2)))
  have he : 0<e := lt_min (lt_min heF heZ) (lt_min heH (lt_min hd₀ (by norm_num)))
  have heF' : e≤eF := (min_le_left _ _).trans (min_le_left _ _)
  have heZ' : e≤eZ := (min_le_left _ _).trans (min_le_right _ _)
  have heH' : e≤eH := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e≤d₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hehalf : e≤1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e,he,min (min rF rZ) rH,lt_min (lt_min hrF hrZ) hrH,?_⟩
  intro R hR hRR c data V hcV htV
  obtain ⟨β,hβ,Hz,hHz,hzMod⟩ := hsecondMod R hR (hRR.trans ((min_le_left _ _).trans (min_le_right _ _))) c data V hcV htV
  obtain ⟨α,hα,_,_,_,Hf,hHf,hfMod⟩ := hfirstMod R hR (hRR.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Q,hQ,hload⟩ := tensor_path_outer_physical_c1_approximants c data scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hG hν hV hh hW penalty hp V hcV htV
  obtain ⟨d,hd,m,hm,hgrad⟩ := local_dirichlet_gradient_from_quadratic_approximants ell Q M₀ hell hQ hM
  obtain ⟨rFreeze,hFreeze,near⟩ := chart_axial_matrix_freezes_uniformly scale floor ceiling Hf Hz α β hs hα hβ c data V hcV htV
    (ε:=d*ell) (mul_pos hd hell)
  obtain ⟨rAmp,hAmp,haAmp⟩ := holder_amplitude_radius Hz β m hHz hβ hm
  by_cases hVball : closedBall (0:SpatialPoint) (2*R) ⊆ V
  · have hsmalltarget : closedBall (0:SpatialPoint) (2*(R/32)) ⊆ c.chart.target :=
      (closedBall_subset_closedBall (by linarith)).trans (hVball.trans htV)
    obtain ⟨rh,hrh,_,B,hB,hevalH⟩ := hfirstH (R/32) (by positivity)
      (le_trans (by linarith : R/32≤R) (hRR.trans (min_le_right _ _))) c data hsmalltarget Hz β hβ
    let r := min (min (R/1024) rh) (min (rFreeze/2) (rAmp/2))
    have hr : 0<r := lt_min (lt_min (by positivity) hrh) (lt_min (by positivity) (by positivity))
    have hrR : r≤R/1024 := (min_le_left _ _).trans (min_le_left _ _)
    have hrfr : r<rFreeze := by linarith only [show r≤rFreeze/2 from (min_le_right _ _).trans (min_le_left _ _),hFreeze]
    have hram : r<rAmp := by linarith only [show r≤rAmp/2 from (min_le_right _ _).trans (min_le_right _ _),hAmp]
    obtain ⟨T,hT,hest⟩ := hgrad r rh B hr ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨r,hr,hrR,T,hT,?_⟩
    intro tensorParameter D F Z a s U ρ P₀ P₁ f z O hU ht hOU hOV hD hF hf hz hmix hface ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom
    have hfactor : |a*ProfileHomotopy.tensorFactor tensorParameter|≤1 := by
      rw [abs_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg tensorParameter)]
      exact (mul_le_mul ha (ProfileHomotopy.tensorFactor_le_one tensorParameter)
        (ProfileHomotopy.tensorFactor_nonneg tensorParameter) zero_le_one).trans_eq (one_mul _)
    have firstBase := first_trace_on_tensor_path D data F Z tensorParameter a scale τ hs hfirst
    have hsm (b : ℝ) (heb : e≤b) (y) (hy : y∈U) (hyp : 0≤y 0) :
        interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h b τ hs z f y :=
      ⟨(hgeom y hy hyp).1.trans heb,(hgeom y hy hyp).2⟩
    have hz1 := hz
    have hfDir (y) (hy : y∈U) (hyp : y 0=0) := (hface y hy hyp).1
    have hzDir (y) (hy : y∈U) (hyp : y 0=0) := (hface y hy hyp).2
    have hzH := hzMod tensorParameter D F Z a s U ρ P₀ P₁ hU ht hOU hOV hD hF hf hz hface ha hfirst hsecond hsRange hρ h₀ h₁ hweights (hsm eZ heZ')
    have hfH := (hfMod c data D F Z (a*ProfileHomotopy.tensorFactor tensorParameter) τ 0 U hU ht hOU hD hF hz1 hf hfactor firstBase hfDir (hsm eF heF')).2
    have hdiv : (R/32)/32=R/1024 := by ring
    have hhz (x) (hx : x∈upperClosedBall ((R/32)/32)) (y) (hy : y∈upperClosedBall ((R/32)/32)) :
        |z x-z y|≤Hz*dist x y^β := hzH y (hdiv ▸ hy) x (hdiv ▸ hx)
    have hsub : closedBall (0:SpatialPoint) (2*(R/32)) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hOU
    obtain ⟨hHm,hHl⟩ := hevalH D F Z (a*ProfileHomotopy.tensorFactor tensorParameter) τ 0 U hU ht hsub hD hF hz1 hf hfactor firstBase hfDir (hsm eH heH') hhz 0
      ⟨mem_closedBall_self (by positivity),by simp⟩
    let W₀ := upperClosedBall r
    have hWv : W₀⊆V := inter_subset_left.trans ((closedBall_subset_closedBall (by linarith)).trans hOV)
    have hWu : W₀⊆U := inter_subset_left.trans ((closedBall_subset_closedBall (by linarith)).trans hOU)
    have hWf (y) (hy : y∈W₀) : y∈upperClosedBall (R/32) := ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
    have hWz (y) (hy : y∈W₀) : y∈upperClosedBall (R/1024) := ⟨closedBall_subset_closedBall hrR hy.1,hy.2⟩
    have hdata (y) (hy : y∈W₀) :
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2 ∧
        floor≤c.profileHeightInChart data scale hs z f y ∧ z y≤ceiling := by
      obtain ⟨hm',_,_,_,_,hfl,hce,_⟩ := hgeom y (hWu hy) hy.2
      exact ⟨hm'.trans hehalf,hfl,hce⟩
    have hmod (x) (hx : x∈W₀) (y) (hy : y∈W₀) (_ : dist x y<rFreeze) :
        ‖fderiv ℝ f x-fderiv ℝ f y‖≤Hf*dist x y^α ∧ |z x-z y|≤Hz*dist x y^β :=
      ⟨by simpa only [_root_.gradient,←map_sub,LinearIsometryEquiv.norm_map] using hfH x (hWf x hx) y (hWf y hy),
        hzH y (hWz y hy) x (hWz x hx)⟩
    have hor : (0:SpatialPoint)∈W₀ := ⟨mem_closedBall_self hr.le,by simp⟩
    let A := chartHeightAxial c data scale hs z f
    have hnear := near W₀ f z hWv hdata hmod
    have hell' := hco c data f z 0 (ht (hWu hor)) (hdata 0 hor).1 (hdata 0 hor).2.1 (hdata 0 hor).2.2
    have hentry (y) (hy : y∈W₀) : ∀ i j, |A y i j|≤M₀ := by
      obtain ⟨hnear',hdiag,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hgeom y (hWu hy) hy.2
      exact (hsource c data z f (c.tensorInCoordinates data) a τ h y (ht (hWu hy)) ha hh.le (hnear'.trans hed) hdiag hfl hce hK hcap hΓ).2.1
    have hsour := hload tensorParameter D F Z s e U ρ P₀ P₁ hehalf hU ht hD hF hf hz hface hmix hsecond hsRange hρ h₀ h₁ hweights
      (fun y hy => hgeom y hy.1 (show 0<y 0 from hy.2).le)
    apply hest U z f A (A 0) hU ((closedBall_subset_closedBall (by linarith)).trans hOU) hell'
    · intro y hy
      exact (hnear y hy 0 hor ((show dist y 0≤r from hy.1).trans_lt hrfr)).2.le
    · intro y hy
      have hv := hzH 0 (hWz 0 hor) y (hWz y hy)
      change |z y-z 0|≤Hz*dist y 0^β at hv
      rw [hzDir 0 (hWu hor) (by simp),sub_zero] at hv
      exact hv.trans (haAmp (dist y 0) dist_nonneg ((show dist y 0≤r from hy.1).trans_lt hram))
    · exact hentry
    · exact (chart_axial_continuous c data scale hs hU ht hz1 hf).2
    · exact hHm
    · exact hHl
    · exact hsour r hr ((closedBall_subset_closedBall (by linarith only [hrR,hR])).trans hOU)
        ((closedBall_subset_closedBall (by linarith only [hrR,hR])).trans hOV)
  · refine ⟨R/1024,by positivity,le_rfl,0,le_rfl,?_⟩
    intro tensorParameter D F Z a s U ρ P₀ P₁ f z O hU ht hOU hOV
    exact (hVball hOV).elim

end JSPPenrose.FixedAxisFreezing

#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_outer_second_c1_gradient
