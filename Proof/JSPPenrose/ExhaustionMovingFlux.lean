import JSPPenrose.ExhaustionMovingIntegral

/-! Continuity of the exact scalar flux and source along convergent coordinate points and jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)


omit [T2Space M] in
theorem chart_coefficients (d : SmoothInitialData M) (c : SmoothCoordinateChart M)
    {K : Set SpatialPoint} (ht : K ⊆ c.chart.target) :
    ContinuousOn (frame d c) K ∧ ContinuousOn (density d c) K ∧ ContinuousOn (forceTensor d c) K := by
  have matrix : ContinuousOn (fun y => (c.metricInCoordinates d y)⁻¹) K := fun y hy =>
    (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt d (ht hy))
      (c.metricInCoordinates_posDef d (ht hy)).det_pos.ne').continuousAt.continuousWithinAt
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_⟩
  · exact positiveMatrixFrame_continuous (fun y : K => (c.metricInCoordinates d y)⁻¹)
      matrix.domRestrict (fun y => (c.metricInCoordinates_posDef d (ht y.2)).inv.posSemidef)
  · intro y hy
    have entry (i j : SpatialIndex) : ContDiffAt ℝ (⊤:ℕ∞)
        (fun x => c.metricInCoordinates d x i j) y :=
      (tensorEntryMap i j).contDiff.contDiffAt.comp y (c.metricInCoordinates_contDiffAt d (ht hy))
    exact ((contDiffAt_tensor_det entry).continuousAt.sqrt).continuousWithinAt
  exact CoordinateInitialData.matrixForm_contDiff.continuous.comp_continuousOn
    (fun y hy => (c.tensorInCoordinates_contDiffAt d (ht hy)).continuousAt.continuousWithinAt)

omit [T2Space M] in
theorem JetConvergence.moving {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {R : ℝ} (h : JetConvergence f g R) {K : Set SpatialPoint} (hk : K ⊆ ball 0 R) :
    MovingLimit K f g ∧ MovingLimit K (fun i => _root_.gradient (f i)) (_root_.gradient g) := by
  refine ⟨moving_of_uniform h.regular.continuousOn h.continuous_limit hk,?_⟩
  intro φ hφ y hy x hx lim
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.tendsto.comp
    (moving_of_uniform (h.regular.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      h.derivative hk φ hφ y hy x hx lim)

omit [T2Space M] in
theorem moving_flux (c : SmoothCoordinateChart M) {K : Set SpatialPoint}
    (ht : K ⊆ c.chart.target) {f z : ℕ → SpatialPoint → ℝ} {g w : SpatialPoint → ℝ} {R : ℝ}
    (hk : K ⊆ ball 0 R) (hf : JetConvergence f g R) (hz : JetConvergence z w R) :
    MovingLimit K (fun i => P.flux c (f i) (z i)) (P.flux c g w) ∧
    MovingLimit K (fun i => P.force c (f i) (z i)) (P.force c g w) := by
  obtain ⟨hframe,hvol,hK⟩ := chart_coefficients data c ht
  let Y := K × ℝ × SpatialPoint
  let loc := fun a : Y => a.1.val
  have h₁ := metricProfileFlux_continuous P.n P.positive (frame data c ∘ loc)
    (hframe.domRestrict.comp continuous_fst) (density data c ∘ loc)
    (fun a : Y => a.2.1) (hvol.domRestrict.comp continuous_fst) continuous_snd.fst
  have h₂ := metricProfileSource_continuous P.n P.positive (frame data c ∘ loc)
    (hframe.domRestrict.comp continuous_fst) (density data c ∘ loc)
    (fun a : Y => a.2.1) (hvol.domRestrict.comp continuous_fst) continuous_snd.fst
    (forceTensor data c ∘ loc) (hK.domRestrict.comp continuous_fst)
    (fun a : Y => a.2.2) continuous_snd.snd
  obtain ⟨fv,fd⟩ := hf.moving hk
  obtain ⟨zv,zd⟩ := hz.moving hk
  have state (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (y : ℕ → SpatialPoint)
      (hy : ∀ n, y n ∈ K) (x : SpatialPoint) (hx : x ∈ K) (lim : Tendsto y atTop (𝓝 x)) :=
    ((show Tendsto (fun n => (⟨y n,hy n⟩ : K)) atTop (𝓝 (⟨x,hx⟩:K)) from tendsto_subtype_rng.mpr lim).prodMk_nhds
      ((zv φ hφ y hy x hx lim).prodMk_nhds (zd φ hφ y hy x hx lim))).prodMk_nhds
      (fd φ hφ y hy x hx lim)
  constructor
  · intro φ hφ y hy x hx lim
    simp only [flux,metricViscousProfileFlux_eq,zero_smul,add_zero]
    have t := (h₁.tendsto _).comp (state φ hφ y hy x hx lim)
    simpa only [Function.comp_def,loc,metricProfileFlux,profileSpatialFlux] using! t
  intro φ hφ y hy x hx lim
  have vol : Tendsto (fun i => density data c (y i)) atTop (𝓝 (density data c x)) :=
    (hvol x hx).tendsto.comp (tendsto_inf.mpr ⟨lim,
      tendsto_principal.mpr (Eventually.of_forall hy)⟩)
  have t := ((h₂.tendsto _).comp (state φ hφ y hy x hx lim)).sub
    ((vol.const_mul P.τ).mul (fv φ hφ y hy x hx lim))
  simpa only [Function.comp_def,loc,force,load,metricProfileSource,profileTensorSource] using! t

end JSPPenrose.FixedProfileJet.ExhaustionData
