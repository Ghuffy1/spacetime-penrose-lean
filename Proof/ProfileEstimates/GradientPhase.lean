module

public import ProfileEstimates.GradientDrop
public import JSPPenrose.CompactDivergence
public import JSPPenrose.ScalarInteriorH2
public import JSPPenrose.SupersolutionAmplitude
public import EllipticPdes.Regularity.Local.WeakSolution

@[expose] public section

noncomputable section
namespace JSPPenrose.GradientPhase

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace

private theorem reconstruct (v : SpatialPoint) : ∑ i, v i • spatialDirection i = v := by
  ext j
  simp [spatialDirection,Pi.single_apply]

/-- The affine correction with divergence minus b removes a positive constant
zero-order error in the deficit supersolution. The flux convention is
positive when integrated against the gradient of a nonnegative test. -/
def errorCorrection (center : SpatialPoint) (b : ℝ) (x : SpatialPoint) : SpatialPoint :=
  (-(b/3)) • (x-center)

theorem errorCorrection_norm_le (center : SpatialPoint) {b r : ℝ} (hb : 0 ≤ b)
    {x : SpatialPoint} (hx : x ∈ ball center r) : ‖errorCorrection center b x‖ ≤ b*r/3 := by
  have h : ‖x-center‖ ≤ r := (mem_ball.mp hx).le.trans_eq (by rfl)
  rw [errorCorrection,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  calc b/3*‖x-center‖ ≤ b/3*r := by gcongr
       _ = _ := by ring

theorem integral_test_errorCorrection (center : SpatialPoint) (b : ℝ)
    {U : Set SpatialPoint} (φ : SpatialPoint → ℝ)
    (ht : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hts : tsupport φ ⊆ U) :
    (∫ y in U, fderiv ℝ φ y (errorCorrection center b y)) = b*(∫ y in U, φ y) := by
  let chart := PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)
  let X : SpatialPoint → CartesianPoint := fun y => chart (y-center)
  have hX : ContDiff ℝ 1 X := chart.contDiff.comp (contDiff_id.sub contDiff_const)
  have hd (y) : spatialDivergence X y = 3 := by
    have h := chart.hasFDerivAt.comp y ((hasFDerivAt_id y).sub (hasFDerivAt_const center y))
    unfold spatialDivergence
    change ∑ i, fderiv ℝ (chart ∘ (id - fun _ => center)) y (spatialDirection i) i=_
    rw [h.fderiv]
    simp [chart,spatialDirection]
  have hx (y) : ∑ i, partialDerivative i φ y*X y i = fderiv ℝ φ y (y-center) := by
    rw [← reconstruct (y-center),map_sum]
    simp [partialDerivative,X,chart,mul_comm]
  have hi := integral_spatial_integrationByParts ht hX hc
  simp_rw [hd,hx] at hi
  have htsD : tsupport (fun y => fderiv ℝ φ y (y-center)) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro y hy
    by_contra hn
    apply hy
    change fderiv ℝ φ y (y-center) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn]; rfl
  have hDc : Continuous (fun y => fderiv ℝ φ y (y-center)) := (ht.continuous_fderiv one_ne_zero).clm_apply
    (continuous_id.sub continuous_const)
  have hD := hc.of_isClosed_subset (isClosed_tsupport _) htsD
  rw [integral_add (hDc.integrable_of_hasCompactSupport hD) ((ht.continuous.integrable_of_hasCompactSupport hc).mul_const 3),
    integral_mul_const] at hi
  have hUφ : (∫ y in U, φ y) = ∫ y, φ y := setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hts h)))
  have hUD : (∫ y in U, fderiv ℝ φ y (y-center)) = ∫ y, fderiv ℝ φ y (y-center) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x (x-center))
        (fun h => hy (hts (htsD h))))
  simp only [errorCorrection,map_smul,smul_eq_mul,integral_const_mul,hUD,hUφ]
  linarith only [congrArg (fun a : ℝ => b*a) hi]

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans

/-- The Sobolev value and vector-gradient representatives on an interior ball
are built from the actual classical deficit, including a.e. identification. -/
theorem exists_deficit_graph {U : Set SpatialPoint} (hU : IsOpen U) (c : SpatialPoint) (r : ℝ)
    (hclose : closedBall c r ⊆ U) (s : SpatialPoint → ℝ) (hs : ContDiffOn ℝ 1 s U) :
    ∃ g : H1amb (ball c r), g ∈ W12 (ball c r) ∧
      (g 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball c r)] s ∧
      vectorOfClasses (fun k => g k.succ) =ᵐ[volume.restrict (ball c r)] gradient s := by
  have hv := memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall c r)
    ball_subset_closedBall (hs.continuousOn.mono hclose)
  have hd (i : SpatialIndex) : MemLp (partialD i s) 2 (volume.restrict (ball c r)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall c r)
      ball_subset_closedBall (((hs.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        (continuousOn_const (c := spatialDirection i))).mono hclose)
  let g : H1amb (ball c r) := WithLp.toLp 2 (Fin.cons (hv.toLp s) (fun i => (hd i).toLp (partialD i s)))
  refine ⟨g, EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hv hd
    (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (hs.mono (ball_subset_closedBall.trans hclose))),
    hv.coeFn_toLp, ?_⟩
  filter_upwards [vectorOfClasses_ae (fun k : SpatialIndex => g k.succ),
    ae_all_iff.mpr (fun i => (hd i).coeFn_toLp)] with y hy hd'
  rw [hy]
  ext i
  simpa only [g,PiLp.toLp_apply,Fin.cons_succ,gradient_coordinate_apply,partialD_eq_partialDerivative] using hd' i

/-- Converting the bounded-load deficit inequality to the divergence-only
test class in the forced De Giorgi expansion theorem. -/
theorem corrected_deficit_weak (c : SpatialPoint) (r b : ℝ)
    (F : SpatialPoint → SpatialPoint) (hF : ContinuousOn F (closedBall c r))
    (hweak : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball c r → (∀ y, 0 ≤ φ y) →
      -(b*∫ y in ball c r, φ y) ≤ ∫ y in ball c r, fderiv ℝ φ y (F y))
    (test : EllipticPdes.testFunctions (ball c r)) (ht₀ : ∀ y, 0 ≤ test.val y) :
    0 ≤ ∫ y in ball c r, inner ℝ (F y+errorCorrection c b y) (gradient test.val y) := by
  let φ := test.val
  have ht : ContDiff ℝ 1 φ := test.property.1.of_le (by simp)
  have hFd : ContinuousOn (fun y => fderiv ℝ φ y (F y)) (closedBall c r) :=
    (ht.continuous_fderiv one_ne_zero).continuousOn.clm_apply hF
  have hLc : Continuous (errorCorrection c b) := by unfold errorCorrection; fun_prop
  have hLd := (ht.continuous_fderiv one_ne_zero).clm_apply hLc
  have h₁ : IntegrableOn (fun y => fderiv ℝ φ y (F y)) (ball c r) :=
    (hFd.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have h₂ : IntegrableOn (fun y => fderiv ℝ φ y (errorCorrection c b y)) (ball c r) :=
    (hLd.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have h := hweak φ ht test.property.2.1 test.property.2.2 ht₀
  change 0 ≤ ∫ y in ball c r, inner ℝ (F y+errorCorrection c b y) (gradient φ y)
  have hid (y : SpatialPoint) : inner ℝ (F y+errorCorrection c b y) (gradient φ y) =
      fderiv ℝ φ y (F y)+fderiv ℝ φ y (errorCorrection c b y) := by
    rw [real_inner_comm,inner_gradient_left,map_add]
  simp_rw [hid]
  rw [integral_add h₁ h₂,integral_test_errorCorrection c b φ ht test.property.2.1 test.property.2.2]
  linarith only [h]

open scoped ENNReal
private theorem memLp_on_ball_of_continuous {V : Type*} [NormedAddCommGroup V]
    {c : SpatialPoint} {r : ℝ} {F : SpatialPoint → V} (p : ℝ≥0∞)
    (hF : ContinuousOn F (closedBall c r)) : MemLp F p (volume.restrict (ball c r)) := by
  let _ : IsFiniteMeasure (volume.restrict (ball c r)) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨B,hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hF
  exact MemLp.of_bound ((hF.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet) B
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy => hB y (ball_subset_closedBall hy))

/-- A near-maximal slope at a single inner point forces a small exceptional
phase. The error threshold depends on ellipticity and prescribed phase mass.
The scalar test has a bounded zero-order load; the radial field moves it into
the divergence forcing before application of the scale-uniform positivity theorem. -/
theorem exists_classical_small_phase (κ Λ m : ℝ) (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (hm : 0 < m) :
    ∃ σ > (0:ℝ), ∃ θ > (0:ℝ), θ < 1 ∧
    ∀ (c : SpatialPoint) (r ℓ b d : ℝ), 0 < r → 0 < ℓ → 0 ≤ b → 0 ≤ d →
    ∀ U : Set SpatialPoint, IsOpen U → closedBall c r ⊆ U →
    ∀ (s : SpatialPoint → ℝ) (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
      (F B : SpatialPoint → SpatialPoint), ContDiffOn ℝ 1 s U →
      ContinuousOn F (closedBall c r) → ContinuousOn B (closedBall c r) →
      (∀ y ∈ ball c r, 0 ≤ s y) → (∀ y ∈ ball c r, F y=A y (gradient s y)+B y) →
      (∀ y ∈ ball c r, ‖A y‖ ≤ Λ) → (∀ y ∈ ball c r, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y ∈ ball c r, ‖B y‖ ≤ d) →
      (∀ φ : SpatialPoint → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ ball c r → (∀ y, 0 ≤ φ y) →
        -(b*∫ y in ball c r, φ y) ≤ ∫ y in ball c r, fderiv ℝ φ y (F y)) →
      r^(1/2:ℝ)*(eLpNorm (fun _ : SpatialPoint => d+b*r/3) 6 (volume.restrict (ball c r))).toReal ≤ σ*ℓ →
      (∃ x ∈ ball c (r/4), s x < ℓ*θ) →
      (volume.restrict (ball c (r/2))).real {y | ℓ ≤ s y} < m*r^3 := by
  obtain ⟨σ,hσ,θ,hθ,hθ',hphase⟩ := JSPPenrose.DeGiorgi.exists_scale_uniform_small_phase κ Λ m hκ hΛ hm
  refine ⟨σ,hσ,θ,hθ,hθ',?_⟩
  intro c r ℓ b d hr hl hb hd U hU hclose s A F B hs hF hB hs₀ hsplit hΛ' hκ' hd' hweak hsmall hnear
  let O := ball c r
  let μ := volume.restrict O
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨g,hg,hv,hgrad⟩ := exists_deficit_graph hU c r hclose s hs
  let corr := errorCorrection c b
  have hc : Continuous corr := by change Continuous (fun x : SpatialPoint => (-(b/3)) • (x-c)); fun_prop
  let P := fun y => F y+corr y
  let T := fun y => B y+corr y
  have hP := memLp_on_ball_of_continuous 2 (hF.add hc.continuousOn)
  have hT := memLp_on_ball_of_continuous 2 (hB.add hc.continuousOn)
  let p := hP.toLp P
  let t := hT.toLp T
  have hp : p =ᵐ[μ] P := hP.coeFn_toLp
  have ht : t =ᵐ[μ] T := hT.coeFn_toLp
  have he {pred : SpatialPoint → Prop} (h : ∀ y ∈ ball c r, pred y) :
      ∀ᵐ y ∂μ, pred y := (ae_restrict_mem isOpen_ball.measurableSet).mono h
  have hrepr : p =ᵐ[μ] (fun y => A y (vectorOfClasses (fun i => g i.succ) y)+t y) := by
    filter_upwards [hp,ht,hgrad,he hsplit] with y hp' ht' hg' hsplit'
    simp only [hp',ht',hg',P,T,hsplit',add_assoc]
  have htest (test : EllipticPdes.testFunctions O) (ht₀ : ∀ y, 0 ≤ test.val y) :
      0 ≤ ∫ y in O, inner ℝ (p y) (gradient test.val y) := by
    have h := corrected_deficit_weak c r b F hF hweak test ht₀
    apply h.trans_eq
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    rw [hy]
  have h6 : MemLp t 6 μ := (memLp_congr_ae ht).2 (memLp_on_ball_of_continuous 6 (hB.add hc.continuousOn))
  have hbd : ∀ᵐ y ∂μ, ‖t y‖ ≤ ‖d+b*r/3‖ := by
    filter_upwards [ht,ae_restrict_mem isOpen_ball.measurableSet] with y hy hball
    rw [hy,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (norm_add_le _ _).trans (add_le_add (hd' y hball) (errorCorrection_norm_le c hb hball))
  have h6small : r^(1/2:ℝ)*(eLpNorm t 6 μ).toReal ≤ σ*ℓ := by
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ENNReal.toReal_mono (memLp_const (d+b*r/3) (p := 6) (μ := μ)).ne
      (eLpNorm_mono_ae (Lp.stronglyMeasurable t).aestronglyMeasurable hbd)
  have hnr := show ball c (r/4) ⊆ O from ball_subset_ball (by linarith)
  have hnr' := show ball c (r/2) ⊆ O from ball_subset_ball (by linarith)

  have hfails : ¬ ∀ᵐ y ∂volume.restrict (ball c (r/4)), ℓ*θ ≤ g 0 y := by
    intro hall
    obtain ⟨x,hx,hx'⟩ := hnear
    have eq : (fun y => max (ℓ*θ) (s y)) =ᵐ[volume.restrict (ball c (r/4))] s := by
      filter_upwards [hall,ae_restrict_of_ae_restrict_of_subset hnr hv] with y hy hsg
      simpa only [hsg] using max_eq_right hy
    have hct := hs.continuousOn.mono (hnr.trans (ball_subset_closedBall.trans hclose))
    have hmax : ContinuousOn (fun y => max (ℓ*θ) (s y)) (ball c (r/4)) := by fun_prop
    have hpt := Measure.eqOn_open_of_ae_eq eq isOpen_ball hmax hct hx
    exact (not_le_of_gt hx') ((le_max_left _ _).trans_eq hpt)
  have h := hphase c r ℓ hr hl g hg A p t (he hκ') (he hΛ') hrepr htest h6 h6small
    (by filter_upwards [hv,he hs₀] with y hy h; rwa [hy]) hfails
  apply lt_of_eq_of_lt _ h
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hnr' hv] with y hy
  change (ℓ ≤ s y) ↔ (ℓ ≤ g 0 y)
  rw [hy]

open Manifold SmoothCoordinateChart FixedProfileJet GradientDrop
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- On an actual chart ball, the Bochner density bound yields precisely the
bounded-load weak supersolution used by the small-phase theorem. -/
theorem chart_deficit_bounded_load [T2Space M] (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    {U : Set SpatialPoint} (hU : IsOpen U) (hu : U ⊆ c.chart.target)
    (center : SpatialPoint) (r b : ℝ) (hclose : closedBall center r ⊆ U)
    (f : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hboch : ∀ y ∈ ball center r, -b ≤ c.bochnerDivergenceDensity data f y)
    (φ : SpatialPoint → ℝ) (ht : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hts : tsupport φ ⊆ ball center r) (hφ : ∀ y, 0 ≤ φ y) :
    -(b*∫ y in ball center r, φ y) ≤ ∫ y in ball center r, fderiv ℝ φ y (deficitFlux c data f y) := by
  let K := closedBall center r
  let O := ball center r
  have hOK : O ⊆ K := ball_subset_closedBall
  have h := c.integral_weighted_bochnerFlux_eq_neg_divergence data hint isOpen_ball (hOK.trans (hclose.trans hu))
    (hf.mono (hOK.trans hclose)) (weight := fun _ => 1) contDiffOn_const ht.contDiffOn hc hts
  have hz (i : SpatialIndex) (y : SpatialPoint) : partialDerivative i (fun _ => 1) y = 0 := by simp [partialDerivative]
  simp only [one_mul,hz,mul_zero,Finset.sum_const_zero,add_zero,neg_mul,integral_neg] at h
  have hint' (i : SpatialIndex) (_ : i ∈ Finset.univ) : IntegrableOn
      (fun y => c.bochnerFluxDensity data f i y*partialDerivative i φ y) O := by
    have hp : Continuous (partialDerivative i φ) := (ht.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((((c.bochnerFluxDensity_continuousOn data hU hu hf i).mul hp.continuousOn).mono hclose).integrableOn_compact
      (isCompact_closedBall center r)).mono_set hOK
  have hR := ((c.bochnerDivergenceDensity_continuousOn data hU hu hf).mul ht.continuous.continuousOn).mono hclose
  have heq : (∫ y in O, c.bochnerDivergenceDensity data f y*φ y) =
      ∫ y in O, fderiv ℝ φ y (deficitFlux c data f y) := by
    calc _ = -(∑ i, ∫ y in O, c.bochnerFluxDensity data f i y*partialDerivative i φ y) := by linarith only [h]
         _ = -(∫ y in O, ∑ i, c.bochnerFluxDensity data f i y*partialDerivative i φ y) := by
           rw [integral_finsetSum Finset.univ hint']
         _ = _ := by
           rw [← integral_neg]
           apply setIntegral_congr_fun isOpen_ball.measurableSet
           intro y _
           simp [deficitFlux,partialDerivative]
  change _ ≤ ∫ y in O, fderiv ℝ φ y (deficitFlux c data f y)
  rw [←heq,←neg_mul,←integral_const_mul]
  apply integral_mono_ae (((ht.continuous.integrable_of_hasCompactSupport hc).integrableOn).const_mul _)
    ((hR.integrableOn_compact (isCompact_closedBall center r)).mono_set hOK)
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  exact mul_le_mul_of_nonneg_right (hboch y hy) (hφ y)

/-- The density-weighted axial projector for the half squared-gradient
identity, represented as an operator on Euclidean coordinate gradients. -/
def chartDeficitPrincipal (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (y : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  ∑ k : SpatialIndex, (∑ i : SpatialIndex,
    (c.volumeDensity data y*chartHeightAxial c data scale hs Z f y i k/2) •
      (EuclideanSpace.proj i : SpatialPoint →L[ℝ] ℝ)).smulRight (spatialDirection k)

/-- The additive capillary and tensor drift in the same coordinates. -/
def chartDeficitDrift (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField) (y : SpatialPoint) :
    SpatialPoint :=
  ∑ k, (c.volumeDensity data y*chartNormalizedFirstForcing c data scale τ a hs f Z K y *
    jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) k) • spatialDirection k

theorem chart_deficit_constitutive_law
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a Q : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (hU : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U)
    {y : SpatialPoint} (hy : y ∈ U) (htrace : ChartTraceEquation c data scale τ a hs Z f K y) :
    deficitFlux c data f y = chartDeficitPrincipal c data scale hs f Z y
      (gradient (fun x => Q-c.profileSlopeSquareInChart data f x) y) +
      chartDeficitDrift c data scale τ a hs f Z K y := by
  rw [chart_deficit_flux_representation c data scale a τ Q hs hU hu f Z K hf hy htrace]
  dsimp only [chartDeficitPrincipal,chartDeficitDrift]
  have proj (j : SpatialIndex) (v : SpatialPoint) : (EuclideanSpace.proj j : SpatialPoint →L[ℝ] ℝ) v = v j := rfl
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply,smul_apply,proj,
    smul_eq_mul,gradient_coordinate_apply,←Finset.sum_add_distrib,←add_smul]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun z : ℝ => z • spatialDirection k)
  simp only [mul_add,Fin.sum_univ_three]
  ring

private theorem l6_constant_on_ball (c : SpatialPoint) (r α : ℝ) (hα : 0 ≤ α) :
    (eLpNorm (fun _ : SpatialPoint => α) 6 (volume.restrict (ball c r))).toReal =
      α*(volume.real (ball c r))^(1/6:ℝ) := by
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow,Measure.restrict_apply_univ]
  norm_num [Real.norm_eq_abs,abs_of_nonneg hα,measureReal_def]

/-- The small-phase theorem for the actual chart first trace has no weak
equation or Sobolev graph as a hypothesis. The input constants are explicit
local bounds on the actual density-weighted principal, drift, Bochner load,
and slope. No derivative of the prescribed scalar occurs. -/
theorem exists_chart_small_phase [T2Space M] (κ Λ m : ℝ) (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (hm : 0 < m) :
    ∃ σ > (0:ℝ), ∃ θ > (0:ℝ), θ < 1 ∧
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      (∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y) →
    ∀ U : Set SpatialPoint, IsOpen U → U ⊆ c.chart.target →
    ∀ (center : SpatialPoint) (r ℓ b d : ℝ), 0 < r → 0 < ℓ → 0 ≤ b → 0 ≤ d →
      closedBall center r ⊆ U →
    ∀ (scale τ a Q : ℝ) (hscale : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField),
      ContDiffOn ℝ 2 f U →
      (∀ y ∈ ball center r, ChartTraceEquation c data scale τ a hscale Z f K y) →
      let A := chartDeficitPrincipal c data scale hscale f Z
      let B := chartDeficitDrift c data scale τ a hscale f Z K
      let s := fun y => Q-c.profileSlopeSquareInChart data f y
      ContinuousOn B (closedBall center r) → (∀ y ∈ ball center r, 0 ≤ s y) →
      (∀ y ∈ ball center r, ‖A y‖ ≤ Λ) →
      (∀ y ∈ ball center r, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y ∈ ball center r, ‖B y‖ ≤ d) →
      (∀ y ∈ ball center r, -b ≤ c.bochnerDivergenceDensity data f y) →
      r^(1/2:ℝ)*((d+b*r/3)*(volume.real (ball center r))^(1/6:ℝ)) ≤ σ*ℓ →
      (∃ x ∈ ball center (r/4), s x < ℓ*θ) →
      (volume.restrict (ball center (r/2))).real {y | ℓ ≤ s y} < m*r^3 := by
  obtain ⟨σ,hσ,θ,hθ,hθ',h⟩ := exists_classical_small_phase κ Λ m hκ hΛ hm
  refine ⟨σ,hσ,θ,hθ,hθ',?_⟩
  intro c data hint U hU hu center r ℓ b d hr hl hb hd hclose scale τ a Q hscale f Z K hf htrace
    A B s hB hs₀ hΛ' hκ' hd' hboch hn hnear
  have hs : ContDiffOn ℝ 1 s U := contDiffOn_const.sub (fun y hy =>
    (c.profileSlopeSquareInChart_contDiffAt data (hu hy) (hf.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
  have hF : ContinuousOn (deficitFlux c data f) U := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    exact (c.bochnerFluxDensity_continuousOn data hU hu hf i).smul continuousOn_const
  apply h center r ℓ b d hr hl hb hd U hU hclose s A (deficitFlux c data f) B hs (hF.mono hclose) hB hs₀
    (fun y hy => chart_deficit_constitutive_law c data scale τ a Q hscale hU hu f Z K hf (hclose (ball_subset_closedBall hy)) (htrace y hy)) hΛ' hκ' hd'
    (chart_deficit_bounded_load c data hint hU hu center r b hclose f hf hboch) _ hnear
  rwa [l6_constant_on_ball center r _ (by positivity)]

/-- Normalized interior Hessian flattening. For any target deficit scale u,
choose positive thresholds for the drift, scalar load and near-maximal
point before the fields. The resulting cutoff energy is O(u). In particular,
sending u to zero gives a vanishing energy modulus on a fixed smaller ball. -/
theorem normalized_chart_energy_of_near_maximum [T2Space M]
    (center : SpatialPoint) (κ Λ L u : ℝ) (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hu₀ : 0 < u) :
    ∃ δ > (0:ℝ), ∃ γ > (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      (∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y) →
    ∀ U : Set SpatialPoint, IsOpen U → U ⊆ c.chart.target → closedBall center 1 ⊆ U →
    ∀ (scale τ a Q : ℝ) (hscale : 0 < scale) (f Z η E : SpatialPoint → ℝ) (K : TensorField),
      ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 η U → ContinuousOn E U →
      (∀ y ∈ ball center 1, ChartTraceEquation c data scale τ a hscale Z f K y) →
      let A := chartDeficitPrincipal c data scale hscale f Z
      let B := chartDeficitDrift c data scale τ a hscale f Z K
      let s := fun y => Q-c.profileSlopeSquareInChart data f y
      let J := closedBall center (1/3)
      ContinuousOn B (closedBall center 1) →
      (∀ y ∈ U, 0 ≤ s y) → (∀ y ∈ J, s y ≤ 1) →
      (∀ y ∈ ball center 1, ‖A y‖ ≤ Λ) →
      (∀ y ∈ ball center 1, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y ∈ ball center 1, ‖B y‖ ≤ δ) →
      (∀ y ∈ ball center 1, 0 ≤ E y) →
      (∀ y ∈ ball center 1, E y-δ ≤ c.bochnerDivergenceDensity data f y) →
      HasCompactSupport η → tsupport η ⊆ interior J →
      (∀ y ∈ J, 0 ≤ η y) → (∀ y ∈ J, η y ≤ 1) → (∀ y ∈ J, ‖fderiv ℝ η y‖ ≤ L) →
      (∃ x ∈ ball center (1/4), s x < γ) →
      (∫ y in J, E y*η y^2) ≤ flatEnergyConstant κ Λ L*(2*volume.real J+1)*u := by
  obtain ⟨σ,hσ,θ,hθ,_,hphase⟩ := exists_chart_small_phase (M := M) κ Λ (u^2) hκ hΛ (by positivity)
  let V := (volume.real (ball center 1))^(1/6:ℝ)
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  let δ := min u (σ*u/(2*(V+1)))
  have hδ : 0 < δ := lt_min hu₀ (div_pos (mul_pos hσ hu₀) (by positivity))
  have hδu : δ ≤ u := min_le_left _ _
  have hδσ : δ*(2*(V+1)) ≤ σ*u := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,u*θ,mul_pos hu₀ hθ,?_⟩
  intro c data hint U hU hu hclose scale τ a Q hscale f Z η E K hf hη hE htrace
    A B s J hB hs₀ hs₁ hA hAc hδB hE₀ hboch hηc hηJ hη₀ hη₁ hηL hnear
  have h01 : ball center 1 ⊆ U := ball_subset_closedBall.trans hclose
  have hJhalf : J ⊆ ball center (1/2) := closedBall_subset_ball (by norm_num)
  have hJ1 : J ⊆ ball center 1 := hJhalf.trans (ball_subset_ball (by norm_num))
  have hJU := hJ1.trans h01
  have hcompact : IsCompact J := isCompact_closedBall _ _
  have hS : ContDiffOn ℝ 1 s U := contDiffOn_const.sub (fun y hy =>
    (c.profileSlopeSquareInChart_contDiffAt data (hu hy) (hf.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
  have hnorm : (1:ℝ)^(1/2:ℝ) *((δ+δ*1/3)*V) ≤ σ*u := by
    rw [Real.one_rpow]
    nlinarith only [hδσ, mul_nonneg hδ.le hV,hδ.le]
  have hmass := hphase c data hint U hU hu center 1 u δ δ one_pos hu₀ hδ.le hδ.le hclose
    scale τ a Q hscale f Z K hf htrace hB (fun y hy => hs₀ y (h01 hy)) hA hAc hδB
    (fun y hy => by linarith only [hboch y hy,hE₀ y hy]) hnorm hnear
  change (volume.restrict (ball center (1/2))).real {y | u ≤ s y} < u^2*1^3 at hmass
  rw [one_pow,mul_one,measureReal_restrict_apply' isOpen_ball.measurableSet] at hmass
  let bad := {y | y ∈ J ∧ u ≤ s y}
  have hbad : MeasurableSet bad := (hcompact.isClosed.isClosed_le continuousOn_const
    (hS.continuousOn.mono hJU)).measurableSet
  have hm : volume.real bad ≤ u^2 := hmass.le.trans' (measureReal_mono (show bad ⊆ {y | u ≤ s y} ∩ ball center (1/2) from
    fun y hy => ⟨hy.2,hJhalf hy.1⟩) (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top))
  have hsq := deficit_square_of_small_exception hcompact hbad (fun _ hy => hy.1)
    (hS.continuousOn.mono hJU) (fun y hy => hs₀ y (hJU hy)) hs₁
    (fun y hy hny => le_of_not_ge (fun h => hny ⟨hy,h⟩)) hm
  have hcoeff (y : SpatialPoint) (hy : y ∈ J) :
      κ*‖fderiv ℝ s y‖^2-u*‖fderiv ℝ s y‖ ≤ fderiv ℝ s y (deficitFlux c data f y) ∧
      ‖deficitFlux c data f y‖ ≤ Λ*‖fderiv ℝ s y‖+u := by
    let D := fderiv ℝ s y
    let v := gradient s y
    have hn : ‖D‖ = ‖v‖ := by rw [show D=InnerProductSpace.toDual ℝ SpatialPoint v from toDual_gradient.symm]; simp
    let P := fun _ : SpatialPoint →L[ℝ] ℝ => A y v
    have hinner : D (P D) = inner ℝ (A y v) v := by rw [real_inner_comm,inner_gradient_left]
    have hsplit := chart_deficit_constitutive_law c data scale τ a Q hscale hU hu f Z K hf (hJU hy) (htrace y (hJ1 hy))
    change deficitFlux c data f y=A y v+B y at hsplit
    apply deficit_flux_bounds_of_ellipticity D P _ κ Λ u
    · rw [hn,hinner]; exact hAc y (hJ1 hy) v
    · rw [hn]; exact ((A y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hA y (hJ1 hy)) (norm_nonneg _))
    · change ‖deficitFlux c data f y-A y v‖ ≤ u
      rw [hsplit,add_sub_cancel_left]
      exact (hδB y (hJ1 hy)).trans hδu
  have hfinal := chart_near_maximal_gradient_energy c data hint hU hcompact hJU hu f η E Q κ Λ L u
    hκ hΛ hL hu₀ hf hη hE hηc hηJ hη₀ hη₁ hηL (fun y hy => hE₀ y (hJ1 hy)) (fun y hy => by
      linarith only [hboch y (hJ1 hy),hδu]) (fun y hy => sub_nonneg.mp (hs₀ y hy))
    (fun y hy => (hcoeff y hy).1) (fun y hy => (hcoeff y hy).2)
  have hC : 0 ≤ flatEnergyConstant κ Λ L := by unfold flatEnergyConstant; positivity
  apply hfinal.trans
  change flatEnergyConstant κ Λ L*(volume.real J*u+(∫ y in J, s y^2)/u) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hdiv : (∫ y in J, s y^2)/u ≤ (volume.real J+1)*u := (div_le_iff₀ hu₀).2 (by nlinarith only [hsq])
  linarith only [hdiv]

end JSPPenrose.GradientPhase
