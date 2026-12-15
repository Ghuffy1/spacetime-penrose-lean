import CompactChartMass
import JSPPenrose.ManifoldLocalizationEnergy

/-! The physical equation may be tested against a C¹ manifold function whose
compact support lies in a single interior coordinate ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Bundle Set Metric MeasureTheory Filter Manifold SmoothCoordinateChart ManifoldMixedGraph
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance cutTestMeas : MeasurableSpace M := borel M
local instance cutTestBorel : BorelSpace M := ⟨rfl⟩

def physicalTestWork (data : SmoothInitialData M) (p : OriginalProfileInput M) (V : M → ℝ) (q : M) : ℝ :=
  physicalFluxPair data p.function p.prescribed p.scale p.homotopy p.hscale V q+
    IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
      p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty q*V q

omit [T2Space M] in
theorem physical_test_work_off (data : SmoothInitialData M) (p : OriginalProfileInput M) (V : M → ℝ) {q : M}
    (off : q∉tsupport V) : physicalTestWork data p V q=0 := by
  have germ : V=ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp off
  have grad : data.gradient V q=0 := by
    rw [data.gradient_eq_of_eventuallyEq germ]
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold SmoothInitialData.gradient
    simp only [mvfderiv_zero,map_zero]
  simp [physicalTestWork,physicalFluxPair,grad,image_eq_zero_of_notMem_tsupport off]

omit [T2Space M] in
theorem compact_test_in_chart_coordinates (c : SmoothCoordinateChart M) (V : M → ℝ)
    (hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 V) (hk : HasCompactSupport V) (hs : tsupport V⊆c.chart.source) :
    ∃ v : SpatialPoint → ℝ, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
      tsupport v⊆c.chart '' tsupport V ∧ EqOn v (V ∘ c.chart.symm) c.chart.target := by
  classical
  let v := c.chart.target.indicator (V ∘ c.chart.symm)
  let K := c.chart '' tsupport V
  have comp : IsCompact K := hk.image_of_continuousOn (c.chart.continuousOn.mono hs)
  have sub : tsupport v⊆K := by
    apply closure_minimal _ comp.isClosed
    intro y hy
    by_cases ht : y∈c.chart.target
    · refine ⟨c.chart.symm y,subset_tsupport V ?_,c.chart.right_inv ht⟩
      exact fun hz => hy (by simpa only [v,indicator_of_mem ht,Function.comp_apply] using hz)
    · exact (hy (indicator_of_notMem ht _)).elim
  have inTarget : K⊆c.chart.target := by rintro _ ⟨q,hq,rfl⟩; exact c.chart.map_source (hs hq)
  have eq : EqOn v (V ∘ c.chart.symm) c.chart.target := fun _ hy => indicator_of_mem hy _
  refine ⟨v,contDiff_iff_contDiffAt.mpr ?_,comp.of_isClosed_subset (isClosed_tsupport _) sub,sub,eq⟩
  intro y
  by_cases inK : y∈tsupport v
  · have ht := inTarget (sub inK)
    exact (c.scalar_contDiffAt_of_contMDiffAt_one V ht hv.contMDiffAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (c.chart.open_target.mem_nhds ht) eq)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp inK)

set_option maxHeartbeats 750000 in
/-- Both integrability and signed balance are in the actual physical volume.
The test can have just one continuous derivative. -/
theorem physical_C1_test_on_chart_ball (data : SmoothInitialData M) (p : OriginalProfileInput M) {D : Set M}
    (sol : RegularVariationalCut data p D) (c : SmoothCoordinateChart M) (hint : c.chart.source⊆(𝓡∂ 3).interior M)
    (U : Set SpatialPoint) (ho : IsOpen U) (ht : U⊆c.chart.target) (hD : MapsTo c.chart.symm U (interior D))
    (x : SpatialPoint) (r : ℝ) (contained : closedBall x r⊆U) (hρ : Continuous p.sourceWeight)
    (h₀ : Continuous p.penaltyZero) (h₁ : Continuous p.penaltyOne) (hp : Continuous p.penalty)
    (V : M → ℝ) (hV : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 V) (compactV : HasCompactSupport V)
    (support : tsupport V⊆c.chart.source ∩ c.chart ⁻¹' ball x r) :
    Integrable (physicalTestWork data p V) data.volume ∧ (∫ q, physicalTestWork data p V q ∂data.volume)=0 := by
  obtain ⟨v,vc,vk,vs,veq⟩ := compact_test_in_chart_coordinates c V hV compactV (support.trans inter_subset_left)
  have inBall : tsupport v⊆ball x r := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := vs hy
    exact (support hq).2
  let K := closedBall x r
  let patch := c.chart.symm '' K
  let f := p.function ∘ c.chart.symm
  let z := p.prescribed ∘ c.chart.symm
  let J := fun y => originalSecondCoefficient c data p.scale p.hscale f z y (_root_.gradient z y)+
    originalSecondDrift c data p.scale p.homotopy p.hscale f z (c.tensorInCoordinates data) y
  let S := canonicalCoordinateBulk c data p.scale p.homotopy p.delta p.capillarity p.epsilon p.penaltySize
    p.hscale f z (c.tensorInCoordinates data) (p.sourceWeight ∘ c.chart.symm) (p.penaltyZero ∘ c.chart.symm)
    (p.penaltyOne ∘ c.chart.symm) p.penalty
  let l := fun y => fderiv ℝ v y (J y)
  let d := fun y => S y*v y
  let w := fun y => (l y+d y)/c.volumeDensity data y
  let work := physicalTestWork data p V
  have Freg (y : SpatialPoint) (hy : y∈U) := (sol.first_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy))
  have Zreg (y : SpatialPoint) (hy : y∈U) := (sol.second_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy))
  have fc : ContDiffOn ℝ 2 f U := fun y hy => (c.scalar_contDiffAt_of_contMDiffAt_two _ (ht hy) (Freg y hy)).contDiffWithinAt
  have zc : ContDiffOn ℝ 1 z U := fun y hy => (c.scalar_contDiffAt_of_contMDiffAt_one _ (ht hy) (Zreg y hy)).contDiffWithinAt
  have coeff := original_second_coefficients_continuous c data p.scale p.homotopy p.hscale ho ht f z fc zc
  have gc : ContinuousOn (_root_.gradient z) U := fun y hy =>
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (((zc.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
  have jc : ContinuousOn J U := (coeff.1.clm_apply gc).add coeff.2
  have kc : ContinuousOn (c.tensorInCoordinates data) U := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr fun j => fun y hy => (chart_prepared_tensor_regular c data y (ht hy) i j).continuousAt.continuousWithinAt
  have cs (g : M → ℝ) (hg : Continuous g) : ContinuousOn (g ∘ c.chart.symm) U := hg.comp_continuousOn (c.chart.continuousOn_symm.mono ht)
  have sc : ContinuousOn S U := canonical_coordinate_bulk_continuousOn c data p.scale p.homotopy p.delta p.capillarity
    p.epsilon p.penaltySize p.hscale ho ht f z _ fc zc kc _ _ _ p.penalty (cs _ hρ) (cs _ h₀) (cs _ h₁) hp
  have lc : ContinuousOn l U := (vc.continuous_fderiv one_ne_zero).continuousOn.clm_apply jc
  have dc : ContinuousOn d U := sc.mul vc.continuous.continuousOn
  have wc : ContinuousOn w U := (lc.add dc).div ((c.volumeDensity_continuousOn data).mono ht) (fun _ hy => (c.volumeDensity_pos data (ht hy)).ne')
  have matchW (y : SpatialPoint) (hy : y∈U) : work (c.chart.symm y)=w y := by
    apply (eq_div_iff (c.volumeDensity_pos data (ht hy)).ne').mpr
    have dV : v=ᶠ[𝓝 y] V ∘ c.chart.symm := eventuallyEq_of_mem (c.chart.open_target.mem_nhds (ht hy)) veq
    have flux := physical_flux_in_chart c data p.function p.prescribed V p.scale p.homotopy p.hscale y (ht hy)
      ((Freg y hy).mdifferentiableAt (by norm_num)) ((Zreg y hy).mdifferentiableAt one_ne_zero) (hV.mdifferentiableAt one_ne_zero)
    have source := original_chart_scalar_bulk c data p.function p.prescribed p.scale p.homotopy p.delta p.capillarity
      p.epsilon p.penaltySize p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty y (ht hy) (Freg y hy) (Zreg y hy)
    dsimp only [work,physicalTestWork,l,d]
    rw [dV.fderiv_eq,flux,show S y=_ from source,veq (ht hy)]
    simp only [Function.comp_apply]
    ring
  have comp : IsCompact K := isCompact_closedBall _ _
  have target := contained.trans ht
  have cpatch : IsCompact patch := comp.image_of_continuousOn (c.chart.continuousOn_symm.mono target)
  have back (q : M) (hq : q∈patch) : c.chart q∈K ∧ q∈c.chart.source := by
    obtain ⟨y,hy,rfl⟩ := hq
    exact ⟨(c.chart.right_inv (target hy)).symm ▸ hy,c.chart.map_target (target hy)⟩
  have pull : ContinuousOn work patch := ((wc.mono contained).comp (c.chart.continuousOn.mono fun q hq => (back q hq).2)
    (fun q hq => (back q hq).1)).congr (fun q hq => by simpa only [Function.comp_apply,c.chart.left_inv (back q hq).2] using matchW (c.chart q) (contained (back q hq).1))
  have van (q : M) (out : q∉patch) : work q=0 := by
    apply physical_test_work_off
    exact fun h => out ⟨c.chart q,ball_subset_closedBall (support h).2,c.chart.left_inv (support h).1⟩
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun q hq => not_not.mp (fun h => hq (van q h))).mp
    (pull.integrableOn_compact cpatch),?_⟩
  have innerU : ball x r⊆U := ball_subset_closedBall.trans contained
  have eqn := original_second_weak_on_ball D c data p.function p.prescribed p.scale p.homotopy p.delta p.capillarity
    p.epsilon p.penaltySize p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty sol.interior_equation hint ho ht
    x r contained (fun y hy => ⟨hD (innerU hy),hint (c.chart.map_target (ht (innerU hy)))⟩) fc zc
  have weak := cut_C1_test_identity x r contained J (fun y => -S y) jc sc.neg eqn v vc vk inBall
  have eqL : (∫ y in ball x r, l y)=-(∫ y in ball x r, d y) := by
    have point (y : SpatialPoint) : inner ℝ (J y) (_root_.gradient v y)=l y :=
      (real_inner_comm _ _).trans (_root_.inner_gradient_left (f:=v) (x:=y) (y:=J y))
    simpa only [point,neg_mul,integral_neg,d] using weak
  have onBall : (∫ y in ball x r, l y+d y)=0 := by
    rw [integral_add (((lc.mono contained).integrableOn_compact comp).mono_set ball_subset_closedBall)
      (((dc.mono contained).integrableOn_compact comp).mono_set ball_subset_closedBall),eqL,neg_add_cancel]
  have zero (y : SpatialPoint) (out : y∉ball x r) : l y+d y=0 := by
    have hv : y∉tsupport v := fun h => out (inBall h)
    simp [l,d,fderiv_of_notMem_tsupport ℝ hv,image_eq_zero_of_notMem_tsupport hv]
  calc
    _ = ∫ q in patch, work q ∂data.volume := (setIntegral_eq_integral_of_forall_compl_eq_zero van).symm
    _ = ∫ y in K, c.volumeDensity data y*w y := integral_on_compact_chart_image c data (fun q hq => hint hq)
      K comp target w work (wc.mono contained) (fun y hy => matchW y (contained hy))
    _ = ∫ y in K, l y+d y := setIntegral_congr_fun comp.measurableSet fun y hy => by
      change c.volumeDensity data y*((l y+d y)/c.volumeDensity data y)=_
      field_simp [(c.volumeDensity_pos data (target hy)).ne']
    _ = ∫ y, l y+d y := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => zero y (fun h => hy (ball_subset_closedBall h)))
    _ = ∫ y in ball x r, l y+d y := (setIntegral_eq_integral_of_forall_compl_eq_zero zero).symm
    _ = 0 := onBall

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_C1_test_on_chart_ball
