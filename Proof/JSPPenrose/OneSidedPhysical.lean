module
public import JSPPenrose.FlatSeeley
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open FlatDirichlet CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

private theorem hess_germ (g : TensorField) {u v : SpatialPoint → ℝ} {x : SpatialPoint}
    (he : u =ᶠ[𝓝 x] v) : coordinateHessian g u x = coordinateHessian g v x := by
  have hd (i) : partialDerivative i u =ᶠ[𝓝 x] partialDerivative i v :=
    (he.fderiv (𝕜:=ℝ)).mono fun y hy => congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i)) hy
  ext i j
  simp only [coordinateHessian,partialDerivative,(hd j).fderiv_eq,he.fderiv_eq]

private theorem jet_germ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) {F F' Z Z' : M → ℝ}
    (x : SpatialPoint) (hx:x∈c.chart.target)
    (hF : F' =ᶠ[𝓝 (c.chart.symm x)] F) (hZ : Z' =ᶠ[𝓝 (c.chart.symm x)] Z) :
    chartFirstJet c data F' Z' x = chartFirstJet c data F Z x := by
  have ef := hF.comp_tendsto (c.chart.continuousAt_symm hx)
  have ez := hZ.comp_tendsto (c.chart.continuousAt_symm hx)
  simp only [chartFirstJet,ef.fderiv_eq,ez.fderiv_eq,ez.self_of_nhds,hess_germ _ ef]

/-- Replacing one-sided coordinate fields by ambient representatives preserves the
full physical first equation on the open positive part; the PDE is entirely local. -/
theorem restrict_to_positive_representatives
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (D : Set M) (F Z : M → ℝ)
    (a scale τ : ℝ) (hs:0<scale) (U:Set SpatialPoint) (f z:SpatialPoint → ℝ)
    (hU:IsOpen U) (ht:U⊆c.chart.target)
    (hdom : ∀ y∈U ∩ spatialPositiveSide 0, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M)
    (hF : ∀ y∈U ∩ spatialPositiveSide 0, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y))
    (htrace : SolvesFirstTrace D data F Z a scale τ hs)
    (hf : EqOn f (F ∘ c.chart.symm) (U ∩ spatialPositiveSide 0))
    (hz : EqOn z (Z ∘ c.chart.symm) (U ∩ spatialPositiveSide 0)) :
    ∃ (D' : Set M) (F' Z' : M → ℝ),
      (∀ y∈U ∩ spatialPositiveSide 0, c.chart.symm y∈interior D' ∩ (𝓡∂ 3).interior M) ∧
      (∀ y∈U ∩ spatialPositiveSide 0, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F' (c.chart.symm y)) ∧
      SolvesFirstTrace D' data F' Z' a scale τ hs ∧ EqOn (F' ∘ c.chart.symm) f U ∧ EqOn (Z' ∘ c.chart.symm) z U := by
  let O := U ∩ spatialPositiveSide 0
  have hO : IsOpen O := hU.inter (isOpen_lt continuous_const FlatSeeley.coord.continuous)
  let D' := c.chart.symm '' O
  have hD' : IsOpen D' := c.chart.isOpen_image_symm_of_subset_target hO (inter_subset_left.trans ht)
  let F' := f ∘ c.chart
  let Z' := z ∘ c.chart
  have hFc : EqOn (F' ∘ c.chart.symm) f U := fun y hy => by simp [F',c.chart.right_inv (ht hy)]
  have hZc : EqOn (Z' ∘ c.chart.symm) z U := fun y hy => by simp [Z',c.chart.right_inv (ht hy)]
  have sameF (p) (hp:p∈D') : F' =ᶠ[𝓝 p] F := by
    filter_upwards [hD'.mem_nhds hp] with q hq
    obtain ⟨y,hy,rfl⟩ := hq
    exact (hFc hy.1).trans (hf hy)
  have sameZ (p) (hp:p∈D') : Z' =ᶠ[𝓝 p] Z := by
    filter_upwards [hD'.mem_nhds hp] with q hq
    obtain ⟨y,hy,rfl⟩ := hq
    exact (hZc hy.1).trans (hz hy)
  refine ⟨D',F',Z',fun y hy => ⟨hD'.interior_eq.symm ▸ mem_image_of_mem _ hy,(hdom y hy).2⟩,
    fun y hy => (hF y hy).congr_of_eventuallyEq (sameF _ (mem_image_of_mem _ hy)),?_,hFc,hZc⟩
  intro c' y hy hp
  have hm := interior_subset hp.1
  obtain ⟨x,hx,hxy⟩ := (show c'.chart.symm y∈c.chart.symm '' O from hm)
  have hbase := htrace c' y hy (hxy ▸ hdom x hx)
  have he := sameF _ hm
  exact ⟨hbase.1.congr_of_eventuallyEq (he.comp_tendsto (c'.chart.continuousAt_symm hy)),
    (jet_germ c' data y hy he (sameZ _ hm)) ▸ he.self_of_nhds.symm ▸ hbase.2⟩
/-- Evaluate all physical pointwise budgets using the one-sided jet at the face. -/
def oneSidedTraceBoundsAt (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν V h e τ : ℝ) (hs : 0<scale) (z f : SpatialPoint → ℝ) (y : SpatialPoint) :=
  interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h e τ hs z
    (fun x => f y + fderivWithin ℝ f FlatSeeley.upper y (x-y)) y

private theorem bounds_of_one_sided (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν V h e τ : ℝ) (hs : 0<scale)
    (z f z' f' : SpatialPoint → ℝ) (y : SpatialPoint) (hz : z' y=z y) (hf : f' y=f y)
    (hd : fderiv ℝ f' y=fderivWithin ℝ f FlatSeeley.upper y) :
    oneSidedTraceBoundsAt c data scale floor ceiling M₀ G ν V h e τ hs z f y →
      interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h e τ hs z' f' y := by
  let L := fderivWithin ℝ f FlatSeeley.upper y
  have hder : fderiv ℝ (fun x => f y+L (x-y)) y=L := by
    simpa using ((L.hasFDerivAt.comp y ((hasFDerivAt_id _).sub_const y)).const_add (f y)).fderiv
  simp only [oneSidedTraceBoundsAt,interiorTraceBoundsAt,profileHeightInChart,profileSlopeSquareInChart,
    _root_.gradient,hf,hz,hd,sub_self,map_zero,add_zero,←show L=fderivWithin ℝ f FlatSeeley.upper y from rfl,hder]
  exact id

private theorem first_within_of_agreement {f g : SpatialPoint → ℝ} {U:Set SpatialPoint}
    (hU:IsOpen U) (he : EqOn g f (U ∩ FlatSeeley.upper)) {y:SpatialPoint}
    (hy:y∈U ∩ FlatSeeley.upper) (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ g y = fderivWithin ℝ f FlatSeeley.upper y := by
  have same : g =ᶠ[𝓝[FlatSeeley.upper] y] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.1)] with z hz hz'
    exact he ⟨hz',hz⟩
  exact (hg.fderivWithin (FlatSeeley.upper_unique y hy.2)).symm.trans (same.fderivWithin_eq_of_mem hy.2)

private theorem half_hess_congr {f g : SpatialPoint → ℝ} {U K : Set SpatialPoint}
    (hU:IsOpen U) (hK:MeasurableSet K) (hKU:K⊆U) (he : EqOn g f (U ∩ FlatSeeley.upper)) :
    iteratedFDeriv ℝ 2 g =ᵐ[volume.restrict (K ∩ FlatSeeley.upper)] iteratedFDeriv ℝ 2 f := by
  have hm : MeasurableSet FlatSeeley.upper := (isClosed_le continuous_const FlatSeeley.coord.continuous).measurableSet
  filter_upwards [ae_restrict_mem (hK.inter hm),
    (show ∀ᵐ y ∂(volume:Measure SpatialPoint).restrict (K ∩ FlatSeeley.upper), y 0≠0 from
      ae_restrict_of_ae (by simpa only [ae_iff,not_not] using SmoothInitialData.coordinateBoundary_volume_zero))] with y hy hn
  have hpos : 0<y 0 := lt_of_le_of_ne hy.2 hn.symm
  have hO : IsOpen (U ∩ {x : SpatialPoint | 0<x 0}) := hU.inter (isOpen_lt continuous_const FlatSeeley.coord.continuous)
  have hxy : g =ᶠ[𝓝 y] f := by
    filter_upwards [hO.mem_nhds (show y∈U∩{x:SpatialPoint | 0<x 0} from ⟨hKU hy.1,hpos⟩)] with x hx
    exact he ⟨hx.1,(show 0<x 0 from hx.2).le⟩
  exact (hxy.iteratedFDeriv (𝕜:=ℝ) 2).self_of_nhds

/-- Physical Hessian L⁸ on a closed positive patch from classical regularity only
from the physical side. The pointwise height uses the one-sided field derivative
on the face, and all distortion and patch constants precede the fields. -/
theorem one_sided_first_trace_hessian_eight
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G)
    (hν : 0<ν) (hV : 0≤V) (hh : 0<h) :
    ∃ distortion > (0:ℝ), ∃ Rmax > (0:ℝ), ∀ R, 0<R → R≤Rmax →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      closedBall (0:SpatialPoint) (4*R) ⊆ c.chart.target →
    ∀ Hz β : ℝ, 0<β → ∃ r > (0:ℝ), r ≤ R/128 ∧ ∃ B ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a τ datum : ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let U := ball (0:SpatialPoint) (4*R)
      let O := U ∩ spatialPositiveSide 0
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z (FlatSeeley.upper ∩ U) → ContDiffOn ℝ 2 f (FlatSeeley.upper ∩ U) →
      |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y∈U, y 0=0 → f y=datum) →
      (∀ y∈U, 0≤y 0 → oneSidedTraceBoundsAt c data scale floor ceiling M₀ G ν V h distortion τ hs z f y) →
      (∀ x∈upperClosedBall (R/32), ∀ y∈upperClosedBall (R/32), |z x-z y|≤Hz*dist x y^β) →
      ∀ x∈upperClosedBall (R/64),
        let μ := volume.restrict (closedBall x r ∩ FlatSeeley.upper)
        MemLp (iteratedFDeriv ℝ 2 f) 8 μ ∧ lpNorm (iteratedFDeriv ℝ 2 f) 8 μ ≤ B := by
  obtain ⟨d,hd,Rmax,hmax,hhess⟩ := uniform_first_trace_hessian_eight_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  refine ⟨d,hd,Rmax,hmax,?_⟩
  intro R hR hR' c data ht Hz β hβ
  obtain ⟨r,hr,hr',B,hB,est⟩ := hhess R hR hR' c data ((closedBall_subset_closedBall (by linarith)).trans ht) Hz β hβ
  refine ⟨r,hr,hr',B,hB,?_⟩
  intro D F Z a τ datum f z U O dom hF hz hf ha htrace face geo holder
  let W := ball (0:SpatialPoint) (3*R)
  have hW : IsOpen W := isOpen_ball
  have hWU : W⊆U := ball_subset_ball (by linarith)
  have hWt : W⊆c.chart.target := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans ht
  obtain ⟨g,hg,hgf⟩ := FlatSeeley.exists_local_c2_extension (f:=f) (r:=3*R) (R:=4*R) (by positivity) (by linarith) hf
  obtain ⟨w,hw,hwz⟩ := FlatSeeley.exists_local_c1_extension (f:=z) (r:=3*R) (R:=4*R) (by positivity) (by linarith) hz
  have ef : EqOn g f (W ∩ FlatSeeley.upper) := fun y hy => hgf ⟨hy.2,ball_subset_closedBall hy.1⟩
  have ez : EqOn w z (W ∩ FlatSeeley.upper) := fun y hy => hwz ⟨hy.2,ball_subset_closedBall hy.1⟩
  have hsub : W ∩ spatialPositiveSide 0 ⊆ O := inter_subset_inter_left _ hWU
  have hpos : W ∩ spatialPositiveSide 0 ⊆ W ∩ FlatSeeley.upper := fun y hy => ⟨hy.1,(show 0<y 0 from hy.2).le⟩
  obtain ⟨D',F',Z',dom',Freg',tr',hFc,hZc⟩ := restrict_to_positive_representatives c data D F Z a scale τ hs W g w
    hW hWt (fun y hy => dom y (hsub hy)) (fun y hy => hF y (hsub hy)) htrace (ef.mono hpos) (ez.mono hpos)
  let g' := F' ∘ c.chart.symm
  let w' := Z' ∘ c.chart.symm
  have hgr : ContDiffOn ℝ 2 g' W := hg.contDiffOn.congr hFc
  have hwr : ContDiffOn ℝ 1 w' W := hw.contDiffOn.congr hZc
  have he : EqOn g' f (W ∩ FlatSeeley.upper) := (hFc.mono inter_subset_left).trans ef
  have hej : EqOn w' z (W ∩ FlatSeeley.upper) := (hZc.mono inter_subset_left).trans ez
  have small (x) (hx:x∈upperClosedBall (R/32)) : x∈W ∩ FlatSeeley.upper :=
    ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt (by linarith)),hx.2⟩
  have bound := est D' F' Z' a τ datum W hW hWt (closedBall_subset_ball (by linarith)) dom' Freg' hwr hgr ha tr'
    (fun y hy h0 => (he ⟨hy,h0.ge⟩).trans (face y (hWU hy) h0))
    (fun y hy hp => bounds_of_one_sided c data scale floor ceiling M₀ G ν V h d τ hs z f w' g' y
      (hej ⟨hy,hp⟩) (he ⟨hy,hp⟩) (first_within_of_agreement hW he ⟨hy,hp⟩ ((hgr.contDiffAt (hW.mem_nhds hy)).differentiableAt (by norm_num)))
      (geo y (hWU hy) hp))
    (fun x hx y hy => by
      change |w' x-w' y|≤Hz*dist x y^β
      rw [hej (small x hx),hej (small y hy)]
      exact holder x hx y hy)
  intro x hx μ
  have hK : closedBall x r⊆W := fun y hy => mem_ball.mpr (by linarith [dist_triangle y x 0,mem_closedBall.mp hy,mem_closedBall.mp hx.1])
  have ae := half_hess_congr hW measurableSet_closedBall hK he
  refine ⟨(memLp_congr_ae ae).mp (bound x hx).1,?_⟩
  rw [lpNorm,←eLpNorm_congr_ae ae]
  exact (bound x hx).2

end JSPPenrose.FixedAxisFreezing
