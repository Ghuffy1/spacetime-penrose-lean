module
public import JSPPenrose.SpatialHalfSpaceLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import all JSPPenrose.SpatialHalfSpaceLp
@[expose] public section
noncomputable section
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Set Filter Metric TauCeti
open scoped Topology ContDiff ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity
set_option backward.isDefEq.respectTransparency false

private theorem source_lp_on_halfball {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠0) (hp' : p≠⊤)
    (x : SpatialPoint) (R M : ℝ) (hM : 0≤M) (H : Set SpatialPoint) (hH : MeasurableSet H) (s : SpatialPoint → ℝ)
    (hc : ContinuousOn s (closedBall x R ∩ H)) (hin : ∀ y ∈ closedBall x R ∩ H, |s y| ≤ M)
    (hout : ∀ y ∉ closedBall x R, s y=0) :
    MemLp s p (volume.restrict H) ∧ lpNorm s p (volume.restrict H) ≤
      M*(volume (closedBall (0:SpatialPoint) R)).toReal^(1/p.toReal) := by
  let K := closedBall x R
  let μ := volume.restrict H
  let g := (K∩H).indicator s
  let b := K.indicator (fun _ : SpatialPoint => M)
  have hK : MeasurableSet K := measurableSet_closedBall
  have hg : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff (hK.inter hH)).mpr (hc.aestronglyMeasurable (hK.inter hH))
  have hb : MemLp b p volume := memLp_indicator_const p hK.nullMeasurableSet M (.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  have hdom (y) : ‖g y‖ ≤ b y := by
    by_cases hy : y ∈ K
    · rw [show b y=M from indicator_of_mem hy _]
      by_cases h : y ∈ H
      · rw [show g y=s y from indicator_of_mem (show y∈K∩H from ⟨hy,h⟩) _,Real.norm_eq_abs]; exact hin y ⟨hy,h⟩
      · rw [show g y=0 from indicator_of_notMem (show y∉K∩H from fun h' => h h'.2) _, norm_zero]; exact hM
    · rw [show b y=0 from indicator_of_notMem hy _,show g y=0 from indicator_of_notMem (show y∉K∩H from fun h' => hy h'.1) _,norm_zero]
  have hgm := hb.mono' hg (ae_of_all _ hdom)
  have heq : g =ᵐ[μ] s := by
    filter_upwards [ae_restrict_mem hH] with y hy
    by_cases h : y∈K
    · exact indicator_of_mem (show y∈K∩H from ⟨h,hy⟩) _
    · exact (indicator_of_notMem (show y∉K∩H from fun h' => h h'.1) _).trans (hout y h).symm
  refine ⟨(memLp_congr_ae heq).mp (hgm.mono_measure Measure.restrict_le_self),?_⟩
  rw [lpNorm,←eLpNorm_congr_ae heq]
  apply (ENNReal.toReal_mono hgm.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
  apply (lpNorm_mono_real hb hdom).trans_eq
  rw [lpNorm,eLpNorm_indicator_const hK.nullMeasurableSet hp hp',ENNReal.toReal_mul,
    Measure.addHaar_closedBall_center volume x R, ENNReal.toReal_rpow]
  simp [Real.norm_eq_abs,abs_of_nonneg hM]

/-- Uniform up-to-face Lᵖ control of the actual ordinary Hessian. The classical field
has a local C² extension. Bounds on fields and coefficients are used only inside the
positive half-ball, and zero data are imposed solely on the planar face. -/
theorem boundary_c2_frozen_lp {p : ℝ≥0∞} [Fact (1≤p)] (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ δ > (0:ℝ), ∀ (r R ell M val grad force : ℝ), 0 ≤ r → r < R → 0 < ell →
      0 ≤ M → 0 ≤ val → 0 ≤ grad → 0 ≤ force →
      ∃ B ≥ (0:ℝ), ∀ (a : ℝ) (center : SpatialPoint) (U : Set SpatialPoint) (u : SpatialPoint → ℝ)
      (A : TensorField) (A₀ : CovariantTensor), IsOpen U → closedBall center R ⊆ U →
      ContDiffOn ℝ 2 u U → (∀ v : SpatialPoint, ell*‖v‖^2 ≤ A₀.toQuadraticForm' v.ofLp) →
      (∀ y ∈ closedBall center R, y 0=a → u y=0) →
      (∀ y ∈ closedBall center R ∩ spatialPositiveSide a, ‖Elliptic.matrixCLM (A y)-Elliptic.matrixCLM A₀‖ ≤ δ*ell) →
      (∀ i j, ContinuousOn (fun y => A y i j) (closedBall center R ∩ spatialPositiveSide a)) →
      (∀ y ∈ closedBall center R ∩ spatialPositiveSide a, ∀ i j, |A y i j| ≤ M) →
      (∀ y ∈ closedBall center R ∩ spatialPositiveSide a, |u y| ≤ val) →
      (∀ y ∈ closedBall center R ∩ spatialPositiveSide a, ‖gradient u y‖ ≤ grad) →
      (∀ y ∈ closedBall center R ∩ spatialPositiveSide a, |principalValue A u y| ≤ force) →
      MemLp (iteratedFDeriv ℝ 2 u) p (volume.restrict (closedBall center r ∩ spatialPositiveSide a)) ∧
      lpNorm (iteratedFDeriv ℝ 2 u) p (volume.restrict (closedBall center r ∩ spatialPositiveSide a)) ≤ B := by
  obtain ⟨C,δ,hδ,hCZ⟩ := compact_spatial_halfspace_lp hp hp'
  obtain ⟨T,hT,hcut⟩ := exists_concentric_second_order_cutoff
  refine ⟨δ,hδ,?_⟩
  intro r R ell M val grad force hr hR hell hM hval hg hforce
  let first := T/(R-r)
  let second := T/(R-r)^2
  let S := 162*M^2*second^2*val^2 + 648*M^2*first^2*grad^2
  let L := force+Real.sqrt S
  have hfirst : 0≤first := div_nonneg (by linarith) (sub_nonneg.mpr hR.le)
  have hsecond : 0≤second := div_nonneg (by linarith) (sq_nonneg _)
  have hL : 0≤L := add_nonneg hforce (Real.sqrt_nonneg _)
  refine ⟨((C:ℝ)/ell)*(L*(volume (closedBall (0:SpatialPoint) R)).toReal^(1/p.toReal)),by positivity,?_⟩
  intro a center U u A A₀ hU hKU hu hA₀ hzeroFace hnear hAc hA hv hgu hf
  obtain ⟨η,hη,_,hηK,hone,hηv,hηd,hηh⟩ := hcut center hr hR
  let K := closedBall center R
  let v := fun y => η y * u y
  have hv0 (x : SpatialPoint) (hx : x∉tsupport η) : v =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [v,hy]
  have hv2 : ContDiff ℝ 2 v := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ tsupport η
    · exact (hη.contDiffAt.of_le (by simp)).mul (hu.contDiffAt (hU.mem_nhds (hKU (hηK hx))))
    · exact contDiffAt_const.congr_of_eventuallyEq (hv0 x hx)
  have hvK : tsupport v ⊆ K := (tsupport_mul_subset_left (f:=η) (g:=u)).trans hηK
  have hsc : ContinuousOn (principalValue A v) (K ∩ spatialPositiveSide a) := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have h1 : ContDiff ℝ 1 (partialD j v) := (hv2.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
    have h2 : ContDiff ℝ 0 (partialD i (partialD j v)) := (h1.fderiv_right (m:=0) (by norm_num)).clm_apply contDiff_const
    exact (hAc i j).mul h2.continuous.continuousOn
  have hsp (y : SpatialPoint) (hy : y∈K ∩ spatialPositiveSide a) : |principalValue A v y| ≤ L := by
    rw [show principalValue A v y = _ from principalValue_cutoff_product (coefficient:=A)
      (hη.contDiffAt.of_le (by simp)) (hu.contDiffAt (hU.mem_nhds (hKU hy.1)))]
    have hc := cutoffCommutator_sq_bound A η u y M first second hM hfirst hsecond (hA y hy) (hηd y) (hηh y)
    have hcs : cutoffCommutator A η u y ^ 2 ≤ S := hc.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) hval).mpr (hv y hy) |> (by simpa only [sq_abs] using ·)) (by positivity))
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hg).mpr (hgu y hy)) (by positivity)))
    have hc' : |cutoffCommutator A η u y| ≤ Real.sqrt S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; simpa using mul_le_mul (hηv y) (hf y hy) (abs_nonneg _) zero_le_one) hc')
  have hzero (y : SpatialPoint) (hy : y∉K) : principalValue A v y = 0 := by
    have h := hv0 y (fun h => hy (hηK h))
    have hH := (h.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    unfold principalValue
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    change A y i j * partialDerivative i (partialDerivative j v) y = 0
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hv2.contDiffAt,hH]
    simp
  have hside := spatial_side_measurable a
  obtain ⟨hm,hm'⟩ := source_lp_on_halfball (zero_lt_one.trans hp).ne' hp' center R L hL (spatialPositiveSide a) hside _ hsc hsp hzero
  have hzeroFace' (y : SpatialPoint) (hy : y 0=a) : v y=0 := by
    by_cases h : y ∈ K
    · simp [v,hzeroFace y h hy]
    · exact image_eq_zero_of_notMem_tsupport (fun h' => h (hvK h'))
  have hres := hCZ a A₀ ell hell hA₀ A K v (isCompact_closedBall _ _) hv2 hvK hzeroFace'
    (fun y hys hyK => hnear y ⟨hyK,hys⟩) hm
  have heq : iteratedFDeriv ℝ 2 u =ᵐ[volume.restrict (closedBall center r ∩ spatialPositiveSide a)] iteratedFDeriv ℝ 2 v := by
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.inter hside)] with y hy
    have hh : v =ᶠ[𝓝 y] u := by
      filter_upwards [hone y hy.1] with t ht
      simp [v,ht]
    exact (hh.iteratedFDeriv (𝕜:=ℝ) 2).self_of_nhds.symm
  have hvc : HasCompactSupport v := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hvK
  have hvm : MemLp (iteratedFDeriv ℝ 2 v) p volume :=
    (hv2.continuous_iteratedFDeriv (by norm_num)).memLp_of_hasCompactSupport (hvc.iteratedFDeriv 2)
  refine ⟨(memLp_congr_ae heq).mpr (hvm.mono_measure Measure.restrict_le_self),?_⟩
  rw [lpNorm,eLpNorm_congr_ae heq]
  have hsideMem := hvm.mono_measure (Measure.restrict_le_self (μ:=volume) (s:=spatialPositiveSide a))
  exact (ENNReal.toReal_mono hsideMem.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl))).trans
    (hres.trans (mul_le_mul_of_nonneg_left hm' (by positivity)))

end JSPPenrose.CompactFlatHessian
