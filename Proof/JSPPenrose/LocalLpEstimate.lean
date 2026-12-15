module
public import TauCeti.Analysis.PDE.Regularity.Hessian.VariableCoefficient
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import LocalCordes
import all ProofAffine.GradientAffine
@[expose] public section
noncomputable section
namespace JSPPenrose.CompactFlatHessian
open Set MeasureTheory Metric Filter TopologicalSpace TauCeti
open scoped Topology ENNReal NNReal ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity
/-- The whole-space perturbative estimate on a compactly supported classical field.
Both the Sobolev function and its weak Hessian are constructed from the actual C²
field, and the right hand side is its ordinary nondivergence trace. -/
theorem compact_c2_frozen_lp {p : ℝ≥0∞} [Fact (1≤p)] (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (A₀ : CovariantTensor) (ell : ℝ), 0 < ell →
      (∀ v : SpatialPoint, ell*‖v‖^2 ≤ A₀.toQuadraticForm' v.ofLp) →
      ∀ (A : TensorField) (K : Set SpatialPoint) (u : SpatialPoint → ℝ),
      IsCompact K → ContDiff ℝ 2 u → tsupport u ⊆ K →
      (∀ᵐ x ∂volume, x ∈ K → ∀ i j, |A x i j-A₀ i j| ≤ δ*ell) →
      MemLp (principalValue A u) p volume →
      lpNorm (iteratedFDeriv ℝ 2 u) p volume ≤ ((C:ℝ)/ell) * lpNorm (principalValue A u) p volume := by
  obtain ⟨C,δ,hδ,hCZ⟩ := TauCeti.PDE.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq_of_abs_sub_le (n:=3) hp hp'
  refine ⟨C,δ,hδ,?_⟩
  intro A₀ ell hellpos hell A K u hK hu hsupp hnear hmem
  let Ω : Opens SpatialPoint := ⊤
  have hμ : volume.restrict (Ω : Set SpatialPoint) = volume := Measure.restrict_univ
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hm (i : ℕ) (hi : i ≤ 2) : MemLp (iteratedFDeriv ℝ i u) p (volume.restrict (Ω : Set SpatialPoint)) := by
    rw [hμ]
    exact (hu.continuous_iteratedFDeriv (by exact_mod_cast hi)).memLp_of_hasCompactSupport (huc.iteratedFDeriv i)
  obtain ⟨w,hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu:=volume) (Omega:=Ω) (p:=p) 2 hu.contDiffOn hm
  have hgrad := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hu.contDiffOn hw
  have hnorm := Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 w hu.contDiffOn hw
  have toVol {P : SpatialPoint → Prop} (h : ∀ᵐ x ∂volume.restrict (Ω : Set SpatialPoint), P x) :
      ∀ᵐ x ∂volume, P x := by rwa [hμ] at h
  have hnvol := hnorm.trans (congrArg (lpNorm (iteratedFDeriv ℝ 2 u) p) hμ)
  let s := -(principalValue A u)
  have hsm : MemLp s p (volume.restrict (Ω : Set SpatialPoint)) := by rw [hμ]; exact hmem.neg
  let F := hsm.toLp s
  have hfe := hsm.coeFn_toLp
  have hCZ' := hCZ hellpos hell (s:=K) (a:=A) hK.isClosed le_rfl hnear w F
  have hout : ∀ᵐ x ∂volume, x ∉ K → Wkp.value 2 w x = 0 := by
    filter_upwards [toVol hw] with x hx hxK
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun h => hxK (hsupp h))
  have heq : ∀ᵐ x ∂volume, ∑ i, ∑ j, A x i j * inner ℝ (Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1))
      (EuclideanSpace.single j 1) = F x := by
    filter_upwards [toVol hgrad,toVol hfe] with x hx hfx
    rw [hfx]
    change _ = -(-_)
    rw [neg_neg,hx]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [iteratedGradientChain_succ,iteratedGradientChain_zero,fderiv_gradient,inner_hessianOperator_left]
    change _ = partialDerivative i (partialDerivative j u) x
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hu.contDiffAt]
    rfl
  have hb := hCZ' hout heq
  rw [hnvol] at hb
  have hn : ‖F‖ = lpNorm (principalValue A u) p volume := by
    rw [Lp.norm_def]
    change (eLpNorm (⇑F) p (volume.restrict (Ω : Set SpatialPoint))).toReal = _
    rw [eLpNorm_congr_ae hfe,hμ]
    simp [s,lpNorm]
  rwa [hn] at hb

private theorem source_lp_on_ball {p : ℝ≥0∞} [Fact (1≤p)] (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (x : SpatialPoint) (R M : ℝ) (hM : 0≤M) (s : SpatialPoint → ℝ)
    (hc : ContinuousOn s (closedBall x R)) (hin : ∀ y ∈ closedBall x R, |s y| ≤ M)
    (hout : ∀ y ∉ closedBall x R, s y=0) :
    MemLp s p volume ∧ lpNorm s p volume ≤
      M * (volume (closedBall (0:SpatialPoint) R)).toReal^(1/p.toReal) := by
  let K := closedBall x R
  have hi : K.indicator s = s := by
    ext y
    by_cases hy : y∈K
    · exact indicator_of_mem hy _
    · exact (indicator_of_notMem hy _).trans (hout y hy).symm
  have hs : AEStronglyMeasurable s volume := by
    rw [← hi]
    exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr (hc.aestronglyMeasurable measurableSet_closedBall)
  let g := K.indicator (fun _ : SpatialPoint => M)
  have hg : MemLp g p volume := memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet _ (.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  have hle (y : SpatialPoint) : ‖s y‖ ≤ g y := by
    by_cases hy : y∈K
    · simpa [g,hy,Real.norm_eq_abs] using hin y hy
    · simp [g,hy,hout y hy]
  refine ⟨hg.mono' hs (ae_of_all _ hle),(lpNorm_mono_real hg hle).trans_eq ?_⟩
  rw [lpNorm, eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet hp hp',ENNReal.toReal_mul,
    Measure.addHaar_closedBall_center volume x R,ENNReal.toReal_rpow]
  simp [Real.norm_eq_abs,abs_of_nonneg hM]

/-- A classical compact cutoff localizes the variable-coefficient Calderón--Zygmund
estimate. The radius and the constants are independent of the center and the field. -/
theorem interior_c2_frozen_lp {p : ℝ≥0∞} [Fact (1≤p)] (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ δ > (0:ℝ), ∀ (r R ell M val grad force : ℝ), 0 ≤ r → r < R → 0 < ell →
      0 ≤ M → 0 ≤ val → 0 ≤ grad → 0 ≤ force →
      ∃ B ≥ (0:ℝ), ∀ (center : SpatialPoint) (U : Set SpatialPoint) (u : SpatialPoint → ℝ)
      (A : TensorField) (A₀ : CovariantTensor), IsOpen U → closedBall center R ⊆ U →
      ContDiffOn ℝ 2 u U → (∀ v : SpatialPoint, ell*‖v‖^2 ≤ A₀.toQuadraticForm' v.ofLp) →
      (∀ y ∈ closedBall center R, ∀ i j, |A y i j-A₀ i j| ≤ δ*ell) →
      (∀ i j, ContinuousOn (fun y => A y i j) (closedBall center R)) →
      (∀ y ∈ closedBall center R, ∀ i j, |A y i j| ≤ M) →
      (∀ y ∈ closedBall center R, |u y| ≤ val) →
      (∀ y ∈ closedBall center R, ‖gradient u y‖ ≤ grad) →
      (∀ y ∈ closedBall center R, |principalValue A u y| ≤ force) →
      MemLp (iteratedFDeriv ℝ 2 u) p (volume.restrict (closedBall center r)) ∧
      lpNorm (iteratedFDeriv ℝ 2 u) p (volume.restrict (closedBall center r)) ≤ B := by
  obtain ⟨C,δ,hδ,hCZ⟩ := compact_c2_frozen_lp hp hp'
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
  intro center U u A A₀ hU hKU hu hA₀ hnear hAc hA hv hgu hf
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
  have hsc : ContinuousOn (principalValue A v) K := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have h1 : ContDiff ℝ 1 (partialD j v) := (hv2.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
    have h2 : ContDiff ℝ 0 (partialD i (partialD j v)) := (h1.fderiv_right (m:=0) (by norm_num)).clm_apply contDiff_const
    exact (hAc i j).mul h2.continuous.continuousOn
  have hsp (y : SpatialPoint) (hy : y∈K) : |principalValue A v y| ≤ L := by
    rw [show principalValue A v y = _ from principalValue_cutoff_product (coefficient:=A)
      (hη.contDiffAt.of_le (by simp)) (hu.contDiffAt (hU.mem_nhds (hKU hy)))]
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
  obtain ⟨hm,hm'⟩ := source_lp_on_ball (zero_lt_one.trans hp).ne' hp' center R L hL _ hsc hsp hzero
  have hres := hCZ A₀ ell hell hA₀ A K v (isCompact_closedBall _ _) hv2 hvK (ae_of_all _ hnear) hm
  have heq : iteratedFDeriv ℝ 2 u =ᵐ[volume.restrict (closedBall center r)] iteratedFDeriv ℝ 2 v := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    have hh : v =ᶠ[𝓝 y] u := by
      filter_upwards [hone y hy] with t ht
      simp [v,ht]
    exact (hh.iteratedFDeriv (𝕜:=ℝ) 2).self_of_nhds.symm
  have hvc : HasCompactSupport v := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hvK
  have hvm : MemLp (iteratedFDeriv ℝ 2 v) p volume :=
    (hv2.continuous_iteratedFDeriv (by norm_num)).memLp_of_hasCompactSupport (hvc.iteratedFDeriv 2)
  refine ⟨(memLp_congr_ae heq).mpr (hvm.mono_measure Measure.restrict_le_self),?_⟩
  rw [lpNorm,eLpNorm_congr_ae heq]
  exact (ENNReal.toReal_mono hvm.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
    (hres.trans (mul_le_mul_of_nonneg_left hm' (by positivity)))

end JSPPenrose.CompactFlatHessian
