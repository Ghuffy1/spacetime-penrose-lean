import MinimalProfileNormal
import InwardNormalMinimum
import ProfileEstimates.TruncationHeightBoundary
import ProfileEstimates.FixedPointFieldEquation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OriginalHalfPatch
open Bundle Filter Manifold Set CoupledWarp IntrinsicFixedProfileSecondMap FixedProfileJet
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A physical minimum of the actual height is positive once the weak trace gives
a negative intrinsic normal principal flux at a nonpositive contact. -/
theorem original_height_positive_of_inward_principal_flux (data : SmoothInitialData M)
    (D : Set M) (bp : BoundaryPoint M) (hp : bp.val ∈ interior D) (F Z : M → ℝ)
    (scale : ℝ) (hs : 0 < scale)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D)
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D)
    (hDir : ∀ᶠ y : BoundaryPoint M in 𝓝 bp, F y.val = 0)
    (hK : data.secondFundamentalForm bp.val = 0)
    (hminimal : data.boundaryUnitNormal.meanCurvature bp = 0)
    (htrace : IntrinsicFixedProfileSecondMap.traceValue data Z F scale hs bp.val = 0)
    (hflux : IntrinsicFixedProfileSecondMap.height data Z F scale hs bp.val ≤ 0 →
      4 * IntrinsicFixedProfileSecondMap.conformalWeight data Z F scale hs bp.val *
        principalTensor data Z F scale hs bp.val (data.gradient Z bp.val) (data.boundaryUnitNormal.value bp) < 0)
    (hmin : IsMinOn (truncationHeight data D F Z scale hs) D bp.val) :
    0 < truncationHeight data D F Z scale hs bp.val := by
  by_contra! hn
  let t := IntrinsicFixedProfileSecondMap.height data Z F scale hs
  have he (x : M) (hx : x ∈ interior D) : truncationHeight data D F Z scale hs x = t x :=
    truncationHeight_eq_interior data D F Z scale hs hx
  have hcontact : t bp.val ≤ 0 := (he bp.val hp) ▸ hn
  have hlocal : IsLocalMin t bp.val := by
    filter_upwards [isOpen_interior.mem_nhds hp] with x hx
    change t bp.val ≤ t x
    rw [← he bp.val hp,← he x hx]
    exact isMinOn_iff.mp hmin _ (interior_subset hx)
  have hF2 : ∀ᶠ y : BoundaryPoint M in 𝓝 bp, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F y.val := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp)] with y hy
    exact (hF y.val (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  have hZ1 := (hZ bp.val (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have ht := height_contMDiffAt_one data Z F scale hs hZ1 hF2.self_of_nhds
  have hdt := derivative_inward_nonnegative_at_local_minimum bp data t
    (ht.mdifferentiableAt (by norm_num)) hlocal
  have hformula := normal_height_derivative_of_minimal_first_trace data.boundaryUnitNormal bp Z F scale hs
    hZ1 hF2 hDir hK hminimal htrace
  have hpair := scalar_principal_normal_pairing data.boundaryUnitNormal bp Z F scale hs
    (hF2.self_of_nhds.mdifferentiableAt (by norm_num)) hDir
  have hfl := hflux hcontact
  change principalTensor data Z F scale hs bp.val (data.gradient Z bp.val) (data.boundaryUnitNormal.value bp) =
    (1-IntrinsicFixedProfileSecondMap.correction data Z F scale hs bp.val*
      IntrinsicFixedProfileSecondMap.slopeNormSq data F bp.val) *
      mvfderiv (I := 𝓡∂ 3) Z bp.val (data.boundaryUnitNormal.value bp) at hpair
  rw [hpair] at hfl
  have hw : 0 < (4 : ℝ)*IntrinsicFixedProfileSecondMap.conformalWeight data Z F scale hs bp.val :=
    mul_pos (by norm_num) (conformalWeight_pos data Z F scale hs bp.val)
  have ha := normal_principal_factor_pos data Z F scale hs bp.val
  have hz := neg_of_mul_neg_right (neg_of_mul_neg_right hfl hw.le) ha.le
  have hr := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale) (profileLapse_monotone hs.le)
    (t bp.val) (IntrinsicFixedProfileSecondMap.slopeNormSq data F bp.val) (slopeNormSq_nonneg _ _ _)
  have hnegative : mvfderiv (I := 𝓡∂ 3) t bp.val (data.boundaryUnitNormal.value bp) < 0 :=
    hformula.trans_lt (mul_neg_of_pos_of_neg (inv_pos.mpr hr) (mul_neg_of_pos_of_neg (by norm_num) hz))
  exact (not_lt_of_ge hdt) hnegative

/-- The prepared first equation supplies the zero trace at every point where
the free Dirichlet field and the physical second fundamental form vanish. -/
theorem original_trace_zero_of_prepared_first (data : SmoothInitialData M) (D : Set M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale) (p : M) (hp : p ∈ interior D)
    (hfirst : EqOn (intrinsicFirstTrace (data.affineSecondFundamental a 0) F Z 1 scale hs)
      (fun y => τ*F y) (interior D))
    (hf : F p = 0) (hK : data.secondFundamentalForm p = 0) :
    IntrinsicFixedProfileSecondMap.traceValue data Z F scale hs p = 0 := by
  have h := hfirst hp
  rw [intrinsic_first_trace_affine_zero] at h
  change intrinsicFirstTrace data F Z a scale hs p = τ*F p at h
  have htrK : data.intrinsicTrace data.secondFundamentalForm p = 0 := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold SmoothInitialData.intrinsicTrace
    rw [hK,MetricContraction.trace_eq_sum _ (stdOrthonormalBasis ℝ (SpatialTangent p))]
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  have hKK : data.secondFundamentalForm p (data.gradient F p) (data.gradient F p) = 0 := by
    rw [hK]
    rfl
  simp only [intrinsicFirstTrace,hf,mul_zero,htrK,hKK,zero_add] at h
  simpa only [IntrinsicFixedProfileSecondMap.traceValue,IntrinsicFixedProfileSecondMap.fluxWeight,
    IntrinsicFixedProfileSecondMap.correction,IntrinsicFixedProfileSecondMap.height,
    IntrinsicFixedProfileSecondMap.slopeNormSq,htrK,hKK,zero_add] using h

/-- Strict positivity at a physical minimizing point under the actual prepared
first equation and boundary Dirichlet condition, for every homotopy multiplier. -/
theorem physical_minimum_positive_of_prepared_first_and_flux (data : SmoothInitialData M)
    (D : Set M) (bp : BoundaryPoint M) (hp : bp.val ∈ interior D) (F Z : M → ℝ)
    (a scale τ : ℝ) (hs : 0 < scale) (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D)
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D)
    (hDir : ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0)
    (hfirst : EqOn (intrinsicFirstTrace (data.affineSecondFundamental a 0) F Z 1 scale hs)
      (fun p => τ*F p) (interior D))
    (hK : data.secondFundamentalForm bp.val = 0)
    (hminimal : data.boundaryUnitNormal.meanCurvature bp = 0)
    (hflux : IntrinsicFixedProfileSecondMap.height data Z F scale hs bp.val ≤ 0 →
      4 * IntrinsicFixedProfileSecondMap.conformalWeight data Z F scale hs bp.val *
        principalTensor data Z F scale hs bp.val (data.gradient Z bp.val) (data.boundaryUnitNormal.value bp) < 0)
    (hmin : IsMinOn (truncationHeight data D F Z scale hs) D bp.val) :
    0 < truncationHeight data D F Z scale hs bp.val := by
  have hflat : ∀ᶠ y : BoundaryPoint M in 𝓝 bp, F y.val = 0 := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp)]
      with y hy
    apply hDir y.val (interior_subset hy)
    intro h
    have hh : y.val ∈ (𝓡∂ 3).boundary M := y.property
    rw [← ModelWithCorners.compl_interior] at hh
    exact hh h.2
  exact original_height_positive_of_inward_principal_flux data D bp hp F Z scale hs hF hZ hflat hK hminimal
    (original_trace_zero_of_prepared_first data D F Z a scale τ hs bp.val hp hfirst hflat.self_of_nhds hK) hflux hmin

end JSPPenrose.OriginalHalfPatch
