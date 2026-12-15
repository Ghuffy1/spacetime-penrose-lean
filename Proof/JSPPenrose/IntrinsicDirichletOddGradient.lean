module

public import JSPPenrose.IntrinsicDirichletCoordinates

/-!
Odd extension of the actual H01 coordinate graph. The zero extension has
its zero-extended weak gradient by the H01 approximation theorem. Its
reflected copy is differentiated by the linear reflection rule. Their
difference gives the odd scalar extension with even normal derivative
and odd tangential derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance artificialOddMeasurableSpace : MeasurableSpace M := borel M
local instance artificialOddBorelSpace : BorelSpace M := ⟨rfl⟩

def oddScalar (normal : SpatialIndex) (scalar : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  fun point => scalar point - scalar (EllipticPdes.Extension.reflectLI normal point)

def oddGradient (normal : SpatialIndex) (derivative : SpatialIndex → SpatialPoint → ℝ) :
    SpatialIndex → SpatialPoint → ℝ :=
  fun direction point => derivative direction point - EllipticPdes.Extension.reflectSign normal direction *
    derivative direction (EllipticPdes.Extension.reflectLI normal point)

theorem zeroExtension_hasWeakGradOn
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    {graph : H1amb region} (hgraph : graph ∈ H01 region) :
    HasWeakGradOn (univ : Set SpatialPoint)
      (extendL2 hregion (graph 0)) (fun direction => extendL2 hregion (graph direction.succ)) := by
  intro test htest hsupport _hsubset direction
  simpa only [Measure.restrict_univ] using
    hasWeakDeriv_extendL2_of_mem_H01 hregion direction hgraph test htest hsupport

theorem oddScalar_memLp (normal : SpatialIndex) {scalar : SpatialPoint → ℝ}
    (hscalar : MemLp scalar 2 volume) : MemLp (oddScalar normal scalar) 2 volume := by
  exact hscalar.sub (hscalar.comp_measurePreserving (EllipticPdes.Extension.measurePreserving_reflectLI normal))

theorem oddGradient_memLp (normal : SpatialIndex)
    {derivative : SpatialIndex → SpatialPoint → ℝ}
    (hderivative : ∀ direction, MemLp (derivative direction) 2 volume) :
    ∀ direction, MemLp (oddGradient normal derivative direction) 2 volume := by
  intro direction
  exact (hderivative direction).sub
    (((hderivative direction).comp_measurePreserving
      (EllipticPdes.Extension.measurePreserving_reflectLI normal)).const_mul
        (EllipticPdes.Extension.reflectSign normal direction))

theorem reflected_zeroExtension_vanishes_ae
    {region : Set SpatialPoint} (hregion : MeasurableSet region) (normal : SpatialIndex)
    (hpositive : ∀ point ∈ region, 0 < point normal) (value : L2D region) :
    (fun point => extendL2 hregion value (EllipticPdes.Extension.reflectLI normal point))
      =ᵐ[volume.restrict region] 0 := by
  have hreflected := (EllipticPdes.Extension.measurePreserving_reflectLI normal).quasiMeasurePreserving.ae_eq_comp
    (coeFn_extendL2 hregion value)
  filter_upwards [ae_restrict_of_ae hreflected, ae_restrict_mem hregion] with point hequal hpoint
  have hnotRegion : EllipticPdes.Extension.reflectLI normal point ∉ region := by
    intro hmember
    have hfirst := hpositive point hpoint
    have hsecond := hpositive _ hmember
    rw [EllipticPdes.Extension.reflectLI_apply_self] at hsecond
    linarith
  change extendL2 hregion value (EllipticPdes.Extension.reflectLI normal point) =
    region.indicator (value : SpatialPoint → ℝ) (EllipticPdes.Extension.reflectLI normal point) at hequal
  rw [hequal, indicator_of_notMem hnotRegion]
  rfl

theorem oddScalar_zeroExtension_ae_on_upper
    {region : Set SpatialPoint} (hregion : MeasurableSet region) (normal : SpatialIndex)
    (hpositive : ∀ point ∈ region, 0 < point normal) (value : L2D region) :
    oddScalar normal (extendL2 hregion value) =ᵐ[volume.restrict region] value := by
  filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hregion value),
    reflected_zeroExtension_vanishes_ae hregion normal hpositive value,
    ae_restrict_mem hregion] with point hextended hreflected hpoint
  change extendL2 hregion value (EllipticPdes.Extension.reflectLI normal point) = 0 at hreflected
  change extendL2 hregion value point -
    extendL2 hregion value (EllipticPdes.Extension.reflectLI normal point) = value point
  rw [hextended, indicator_of_mem hpoint, hreflected, sub_zero]

theorem oddGradient_zeroExtension_ae_on_upper
    {region : Set SpatialPoint} (hregion : MeasurableSet region) (normal : SpatialIndex)
    (hpositive : ∀ point ∈ region, 0 < point normal) (graph : H1amb region)
    (direction : SpatialIndex) :
    oddGradient normal (fun index => extendL2 hregion (graph index.succ)) direction
      =ᵐ[volume.restrict region] graph direction.succ := by
  filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hregion (graph direction.succ)),
    reflected_zeroExtension_vanishes_ae hregion normal hpositive (graph direction.succ),
    ae_restrict_mem hregion] with point hextended hreflected hpoint
  change extendL2 hregion (graph direction.succ) (EllipticPdes.Extension.reflectLI normal point) = 0 at hreflected
  change extendL2 hregion (graph direction.succ) point -
    EllipticPdes.Extension.reflectSign normal direction *
      extendL2 hregion (graph direction.succ) (EllipticPdes.Extension.reflectLI normal point) =
        graph direction.succ point
  rw [hextended, indicator_of_mem hpoint, hreflected, mul_zero, sub_zero]

theorem oddExtension_hasWeakGradOn
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    {graph : H1amb region} (hgraph : graph ∈ H01 region) (normal : SpatialIndex) :
    HasWeakGradOn (univ : Set SpatialPoint)
      (oddScalar normal (extendL2 hregion (graph 0)))
      (oddGradient normal (fun direction => extendL2 hregion (graph direction.succ))) := by
  let scalarClass : Lp ℝ 2 (volume : Measure SpatialPoint) := extendL2 hregion (graph 0)
  let derivativeClass : SpatialIndex → Lp ℝ 2 (volume : Measure SpatialPoint) :=
    fun direction => extendL2 hregion (graph direction.succ)
  let scalar : SpatialPoint → ℝ := scalarClass
  let derivative : SpatialIndex → SpatialPoint → ℝ := fun direction => derivativeClass direction
  let reflectedScalar : SpatialPoint → ℝ :=
    fun point => scalar (EllipticPdes.Extension.reflectLI normal point)
  let reflectedDerivative : SpatialIndex → SpatialPoint → ℝ := fun direction point =>
    EllipticPdes.Extension.reflectSign normal direction *
      derivative direction (EllipticPdes.Extension.reflectLI normal point)
  have hzero : HasWeakGradOn (univ : Set SpatialPoint) scalar derivative :=
    zeroExtension_hasWeakGradOn hregion hgraph
  have hreflected : HasWeakGradOn (univ : Set SpatialPoint) reflectedScalar reflectedDerivative := by
    simpa only [preimage_univ] using
      EllipticPdes.Extension.hasWeakGradOn_comp_reflect hzero normal
  have hscalarLp : MemLp scalar 2 volume := Lp.memLp scalarClass
  have hderivativeLp (direction : SpatialIndex) : MemLp (derivative direction) 2 volume :=
    Lp.memLp (derivativeClass direction)
  have hreflectedScalarLp : MemLp reflectedScalar 2 volume :=
    hscalarLp.comp_measurePreserving (EllipticPdes.Extension.measurePreserving_reflectLI normal)
  have hreflectedDerivativeLp (direction : SpatialIndex) : MemLp (reflectedDerivative direction) 2 volume :=
    ((hderivativeLp direction).comp_measurePreserving
      (EllipticPdes.Extension.measurePreserving_reflectLI normal)).const_mul
        (EllipticPdes.Extension.reflectSign normal direction)
  intro test htest hsupport _hsubset direction
  have htestLp : MemLp test 2 volume := htest.continuous.memLp_of_hasCompactSupport hsupport
  have hpartialLp : MemLp (partialD direction test) 2 volume :=
    ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single direction 1))
  have hfirst := hzero test htest hsupport (subset_univ _) direction
  have hsecond := hreflected test htest hsupport (subset_univ _) direction
  simp only [Measure.restrict_univ] at hfirst hsecond ⊢
  change (∫ point, (scalar point - reflectedScalar point) * partialD direction test point) =
    -(∫ point, (derivative direction point - reflectedDerivative direction point) * test point)
  simp_rw [sub_mul]
  have hscalarTest : Integrable
      (fun point : SpatialPoint => scalar point * partialD direction test point) volume :=
    hscalarLp.integrable_mul hpartialLp
  have hreflectedScalarTest : Integrable
      (fun point : SpatialPoint => reflectedScalar point * partialD direction test point) volume :=
    hreflectedScalarLp.integrable_mul hpartialLp
  have hderivativeTest : Integrable
      (fun point : SpatialPoint => derivative direction point * test point) volume :=
    (hderivativeLp direction).integrable_mul htestLp
  have hreflectedDerivativeTest : Integrable
      (fun point : SpatialPoint => reflectedDerivative direction point * test point) volume :=
    (hreflectedDerivativeLp direction).integrable_mul htestLp
  rw [integral_sub hscalarTest hreflectedScalarTest,
    integral_sub hderivativeTest hreflectedDerivativeTest, hfirst, hsecond]
  ring

theorem oddExtension_mem_W12
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    {graph : H1amb region} (hgraph : graph ∈ H01 region) (normal : SpatialIndex) :
    ∃ extension : H1amb (univ : Set SpatialPoint),
      extension ∈ W12 (univ : Set SpatialPoint) ∧
      ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume]
        oddScalar normal (extendL2 hregion (graph 0))) ∧
      ∀ direction : SpatialIndex,
        (extension direction.succ : SpatialPoint → ℝ) =ᵐ[volume]
          oddGradient normal (fun index => extendL2 hregion (graph index.succ)) direction := by
  let scalar := oddScalar normal (extendL2 hregion (graph 0))
  let derivative := oddGradient normal (fun index => extendL2 hregion (graph index.succ))
  have hscalarLp : MemLp scalar 2 volume := oddScalar_memLp normal (Lp.memLp _)
  have hderivativeLp : ∀ direction, MemLp (derivative direction) 2 volume :=
    oddGradient_memLp normal (fun _ => Lp.memLp _)
  have hscalarRestricted : MemLp scalar 2 (volume.restrict (univ : Set SpatialPoint)) := by
    simpa only [Measure.restrict_univ] using hscalarLp
  have hderivativeRestricted : ∀ direction, MemLp (derivative direction) 2
      (volume.restrict (univ : Set SpatialPoint)) := by
    intro direction
    simpa only [Measure.restrict_univ] using hderivativeLp direction
  let extension : H1amb (univ : Set SpatialPoint) := WithLp.toLp 2
    (Fin.cons (hscalarRestricted.toLp scalar) (fun direction =>
      (hderivativeRestricted direction).toLp (derivative direction)))
  refine ⟨extension, ?_, ?_, ?_⟩
  · exact EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hscalarRestricted hderivativeRestricted
      (oddExtension_hasWeakGradOn hregion hgraph normal)
  · change (hscalarRestricted.toLp scalar : SpatialPoint → ℝ) =ᵐ[volume] scalar
    simpa only [Measure.restrict_univ] using hscalarRestricted.coeFn_toLp
  · intro direction
    change ((hderivativeRestricted direction).toLp (derivative direction) : SpatialPoint → ℝ)
      =ᵐ[volume] derivative direction
    simpa only [Measure.restrict_univ] using (hderivativeRestricted direction).coeFn_toLp

theorem exists_localized_odd_W12_map
    {domain : Set M} (data : SmoothInitialData M) (hdomainCompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hside : MapsTo chart.chart (domain ∩ tsupport cutoff) region)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (htarget : compact ⊆ chart.chart.target) (hcoordinateSupport : chart.chart '' tsupport cutoff ⊆ compact)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm compact)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict compact) ≤ measureBound • data.volume)
    (normal : SpatialIndex) :
    ∃ localGraph : IntrinsicH1 data domain hdomainCompact →L[ℝ] H1amb region,
      (∀ function, localGraph function ∈ H01 region) ∧
      ∀ function, HasWeakGradOn (univ : Set SpatialPoint)
        (oddScalar normal (extendL2 hregion.measurableSet (localGraph function 0)))
        (oddGradient normal (fun direction =>
          extendL2 hregion.measurableSet (localGraph function direction.succ))) := by
  obtain ⟨localGraph, _hcoe, hdirichlet, _hzeroExtension, _hvalue⟩ :=
    exists_localized_H01_map data hdomainCompact chart cutoff hcutoff hsupport hsource
      region hregion hside compact hcompact hnonempty htarget hcoordinateSupport inverse hinverse
      hinverseEq measureBound hmeasureBound hdomination
  exact ⟨localGraph, hdirichlet, fun function =>
    oddExtension_hasWeakGradOn hregion.measurableSet (hdirichlet function) normal⟩

theorem oddScalar_reflection (normal : SpatialIndex) (scalar : SpatialPoint → ℝ)
    (point : SpatialPoint) :
    oddScalar normal scalar (EllipticPdes.Extension.reflectLI normal point) =
      -oddScalar normal scalar point := by
  simp only [oddScalar, EllipticPdes.Extension.reflectLI_involutive]
  ring

theorem oddGradient_reflection (normal direction : SpatialIndex)
    (derivative : SpatialIndex → SpatialPoint → ℝ) (point : SpatialPoint) :
    oddGradient normal derivative direction (EllipticPdes.Extension.reflectLI normal point) =
      -EllipticPdes.Extension.reflectSign normal direction * oddGradient normal derivative direction point := by
  simp only [oddGradient, EllipticPdes.Extension.reflectLI_involutive]
  unfold EllipticPdes.Extension.reflectSign
  split_ifs <;> ring

theorem oddScalar_face (normal : SpatialIndex) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point normal = 0) :
    oddScalar normal scalar point = 0 := by
  have hreflect : EllipticPdes.Extension.reflectLI normal point = point := by
    ext direction
    rw [EllipticPdes.Extension.reflectLI_apply, EllipticPdes.Extension.reflectSign]
    by_cases hdirection : direction = normal
    · subst direction
      simp only [if_pos rfl, hpoint, mul_zero]
    · simp only [if_neg hdirection, one_mul]
  simp only [oddScalar, hreflect, sub_self]

theorem oddGradient_normal_even (normal : SpatialIndex)
    (derivative : SpatialIndex → SpatialPoint → ℝ) (point : SpatialPoint) :
    oddGradient normal derivative normal (EllipticPdes.Extension.reflectLI normal point) =
      oddGradient normal derivative normal point := by
  simpa only [EllipticPdes.Extension.reflectSign, ↓reduceIte, neg_neg, one_mul] using
    oddGradient_reflection normal normal derivative point

theorem oddGradient_tangential_odd (normal direction : SpatialIndex)
    (hdirection : direction ≠ normal) (derivative : SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) :
    oddGradient normal derivative direction (EllipticPdes.Extension.reflectLI normal point) =
      -oddGradient normal derivative direction point := by
  simpa only [EllipticPdes.Extension.reflectSign, if_neg hdirection, neg_mul, one_mul] using
    oddGradient_reflection normal direction derivative point

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
