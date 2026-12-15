module

public import ProfileEstimates.InteriorTensorError
public import JSPPenrose.CompactTensorBounds
public import JSPPenrose.JangTensorGlobalBound
public import JSPPenrose.LocalCoordinateScalarCurvature
public import JSPPenrose.InteriorEllipticChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.SmoothCoordinateChart

open Bundle FiberBundle Filter Manifold Set Topology
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A common bound for every three unit tangent vectors on the compact set,
including independent vectors in the three slots of ∇K. -/
theorem exists_compact_mixed_derivative_bound (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region) :
    ∃ N > (0:ℝ), ∀ p ∈ region, ∀ v w u : SpatialTangent p,
      data.tangentNorm p v = 1 → data.tangentNorm p w = 1 → data.tangentNorm p u = 1 →
      |data.secondFundamentalDerivative p v w u| ≤ N := by
  let tensor := data.secondFundamentalCovariantDerivative
  let good := fun (N : ℝ) (p : M) => ∀ v w u : SpatialTangent p,
    data.tangentNorm p v = 1 → data.tangentNorm p w = 1 → data.tangentNorm p u = 1 →
    |tensor p v w u| ≤ N
  change ∃ N > (0:ℝ), ∀ p ∈ region, good N p
  apply hcompact.induction_on (p := fun S => ∃ N > (0:ℝ), ∀ p ∈ S, good N p)
  · exact ⟨1,zero_lt_one,fun _ hp => hp.elim⟩
  · rintro s t h ⟨N,hN,hb⟩
    exact ⟨N,hN,fun p hp => hb p (h hp)⟩
  · rintro s t ⟨A,hA,hs⟩ ⟨B,hB,ht⟩
    refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
    intro p hp v w u hv hw hu
    rcases hp with h | h
    · exact (hs p h v w u hv hw hu).trans (le_max_left _ _)
    · exact (ht p h v w u hv hw hu).trans (le_max_right _ _)
  · intro base _
    let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    let frame := trivialization.localFrame basis
    let entries : M → ℝ := fun other => ∑ first : SpatialIndex, ∑ second : SpatialIndex, ∑ third : SpatialIndex,
      |tensor other (frame first other) (frame second other) (frame third other)|
    have hentries : ContinuousAt entries base := by
      apply tendsto_finsetSum
      intro first _
      apply tendsto_finsetSum
      intro second _
      apply tendsto_finsetSum
      intro third _
      have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
      have hbase := mem_baseSet_trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      exact (data.secondFundamentalDerivative_smoothAt
        (hframe.contMDiffAt trivialization.open_baseSet hbase first)
        (hframe.contMDiffAt trivialization.open_baseSet hbase second)
        (hframe.contMDiffAt trivialization.open_baseSet hbase third)).continuousAt.abs
    let entryBound := entries base + 1
    have hentryBound : 0 < entryBound := by
      have hnonnegative : 0 ≤ entries base := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [entryBound]
      linarith
    obtain ⟨coefficientBound, hcoefficientPositive, hcoefficients⟩ :=
      data.exists_local_frame_coefficient_bound base
    let C := 27*entryBound*coefficientBound^3
    refine ⟨{p | good C p},?_,C,by dsimp only [C]; positivity,fun _ h => h⟩
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [hcoefficients, hentries.eventually (gt_mem_nhds (by
      change entries base < entries base + 1
      linarith))] with point hpoint hentryPoint
    intro v w u hv hw hu
    let coeff := fun (z : SpatialTangent point) (i : SpatialIndex) =>
      trivialization.localFrameCoeff (𝓡∂ 3) basis i point z
    have hexpand (z : SpatialTangent point) : z = ∑ i, coeff z i • frame i point := by
      have h := trivialization.eq_sum_localFrameCoeff_smul (I := 𝓡∂ 3) (b := basis)
        (s := extend SpatialPoint z) hpoint.1
      simpa only [extend_apply_self] using h
    have hentry (first second third : SpatialIndex) :
        |tensor point (frame first point) (frame second point) (frame third point)| ≤ entryBound := by
      have hthird : |tensor point (frame first point) (frame second point) (frame third point)| ≤
          ∑ index : SpatialIndex, |tensor point (frame first point) (frame second point) (frame index point)| :=
        Finset.single_le_sum
          (f := fun index : SpatialIndex =>
            |tensor point (frame first point) (frame second point) (frame index point)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ third)
      have hsecond : (∑ index : SpatialIndex,
          |tensor point (frame first point) (frame second point) (frame index point)|) ≤
          ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            |tensor point (frame first point) (frame row point) (frame column point)| :=
        Finset.single_le_sum
          (f := fun row : SpatialIndex => ∑ column : SpatialIndex,
            |tensor point (frame first point) (frame row point) (frame column point)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ second)
      have hfirst : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            |tensor point (frame first point) (frame row point) (frame column point)|) ≤ entries point :=
        Finset.single_le_sum
          (f := fun index : SpatialIndex => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            |tensor point (frame index point) (frame row point) (frame column point)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ first)
      exact ((hthird.trans hsecond).trans hfirst).trans hentryPoint.le
    have hb (z : SpatialTangent point) (hz : data.tangentNorm point z = 1) (i : SpatialIndex) :
        |coeff z i| ≤ coefficientBound := by simpa only [hz,mul_one] using hpoint.2 z i
    have hterm (i j k : SpatialIndex) : |coeff v i*coeff w j*coeff u k*
        tensor point (frame i point) (frame j point) (frame k point)| ≤
        coefficientBound*coefficientBound*coefficientBound*entryBound := by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (hb v hv i) (hb w hw j) (abs_nonneg _) hcoefficientPositive.le)
        (hb u hu k) (abs_nonneg _) (mul_nonneg hcoefficientPositive.le hcoefficientPositive.le))
        (hentry i j k) (abs_nonneg _) (by positivity)
    calc
      |tensor point v w u| =
          |∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex,
            coeff v i*coeff w j*coeff u k*tensor point (frame i point) (frame j point) (frame k point)| := by
        have hreverse (summand : SpatialIndex → SpatialIndex → SpatialIndex → ℝ) :
            (∑ first, ∑ second, ∑ third, summand first second third) =
              ∑ third, ∑ second, ∑ first, summand first second third := by
          calc
            _ = ∑ second, ∑ first, ∑ third, summand first second third := Finset.sum_comm
            _ = ∑ second, ∑ third, ∑ first, summand first second third :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
        conv_lhs => rw [hexpand v,hexpand w,hexpand u]
        simp only [map_sum, map_smul, _root_.sum_apply,
          _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
        congr 1
        rw [hreverse]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro third _
        ring
      _ ≤ ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex,
          |coeff v i*coeff w j*coeff u k*tensor point (frame i point) (frame j point) (frame k point)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, ∑ _k : SpatialIndex,
          coefficientBound*coefficientBound*coefficientBound*entryBound :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm i j k
      _ = C := by simp [C]; ring


/-- Coordinate Ricci, tensor size, and every first derivative of the
prepared tensor admit simultaneous bounds on a compact set. The constants
precede the coordinate chart, the point, the slope and both profile fields. -/
theorem exists_compact_normal_background_bounds (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region) :
    ∃ B > (0:ℝ), ∃ N > (0:ℝ), ∃ R > (0:ℝ),
      ∀ (c : SmoothCoordinateChart M) (x : SpatialPoint), x ∈ c.chart.target →
      c.chart.symm x ∈ region → c.metricInCoordinates data x = 1 →
      fderiv ℝ (c.metricInCoordinates data) x = 0 →
      FixedProfileJet.tensorNormSq 1 (c.tensorInCoordinates data x) ≤ B ∧
      (∀ i j k : SpatialIndex, |partialDerivative i (fun y => c.tensorInCoordinates data y j k) x| ≤ N) ∧
      ∀ i : SpatialIndex, |coordinateRicci (c.metricInCoordinates data) x i i| ≤ R := by
  obtain ⟨K,hK,hbound⟩ := data.exists_compact_tensor_pair_bound region hcompact
  obtain ⟨N,hN,hder⟩ := exists_compact_mixed_derivative_bound data region hcompact
  obtain ⟨R,hR,hRic⟩ := data.exists_compact_bilinear_bound data.ricciTensor region hcompact (by
    intro base
    let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    dsimp only
    intro i j
    exact (data.ricciFrameEntry_smoothAt
      (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis)
      trivialization.open_baseSet (mem_baseSet_trivializationAt SpatialPoint _ base) i j).continuousAt)
  refine ⟨9*K^2,by positivity,N,hN,R,hR,?_⟩
  intro c x hx hp hg hnormal
  let p := c.chart.symm x
  let V := fun i => c.coordinateVector i p
  have hu (i : SpatialIndex) : data.tangentNorm p (V i) = 1 := by
    change Real.sqrt (data.metric.inner p (c.coordinateVector i p) (c.coordinateVector i p)) = 1
    simp only [p,c.coordinateVector_in_chart i hx]
    change Real.sqrt (c.metricInCoordinates data x i i) = 1
    simp [hg]
  have hcoeff (i j : SpatialIndex) : |c.tensorInCoordinates data x i j| ≤ K := by
    have h := hbound p hp (V i) (V j)
    rw [hu,hu,mul_one,mul_one] at h
    simpa only [V,p,c.coordinateVector_in_chart i hx,c.coordinateVector_in_chart j hx,tensorInCoordinates] using h
  have hgij (a i j : SpatialIndex) : partialDerivative a (fun y => c.metricInCoordinates data y i j) x = 0 := by
    have h := ((tensorEntryMap i j).hasFDerivAt.comp x
      ((c.metricInCoordinates_contDiffAt data hx).differentiableAt (by simp)).hasFDerivAt).fderiv
    have v := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection a)) h
    change partialDerivative a (fun y => c.metricInCoordinates data y i j) x =
      (fderiv ℝ (c.metricInCoordinates data) x (spatialDirection a)) i j at v
    simpa only [hnormal,_root_.zero_apply,Matrix.zero_apply] using v
  have hΓ (b i j : SpatialIndex) : coordinateChristoffel (c.metricInCoordinates data) x b i j = 0 := by
    simp [coordinateChristoffel,hgij]
  refine ⟨?_,?_,?_⟩
  · rw [FixedProfileJet.tensorNormSq_one]
    calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, K^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          sq_le_sq.mpr ((hcoeff i j).trans (le_abs_self _))
      _ = _ := by simp; ring
  · intro i j k
    have he := c.secondFundamentalDerivative_eq_coordinates data i j k hx
    simp only [hΓ,zero_mul,Finset.sum_const_zero,sub_zero] at he
    rw [← he]
    exact hder p hp (V i) (V j) (V k) (hu i) (hu j) (hu k)
  · intro i
    rw [← c.ricciTensor_eq_coordinates data i i hx]
    simpa only [hu,one_pow,mul_one] using hRic p hp (V i)

end JSPPenrose.SmoothCoordinateChart
