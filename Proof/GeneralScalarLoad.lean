import JSPPenrose.OriginalProfileFields
import GeneralLoadFields
import JSPPenrose.FiniteTensorContinuity
import JSPPenrose.FiniteHessianContinuity

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open Bundle FiberBundle Filter Manifold Set CoupledWarp
open scoped BigOperators ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

theorem sumTensor_pairing_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContinuousAt (fun other => sumTensor data prescribed function scale hscale other
      (first other) (second other)) point := by
  have htensor := SmoothInitialData.tensorEvaluation_contMDiffAt_zero
    ((data.tensor_smooth.contMDiffAt (x := point)).of_le (by simp)) hfirst hsecond
  have hweight := (scalar_fields_contMDiffAt_one data prescribed function scale hscale
    hprescribed hfunction).2.2.2.continuousAt
  have h := htensor.continuousAt.add (hweight.mul
    (data.hessianTensor_pairing_continuousAt_two_of_zero_fields hfunction hfirst hsecond))
  exact h

theorem differenceTensor_pairing_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) point) :
    ContinuousAt (fun other => differenceTensor data prescribed function scale hscale other
      (first other) (second other)) point := by
  have ht := height_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction
  have hw := (slopeVector_contMDiffAt_one data prescribed function scale hscale
    hprescribed hfunction).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)
  have hmetric := (data.metric.contMDiff point).of_le (by simp : (0 : ℕ∞ω) ≤ ∞)
  have h := (sumTensor_pairing_continuousAt_two data prescribed function scale hscale
    hprescribed hfunction hfirst hsecond).add
      (((profileSlope_contDiff scale).continuous.continuousAt.comp ht.continuousAt).mul
        (((ht.mvfderiv hfirst (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.mul
          (SmoothInitialData.tensorEvaluation_contMDiffAt_zero hmetric hw hsecond).continuousAt).add
        ((ht.mvfderiv hsecond (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.mul
          (SmoothInitialData.tensorEvaluation_contMDiffAt_zero hmetric hw hfirst).continuousAt)))
  exact h

theorem differenceTensor_contractions_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContinuousAt (data.intrinsicTrace (differenceTensor data prescribed function scale hscale)) point ∧
      ContinuousAt (data.intrinsicTensorNormSq (differenceTensor data prescribed function scale hscale)) point := by
  let e := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := e.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hp : point ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hentry (first second : SpatialIndex) := differenceTensor_pairing_continuousAt_two
    data prescribed function scale hscale hprescribed hfunction
      ((hframe.contMDiffAt e.open_baseSet hp first).of_le (by simp))
      ((hframe.contMDiffAt e.open_baseSet hp second).of_le (by simp))
  have hinverse (first second : SpatialIndex) :=
    (data.frameInverseGram_smoothAt hframe e.open_baseSet hp first second).continuousAt
  constructor
  · have hsum : ContinuousAt (fun other => ∑ first, ∑ second,
        (data.frameGram (e.localFrame basis) other)⁻¹ first second *
          differenceTensor data prescribed function scale hscale other
            (e.localFrame basis first other) (e.localFrame basis second other)) point := by
      apply tendsto_finsetSum Finset.univ
      intro first _
      apply tendsto_finsetSum Finset.univ
      intro second _
      exact (hinverse first second).mul (hentry first second)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hp] with other hother
    exact data.intrinsicTrace_eq_frameSum _ hframe hother
  · have hsum : ContinuousAt (fun other => ∑ first, ∑ second, ∑ third, ∑ fourth,
        (data.frameGram (e.localFrame basis) other)⁻¹ first third *
          (data.frameGram (e.localFrame basis) other)⁻¹ second fourth *
          differenceTensor data prescribed function scale hscale other
            (e.localFrame basis first other) (e.localFrame basis second other) *
          differenceTensor data prescribed function scale hscale other
            (e.localFrame basis third other) (e.localFrame basis fourth other)) point := by
      apply tendsto_finsetSum Finset.univ
      intro first _
      apply tendsto_finsetSum Finset.univ
      intro second _
      apply tendsto_finsetSum Finset.univ
      intro third _
      apply tendsto_finsetSum Finset.univ
      intro fourth _
      exact (((hinverse first third).mul (hinverse second fourth)).mul
        (hentry first second)).mul (hentry third fourth)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hp] with other hother
    exact data.intrinsicTensorNormSq_eq_frameSum _ hframe hother

theorem quadratic_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContinuousAt (quadratic data prescribed function scale hscale) point := by
  have ht := height_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction
  have hw := (slopeVector_contMDiffAt_one data prescribed function scale hscale
    hprescribed hfunction).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)
  have hdt := data.gradient_contMDiffAt_zero ht
  have hmetric := (data.metric.contMDiff point).of_le (by simp : (0 : ℕ∞ω) ≤ ∞)
  have hQ := differenceTensor_contractions_continuousAt_two data prescribed function scale hscale
    hprescribed hfunction
  have hp := (profileSlope_contDiff scale).continuous.continuousAt.comp ht.continuousAt
  have hF := traceValue_continuousAt_two data prescribed function scale hscale hprescribed.continuousAt hfunction
  have hQpair := differenceTensor_pairing_continuousAt_two data prescribed function scale hscale
    hprescribed hfunction hw hdt
  have hSw := sumTensor_pairing_continuousAt_two data prescribed function scale hscale
    hprescribed hfunction hw hw
  have hwPair := (SmoothInitialData.tensorEvaluation_contMDiffAt_zero hmetric hw hdt).continuousAt
  have hdtPair := (SmoothInitialData.tensorEvaluation_contMDiffAt_zero hmetric hdt hdt).continuousAt
  have hnorm := (slopeNormSq_contMDiffAt_one data function hfunction).continuousAt
  have hlapse := (profileLapse_contDiff scale).continuous.continuousAt.comp ht.continuousAt
  have hD : ContinuousAt (denominator data prescribed function scale hscale) point :=
    continuousAt_const.add ((hlapse.pow 2).mul hnorm)
  have hresponse : ContinuousAt (fun other =>
      normSquareResponse (profileLapse scale) (height data prescribed function scale hscale other)
        (slopeNormSq data function other)) point := by
    simp only [normSquareResponse, logarithmicSlope_profileLapse]
    exact
      continuousAt_const.add (hp.mul (continuousAt_const.sub
        (hD.inv₀ (denominator_pos data prescribed function scale hscale point).ne')))
  have hresponsePositive := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (height data prescribed function scale hscale point) (slopeNormSq data function point) (slopeNormSq_nonneg data function point)
  exact ((((hQ.2.sub (hQ.1.pow 2)).div_const 2).add
    (continuousAt_const.mul (hQpair.sub (hQ.1.mul hwPair)))).add
      ((continuousAt_const.mul (hp.add continuousAt_const)).mul (hdtPair.sub (hwPair.pow 2)))).add
        (hF.mul ((hF.add (((hp.add continuousAt_const).div hresponse hresponsePositive.ne').mul hSw)).add
          ((continuousAt_const.mul (hp.add continuousAt_const)).mul hwPair)))

theorem continuous_frozen_reaction {X : Type*} [TopologicalSpace X]
    (U : Set X) (p : X) (a h d t e k : ℝ) (penalty : ℝ → ℝ)
    (H W R Q S P B : X → ℝ) (hc : Continuous penalty)
    (hh : ContinuousWithinAt H U p) (hw : ContinuousWithinAt W U p)
    (hr : ContinuousWithinAt R U p) (hq : ContinuousWithinAt Q U p)
    (hs : ContinuousWithinAt S U p) (hp : ContinuousWithinAt P U p)
    (hb : ContinuousWithinAt B U p)
    (pos : 0 < 1 + profileLapse a (H p)^2 * R p) :
    ContinuousWithinAt (fun x => min 1 (4 - h) * W x *
      (d * Q x + S x + d * t * profileLapse a (H x) * R x /
        Real.sqrt (1 + profileLapse a (H x)^2 * R x) -
        penalty (a * (H x + e)) * k * (P x + (1 - (1 + profileLapse a (H x)^2 * R x)⁻¹) * B x)))
      U p := by
  have hl := (profileLapse_contDiff a).continuous.continuousAt.comp_continuousWithinAt hh
  have hd : ContinuousWithinAt (fun x => 1 + profileLapse a (H x)^2 * R x) U p :=
    continuousWithinAt_const.add ((hl.pow 2).mul hr)
  have ha : ContinuousWithinAt (fun x => penalty (a*(H x+e))) U p :=
    hc.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (hh.add continuousWithinAt_const))
  exact (continuousWithinAt_const.mul hw).mul
    ((((continuousWithinAt_const.mul hq).add hs).add
      ((((continuousWithinAt_const.mul continuousWithinAt_const).mul hl).mul hr).div
        hd.sqrt (Real.sqrt_pos.mpr pos).ne')).sub
      ((ha.mul continuousWithinAt_const).mul
        (hp.add ((continuousWithinAt_const.sub (hd.inv₀ pos.ne')).mul hb))))

theorem scalarLoad_continuousAt_two (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (hsourceWeight : ContinuousAt sourceWeight point)
    (hpenaltyZero : ContinuousAt penaltyZero point)
    (hpenaltyOne : ContinuousAt penaltyOne point) (hpenalty : Continuous penalty) :
    ContinuousAt (scalarLoad data prescribed function scale hscale homotopy delta capillarity
      epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty) point := by
  have ht := (height_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction).continuousAt
  have hu := (scalar_fields_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction).1.continuousAt
  have hnorm := (slopeNormSq_contMDiffAt_one data function hfunction).continuousAt
  exact (continuous_frozen_reaction univ point scale homotopy delta
    capillarity epsilon penaltySize penalty (height data prescribed function scale hscale)
    (conformalWeight data prescribed function scale hscale) (slopeNormSq data function)
    (quadratic data prescribed function scale hscale) sourceWeight penaltyZero penaltyOne hpenalty
    ht.continuousWithinAt hu.continuousWithinAt hnorm.continuousWithinAt
    (quadratic_continuousAt_two data prescribed function scale hscale hprescribed hfunction).continuousWithinAt
    hsourceWeight.continuousWithinAt hpenaltyZero.continuousWithinAt hpenaltyOne.continuousWithinAt
    (denominator_pos data prescribed function scale hscale point)).continuousAt Filter.univ_mem

theorem classical_scalarLoad_continuousOn (data : SmoothInitialData M) (D : Set M)
    (Z F : M → ℝ) (scale : ℝ) (hs : 0 < scale) (s δ τ ε k : ℝ)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D)
    (hρ : ContinuousOn ρ (interior D)) (h₀ : ContinuousOn P₀ (interior D))
    (h₁ : ContinuousOn P₁ (interior D)) (hp : Continuous penalty) :
    ContinuousOn (scalarLoad data Z F scale hs s δ τ ε k ρ P₀ P₁ penalty) (interior D) := by
  intro x hx
  have h := isOpen_interior.mem_nhds hx
  apply ContinuousAt.continuousWithinAt
  exact scalarLoad_continuousAt_two data Z F scale hs s δ τ ε k ρ P₀ P₁ penalty
    ((hZ x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx))
    ((hF x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx))
    ((hρ x hx).continuousAt h) ((h₀ x hx).continuousAt h) ((h₁ x hx).continuousAt h) hp

end JSPPenrose.IntrinsicFixedProfileSecondMap
