import JSPPenrose.PrincipalDriftState

/-! The scalar evaluation formula is exactly the original weighted principal tensor and the signed vector pairing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def pairingState (data : SmoothInitialData M) (x : M)
    (s z : ℝ) (p v w : SpatialTangent x) : PairingState :=
  (((z,data.tangentNorm x p),(s,data.metric.inner x v w)),
    ((data.metric.inner x p v,data.metric.inner x p w),
    (data.secondFundamentalForm x p v,data.secondFundamentalForm x p p)))

theorem original_pairings (data : SmoothInitialData M) (n : ℝ) (hn : 0 < n)
    (Z F : M → ℝ) (s : ℝ) (x : M) (v w : SpatialTangent x) :
    let d := dataAt data s
    pairingOutputs n hn (pairingState data x s (Z x) (data.gradient F x) v w) =
      (4 * conformalWeight d Z F n hn x * principalTensor d Z F n hn x v w,
        data.metric.inner x (vectorLoad d Z F n hn s x) v) := by
  let d := dataAt data s
  let p := data.gradient F x
  let r := data.tangentNorm x p
  have nr : 0 ≤ r := data.tangentNorm_nonneg x _
  have sq : slopeNormSq d F x = r ^ 2 := (data.tangentNorm_sq x p).symm
  have root : Real.sqrt (slopeNormSq d F x) = r := by rw [sq,Real.sqrt_sq nr]
  have h : height d Z F n hn x = profileHeight n hn (Z x,r) := by
    rw [height,root]
  have form : principalTensor d Z F n hn x v w = data.metric.inner x v w -
      correction d Z F n hn x * data.metric.inner x p v * data.metric.inner x p w := by
    rw [principalTensor_apply,← data.gradient_pairing,← data.gradient_pairing]
    rfl
  have tensor (a b : SpatialTangent x) : d.secondFundamentalForm x a b =
      tensorFactor s * data.secondFundamentalForm x a b := by
    change tensorFactor s * data.secondFundamentalForm x a b + 0 * data.metric.inner x a b = _
    rw [zero_mul,add_zero]
  have drift : data.metric.inner x (vectorLoad d Z F n hn s x) v =
      max (1-s) 0 * conformalWeight d Z F n hn x *
        (tensorFactor s*(fluxWeight d Z F n hn x * data.secondFundamentalForm x p v) -
          correction d Z F n hn x *
            (tensorFactor s*(fluxWeight d Z F n hn x * data.secondFundamentalForm x p p)) *
            data.metric.inner x p v) := by
    change d.metric.inner x (vectorLoad d Z F n hn s x) v = _
    rw [vectorLoad,map_smul,smul_apply,smul_eq_mul,tensorDrift_pairing,
      ← data.gradient_pairing,tensor,tensor]
    simp only [slopeVector,map_smul,smul_apply,smul_eq_mul]
    rfl
  change pairingOutputs n hn (pairingState data x s (Z x) p v w) =
    (4 * conformalWeight d Z F n hn x * principalTensor d Z F n hn x v w,
      data.metric.inner x (vectorLoad d Z F n hn s x) v)
  rw [form,drift]
  simp only [pairingOutputs,pairingState,conformalWeight,denominator,
    correction,fluxWeight,h,sq]
  rfl

end JSPPenrose.IntrinsicFixedProfileSecondMap
