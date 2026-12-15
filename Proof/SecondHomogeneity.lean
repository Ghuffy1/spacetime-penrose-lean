module
public import ProfileEstimates.InteriorProfileEquations
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Matrix
open scoped Matrix.Norms.Elementwise

def scaleDifferentiatedJet (t : ℝ) (j : Input) : Input :=
  (j.1,t • j.2.1,j.2.2.1,t • j.2.2.2)

private theorem trace_scale (G K : CovariantTensor) (t : ℝ) :
    tensorTrace G (t • K)=t*tensorTrace G K := by
  unfold tensorTrace
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1; ext i; congr 1; ext k; ring

private theorem square_scale (G K : CovariantTensor) (t : ℝ) :
    tensorNormSq G (t • K)=t^2*tensorNormSq G K := by
  unfold tensorNormSq
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1; ext i; congr 1; ext k; congr 1; ext a; congr 1; ext b; ring

private theorem pairing_scale (K : CovariantTensor) (v w : CartesianPoint) (t : ℝ) :
    tensorPairing (t • K) v w=t*tensorPairing K v w := by
  unfold tensorPairing
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1; ext i; congr 1; ext k; ring

private theorem pairing_scale_right (K : CovariantTensor) (v w : CartesianPoint) (t : ℝ) :
    tensorPairing K v (t • w)=t*tensorPairing K v w := by
  unfold tensorPairing
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1; ext i; congr 1; ext k; ring

/-- The full quadratic expression in the original second equation is jointly
homogeneous of degree two in the tensor, the second gradient, and the first
covariant Hessian. Its coefficients only see the first gradient and second value. -/
theorem quadratic_scale_differentiated (G K : CovariantTensor) (scale : ℝ) (hs : 0<scale)
    (j : Input) (t : ℝ) :
    quadratic G (t • K) scale hs (scaleDifferentiatedJet t j) = t^2*quadratic G K scale hs j := by
  let z := scaleDifferentiatedJet t j
  have hv : gradient G z = gradient G j := rfl
  have hslope : slopeVector G scale hs z = slopeVector G scale hs j := rfl
  have hflux : fluxWeight G scale hs z = fluxWeight G scale hs j := rfl
  have hheight : height G scale hs z = height G scale hs j := rfl
  have hresp : response G scale hs z = response G scale hs j := rfl
  have hcorr : correction G scale hs z = correction G scale hs j := rfl
  have hsum : sumTensor G (t • K) scale hs z = t • sumTensor G K scale hs j := by
    unfold sumTensor
    rw [hflux,smul_add]
    exact congrArg (fun a => t • K+a) (smul_comm _ _ _)
  have hcov : heightCovector G scale hs z = t • heightCovector G scale hs j := by
    unfold heightCovector
    rw [hresp,hflux,hv]
    change _ • ((4:ℝ) • (t • j.2.1)-_ • ((t • j.2.2.2) *ᵥ gradient G j)) = _
    rw [Matrix.smul_mulVec,smul_comm (4:ℝ) t,smul_comm (fluxWeight G scale hs j^2) t,
      ←smul_sub,smul_comm _ t]
  have hdiff : differenceTensor G (t • K) scale hs z = t • differenceTensor G K scale hs j := by
    unfold differenceTensor
    rw [hsum,hcov,hflux,hheight,show z.2.2.1=j.2.2.1 from rfl,
      Matrix.smul_vecMulVec t,Matrix.vecMulVec_smul t,←smul_add,
      smul_comm (CoupledWarp.profileSlope scale (height G scale hs j)) t,←smul_add]
  have htrace : traceValue G (t • K) scale hs z = t*traceValue G K scale hs j := by
    unfold traceValue; rw [hsum,hcorr,hv,trace_scale,pairing_scale]; ring
  change quadratic G (t • K) scale hs z = _
  dsimp only [quadratic]
  rw [hsum,hdiff,hcov,hflux,hheight,hslope,htrace,hresp,show z.2.2.1=j.2.2.1 from rfl]
  simp only [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct, square_scale,trace_scale,
    pairing_scale,pairing_scale_right,smul_eq_mul]
  ring

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.quadratic_scale_differentiated
