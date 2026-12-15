import JSPPenrose.PreparedCoupledExistence

/-! Parity of the field jets, their traces and the completed-square term in matching coordinate frames. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open CoupledWarp Matrix

def reflectedJet (u : Input) : Input := (u.1,u.2.1,-u.2.2.1,-u.2.2.2)

variable (g K : CovariantTensor) (n : ℝ) (hn : 0 < n) (j : Input)

theorem reflected_slope :
    slopeNormSq g (reflectedJet j) = slopeNormSq g j := by
  simp only [slopeNormSq,reflectedJet,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]

theorem reflected_gradient : gradient g (reflectedJet j) = -gradient g j := by
  simp only [gradient,reflectedJet,mulVec_neg]

theorem reflected_height : height g n hn (reflectedJet j) = height g n hn j := by
  rw [height,reflected_slope]; rfl

theorem reflected_denominator : denominator g n hn (reflectedJet j) = denominator g n hn j := by
  rw [denominator,reflected_height,reflected_slope]; rfl

theorem reflected_flux : fluxWeight g n hn (reflectedJet j) = fluxWeight g n hn j := by
  rw [fluxWeight,reflected_height,reflected_denominator]; rfl

theorem reflected_response : response g n hn (reflectedJet j) = response g n hn j := by
  rw [response,reflected_height,reflected_slope]; rfl

theorem reflected_slope_vector : slopeVector g n hn (reflectedJet j) = -slopeVector g n hn j := by
  simp only [slopeVector,reflected_flux,reflected_gradient,smul_neg]

theorem reflected_height_covector :
    heightCovector g n hn (reflectedJet j) = heightCovector g n hn j := by
  simp only [heightCovector,reflected_response,reflected_flux,reflected_gradient]
  simp only [reflectedJet,neg_mulVec,mulVec_neg,neg_neg]

theorem reflected_sum : sumTensor g (-K) n hn (reflectedJet j) = -sumTensor g K n hn j := by
  simp only [sumTensor,reflected_flux]
  simp only [reflectedJet,smul_neg,neg_add]

theorem reflected_difference :
    differenceTensor g (-K) n hn (reflectedJet j) = -differenceTensor g K n hn j := by
  simp only [differenceTensor,reflected_sum,reflected_height,reflected_flux,reflected_height_covector]
  ext a b
  simp only [reflectedJet,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,vecMulVec_apply,
    Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem reflected_tensor_trace : tensorTrace g (-K) = -tensorTrace g K := by
  simp only [tensorTrace,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem reflected_tensor_norm : tensorNormSq g (-K) = tensorNormSq g K := by
  simp only [tensorNormSq,Matrix.neg_apply,mul_neg,neg_mul,neg_neg]

theorem reflected_tensor_pair (v w : CartesianPoint) :
    tensorPairing (-K) (-v) w = tensorPairing K v w := by
  simp only [tensorPairing,Matrix.neg_apply,Pi.neg_apply,neg_mul_neg]

theorem reflected_tensor_triple (v w : CartesianPoint) :
    tensorPairing (-K) (-v) (-w) = -tensorPairing K v w := by
  rw [reflected_tensor_pair]
  simp only [tensorPairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem reflected_trace :
    traceValue g (-K) n hn (reflectedJet j) = -traceValue g K n hn j := by
  simp only [traceValue,reflected_sum,reflected_gradient,reflected_tensor_trace,
    reflected_tensor_triple,correction,reflected_height,reflected_response,reflected_flux]
  ring

theorem reflected_quadratic :
    quadratic g (-K) n hn (reflectedJet j) = quadratic g K n hn j := by
  simp only [quadratic,reflected_sum,reflected_difference,reflected_height_covector,
    reflected_slope_vector,reflected_trace,reflected_height,reflected_response,reflected_flux,
    reflected_tensor_norm,reflected_tensor_trace,reflected_tensor_triple]
  simp only [reflected_tensor_pair,reflectedJet,smul_neg,neg_dotProduct]
  ring

theorem reflected_scalar_load (s δ τ ε C ρ p q : ℝ) (m : ℝ → ℝ) :
    scalarLoad g (-K) n hn s δ τ ε C ρ p q m (reflectedJet j) =
    scalarLoad g K n hn s δ τ ε C ρ p q m j := by
  simp only [scalarLoad,conformalWeight,reflected_height,reflected_denominator,
    reflected_quadratic,reflected_slope]

end JSPPenrose.FixedProfileJet
