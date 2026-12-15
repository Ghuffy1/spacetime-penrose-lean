import JSPPenrose.TwistBalance
import JSPPenrose.TwistElectricDerivative

/-! The spatial twist has zero divergence in the original metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

lemma rotation_trace (R : Potentials d) (x : X) (V : SpatialVectorField X) :
    tr ((rotation R x).comp (d.connection V x)) =
      tr ((d.connection R.Y x).comp (d.connection V x)) +
      R.u x * tr ((shape d x).comp (d.connection V x)) := by
  change LinearMap.trace ℝ (SpatialTangent x)
    (((d.connection R.Y x).comp (d.connection V x)).toLinearMap +
      R.u x • ((shape d x).comp (d.connection V x)).toLinearMap) = _
  rw [map_add,map_smul,smul_eq_mul]
  rfl

namespace Equations
variable (H : Equations R)
include H

lemma div_angular (h : Regular V) (x : X) :
    d.vectorDivergence (angular R V) x =
      source R x (V x) + tr ((rotation R x).comp (d.connection V x)) := by
  have ht := d.connection_apply_smooth (h x) (R.shift x)
  have hk := raised_regular d h x
  rw [angular,d.vectorDivergence_add (first := d.covariantDerivative V R.Y) (ht.mdifferentiableAt (by simp))
      (((R.lapse x).smul_section hk).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp)),divergence_transport h R.shift,H.grad_shift,
    divergence_raised h,rotation_trace,source,d.momentumCovector_apply,tau,raised]
  ring

lemma div_flux (h : Regular V) (x : X) :
    d.vectorDivergence (flux R V) x =
      d.metric.inner x (electric R x) (d.connection V x (R.Y x)) -
      d.metric.inner x (R.Y x) (d.connection V x (electric R x)) -
      R.u x * tr ((rotation R x).comp (d.connection V x)) := by
  have he := electric_reg R
  have he' := he x
  have hx := R.shift x
  have h1 := pair_reg d he h x
  have h2 := pair_reg d R.shift h x
  have ha := angular_reg R h x
  have h₁ := h1.smul_section hx
  have h₂ := h2.smul_section he'
  have hu := R.lapse x
  rw [flux,d.vectorDivergence_sub ((h₁.sub_section h₂).mdifferentiableAt (by simp))
    ((hu.smul_section ha).mdifferentiableAt (by simp)),
    d.vectorDivergence_sub (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (h1.mdifferentiableAt (by simp)) (hx.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (h2.mdifferentiableAt (by simp)) (he'.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (hu.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
    H.div_shift,H.balance,derivative_pair he h,derivative_pair R.shift h,H.div_angular h,
    angular_value,pair]
  linear_combination H.flux_cancel (V x)

theorem divergence {ι : Type*} [Fintype ι] (h : Regular V) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)),
      d.vectorDivergence (flux R V) x =
        -(∑ i, d.metric.inner x (q R x (e i)) (d.connection V x (e i))) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e
  rw [H.div_flux h,trace_sum d x e]
  simp only [q,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,comp_apply,
    Finset.sum_sub_distrib,sum_vector d x e]
  have he : (∑ i, R.u x * d.metric.inner x (rotation R x (e i)) (d.connection V x (e i))) =
      -(R.u x * ∑ i, d.metric.inner x (rotation R x (d.connection V x (e i))) (e i)) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [H.skew x (e i),mul_neg]
  rw [he]
  ring

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
