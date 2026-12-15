import JSPPenrose.BrayNullJet
import JSPPenrose.BrayNullProjection

/-! The Codazzi identity on planes orthogonal to the null shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

open NullKilling

theorem transverse_codazzi [T2Space X]
    (hdU : ∀ x, d.gradient R.u x = -(shape d x (R.Y x)))
    (hdY : ∀ x v, d.connection R.Y x v = -(R.u x • shape d x v))
    (hN : ∀ x, R.N x = 0) (hu : ∀ x, 0 < R.u x)
    (hA : ∀ x, Saturated R x) {a b : SpatialTangent x}
    (ha : d.metric.inner x (R.Y x) a = 0) (hb : d.metric.inner x (R.Y x) b = 0)
    (c : SpatialTangent x) :
    d.secondFundamentalDerivative x a b c = d.secondFundamentalDerivative x b a c := by
  by_cases ha₀ : a = 0
  · change d.secondFundamentalCovariantDerivative x a b c =
      d.secondFundamentalCovariantDerivative x b a c
    simp [ha₀]
  let n := normal R x
  have he : R.Y x = R.u x • n := (smul_inv_smul₀ (hu x).ne' _).symm
  have hn : d.metric.inner x n n = 1 := by
    have h := hN x
    rw [Potentials.N,he] at h
    simp only [map_smul,smul_apply,smul_eq_mul] at h
    apply mul_left_cancel₀ (sq_pos_of_pos (hu x)).ne'
    linarith only [h]
  have hperp (v : SpatialTangent x) :
      d.metric.inner x (R.Y x) v = 0 ↔ d.metric.inner x n v = 0 := by
    rw [he,map_smul,smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right (hu x).ne']
  have hm (v : SpatialTangent x) (hv : d.metric.inner x n v = 0) :
      d.momentumCovector x v = 0 := by
    have h := (hA x).pairing v
    rw [(hperp _).mpr hv,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hu x).ne'
  have hs (v w : SpatialTangent x) : d.secondFundamentalDerivative x v w n =
      d.secondFundamentalDerivative x w v n := by
    have h := shift_codazzi hdU hdY v w
    rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact mul_left_cancel₀ (hu x).ne' h
  obtain ⟨s,v,hp,rfl,hv⟩ := scale_nonzero d ha₀
  rw [hperp,map_smul,smul_eq_mul] at ha
  have hnv := (mul_eq_zero.mp ha).resolve_left hp.ne'
  obtain ⟨w,F⟩ := complete hn hv hnv
  have hw := F.codazzi hs (hm _ hnv) (hm _ F.ab) c
  rw [F.expand ((hperp _).mp hb)]
  simp only [d.secondFundamentalDerivative_add_direction,d.secondFundamentalDerivative_smul_direction,
    map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hw]
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

