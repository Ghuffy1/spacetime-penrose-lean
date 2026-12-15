import JSPPenrose.BrayNullFrame
import JSPPenrose.DirectionsTrace

/-! In a transverse two-plane the two momentum constraints determine both
components of the restriction of the Codazzi difference. -/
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

namespace NullKilling
variable (H : NullKilling R)
local notation "𝑢" => R.u x
local notation "𝑌" => R.Y x
local notation "𝑔" => d.metric.inner x
local notation "𝑘" => d.secondFundamentalForm x
local notation "𝑛" => normal R x
local notation "𝑊" => drift R x
local notation "𝑑𝑘" => d.secondFundamentalDerivative x
local notation "𝑩" => d.connection (normal R) x
local notation "𝑫" => d.connection (drift R) x
variable {v b : SpatialTangent x}

variable {a z : SpatialTangent x}

lemma Frame.resolve (F : Frame d a v b) (c : SpatialTangent x) :
    𝑔 a c • a + 𝑔 v c • v + 𝑔 b c • b = c := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  have he : ∑ i, 𝑔 (e i) c • e i = c := e.sum_repr' c
  rwa [Fin.sum_univ_three,h₀,h₁,h₂] at he

lemma Frame.expand (F : Frame d a v b) (hz : 𝑔 a z = 0) :
    z = 𝑔 v z • v + 𝑔 b z • b := by
  have he := F.resolve z
  rw [hz,zero_smul,zero_add] at he
  exact he.symm

variable [T2Space X]
lemma Frame.momentum (F : Frame d a v b) (c : SpatialTangent x) :
    d.momentumCovector x c = 𝑑𝑘 a a c + 𝑑𝑘 v v c + 𝑑𝑘 b b c -
      (𝑑𝑘 c a a + 𝑑𝑘 c v v + 𝑑𝑘 c b b) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  obtain ⟨B,hB,hx⟩ := Moments.Parallel.frame d x e
  have h := Moments.Velocity.Directions.trace_derivative hB c
  simp only [tau,Fin.sum_univ_three,hx,h₀,h₁,h₂] at h
  rw [d.momentumCovector_apply,d.intrinsicDivergence_eq_sum x e,← h,
    Fin.sum_univ_three,h₀,h₁,h₂]

lemma Frame.slot (F : Frame d a v b)
    (ha : ∀ u w, 𝑑𝑘 u w a = 𝑑𝑘 w u a)
    (hv : d.momentumCovector x v = 0) : 𝑑𝑘 v b b = 𝑑𝑘 b v b := by
  rw [F.momentum,d.secondFundamentalDerivative_symmetric x a a v,ha a v,
    d.secondFundamentalDerivative_symmetric x b b v] at hv
  linarith only [hv]

lemma Frame.codazzi (F : Frame d a v b)
    (ha : ∀ u w, 𝑑𝑘 u w a = 𝑑𝑘 w u a)
    (hv : d.momentumCovector x v = 0) (hb : d.momentumCovector x b = 0)
    (c : SpatialTangent x) : 𝑑𝑘 v b c = 𝑑𝑘 b v c := by
  rw [← F.resolve c]
  simp only [map_add,map_smul,smul_eq_mul,ha v b,F.slot ha hv,F.swap.slot ha hb]

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

