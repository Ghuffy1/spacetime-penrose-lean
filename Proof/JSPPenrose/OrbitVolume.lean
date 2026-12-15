import JSPPenrose.OrbitWeighted
import JSPPenrose.OrbitConnection
import JSPPenrose.OrbitContractions

/-! The two divergence operators agree when weighted by their respective lapses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


lemma nearby_field (v : SpatialTangent x) : ∃ V : SpatialVectorField X,
    V x = v ∧ ∀ᶠ y in 𝓝 x, FieldAt V y := by
  let t := trivializationAt SpatialPoint (SpatialTangent : X → Type _) x
  let a := (t ⟨x,v⟩).2
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  refine ⟨fun y => t.symm y a,t.symm_apply_apply_mk hx v,?_⟩
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  apply (t.contMDiffAt_section_iff hy).mpr
  apply (contMDiffAt_const (c := a)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hy] with z hz
  have he := congrArg Prod.snd (t.apply_mk_symm hz a)
  exact he

lemma weighted_add (d : SmoothInitialData X) (u : X → ℝ) (hv : FieldAt V x) (hw : FieldAt W x) :
    weighted d u (V + W) x = weighted d u V x + weighted d u W x := by
  simp only [weighted,d.vectorDivergence_add (hv.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp)),Pi.add_apply,map_add]
  ring

lemma weighted_smul (d : SmoothInitialData X) (u : X → ℝ) {g : X → ℝ}
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g x) (hw : FieldAt W x) :
    weighted d u (g • W) x = g x * weighted d u W x + δ g x (W x) := by
  simp only [weighted,d.vectorDivergence_smul (hg.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp)),show (g • W) x = g x • W x from rfl,map_smul,smul_eq_mul]
  ring

lemma weighted_congr (d : SmoothInitialData X) (u : X → ℝ) (hv : FieldAt V x) (hw : FieldAt W x)
    (he : V =ᶠ[𝓝 x] W) : weighted d u V x = weighted d u W x := by
  have hh := d.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hv.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)) (by simp) he
  unfold weighted vectorDivergence
  rw [hh,he.self_of_nhds]

variable (H : Timelike R)
include H

lemma orbit_rate (v : SpatialTangent x) : rate (L R) x v = f R x v := by
  rw [rate,smul_apply,smul_eq_mul,dL H,inv_mul_cancel_left₀ (L_pos H x).ne']

lemma div_equal (hw : FieldAt W x) :
    weighted (metric H) (L R) W x = weighted d R.u W x := by
  change tr ((metric H).connection W x) + rate (L R) x (W x) =
    tr (d.connection W x) + c R x (W x)
  rw [connection_map H hw,trace_add,trace_change H,orbit_rate H]
  ring

lemma gradient : (metric H).gradient (L R) = L R • F R := by
  funext y
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨(metric H).metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change (metric H).metric.inner y _ w = (metric H).metric.inner y (L R y • F R y) w
  rw [(metric H).gradient_pairing,dL H,map_smul,smul_apply,smul_eq_mul,force_pair H]

lemma harmonic (x : X) : (metric H).laplacian (L R) x = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨(metric H).metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  have he : (metric H).vectorDivergence ((metric H).gradient (L R)) x =
      (metric H).laplacian (L R) x := by
    rw [divergence_sum (metric H) x e,(metric H).laplacian_eq_sum _ x e]
    rfl
  rw [← he,gradient H,(metric H).vectorDivergence_smul
    ((L_reg H x).mdifferentiableAt (by simp)) ((F_reg H x).mdifferentiableAt (by simp)),
    rate_eq (L_pos H)]
  have hz := div_equal H (F_reg H x)
  have hh : weighted d R.u (F R) x = 0 := div_F H x
  rw [hh,weighted] at hz
  linarith only [congrArg (fun z => L R x * z) hz]

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
