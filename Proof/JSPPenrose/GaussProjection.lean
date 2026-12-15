import JSPPenrose.SliceSecond

/-! Contraction of the tangential part of the commutator in the JSP Ricci convention. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {F : SliceFrame} {x : E}

theorem component_sub (u v : V) (i : I) : F.component x (u-v) i =
    F.component x u i - F.component x v i := by
  simp only [SliceFrame.component,lor_sub,mul_sub,Finset.sum_sub_distrib]

theorem RegularSlice.twice_swap (h : RegularSlice F x) (i j k : I) :
    F.twice i j k x = F.twice i k j x :=
  cov_agree F (h.compatible.mono fun _ hy => hy.torsion j k) i

def SliceFrame.contracted (F : SliceFrame) (x : E) (k j : I) :=
  ∑ i, F.component x (F.curvature i j k x) i

theorem RegularSlice.gauss (h : RegularSlice F x) (k j : I) :
    F.contracted x k j =
      coordinateRicci F.metric x k j +
      tensorTrace F.metric F.form x * F.form x k j -
        ∑ i, ∑ a, (F.metric x)⁻¹ i a * F.form x k i * F.form x j a := by
  unfold SliceFrame.contracted SliceFrame.curvature
  simp_rw [component_sub,h.twice_swap _ j k]
  have he (i : I) : F.component x (F.twice j i k x) i =
      F.component x (F.twice j k i x) i := by rw [h.twice_swap j i k]
  simp_rw [he,h.tangent_twice]
  rw [coordinateRicci,tensorTrace,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  have he₁ : (∑ a, F.form x k j * ((F.metric x)⁻¹ i a * F.form x i a)) =
      ∑ a, (F.metric x)⁻¹ i a * F.form x i a * F.form x k j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have he₂ : (∑ a, F.form x k i * ((F.metric x)⁻¹ i a * F.form x j a)) =
      ∑ a, (F.metric x)⁻¹ i a * F.form x k i * F.form x j a :=
    Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he₁,he₂]
  simp only [mul_comm (coordinateChristoffel F.metric x _ k _)
    (coordinateChristoffel F.metric x i _ _)]
  ring

end JSPPenrose.RestCorrection
