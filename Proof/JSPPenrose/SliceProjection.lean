import JSPPenrose.SliceRegular

/-! Completeness of the tangent vectors together with the timelike unit normal. -/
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

def SliceFrame.component (F : SliceFrame) (x : E) (v : V) (i : I) : ℝ :=
  ∑ j, (F.metric x)⁻¹ i j * lor v (F.tangent j x)

theorem component_add (u v : V) (i : I) : F.component x (u+v) i =
    F.component x u i + F.component x v i := by
  simp only [SliceFrame.component,lor_add,mul_add,Finset.sum_add_distrib]

theorem component_smul (c : ℝ) (u : V) (i : I) :
    F.component x (c • u) i = c * F.component x u i := by
  simp only [SliceFrame.component,lor_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem component_sum {α : Type*} (s : Finset α) (U : α → V) (i : I) :
    F.component x (∑ j ∈ s, U j) i = ∑ j ∈ s, F.component x (U j) i := by
  simp only [SliceFrame.component,lor_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem SliceBasis.ortho (h : SliceBasis F x) (i : I) :
    lor (F.normal x) (F.tangent i x) = 0 := (lor_comm _ _).trans (h.orth _)

theorem SliceBasis.component_normal (h : SliceBasis F x) (i : I) :
    F.component x (F.normal x) i = 0 := by
  simp [SliceFrame.component,h.ortho]

theorem SliceBasis.component_tangent (h : SliceBasis F x) (i j : I) :
    F.component x (F.tangent i x) j = (1:CovariantTensor) j i := by
  have he := Matrix.nonsing_inv_mul (F.metric x) (isUnit_iff_ne_zero.mpr h.positive.det_pos.ne')
  rw [← he,Matrix.mul_apply,SliceFrame.component]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (lor_comm _ _)

def SliceFrame.coordinates (F : SliceFrame) (x : E) : V →ₗ[ℝ] V where
  toFun u := (-lor u (F.normal x),WithLp.toLp 2 (F.component x u))
  map_add' u v := by
    ext i
    · simp [lor_add,add_comm]
    · exact component_add u v i
  map_smul' c u := by
    ext i
    · simp [lor_smul]
    · exact component_smul c u i

def SliceFrame.assemble (F : SliceFrame) (x : E) (w : V) : V :=
  w.1 • F.normal x + ∑ j, w.2 j • F.tangent j x

theorem SliceBasis.read (h : SliceBasis F x) (w : V) :
    F.coordinates x (F.assemble x w) = w := by
  ext i
  · change -lor (F.assemble x w) (F.normal x) = _
    simp [SliceFrame.assemble,lor_add,lor_smul,lor_sum,h.orth,h.unit]
  · change F.component x (F.assemble x w) i = w.2 i
    simp [SliceFrame.assemble,component_add,component_sum,component_smul,h.component_normal,
      h.component_tangent,Matrix.one_apply]

theorem SliceBasis.recover (h : SliceBasis F x) (u : V) :
    F.assemble x (F.coordinates x u) = u := by
  have hs : Function.Surjective (F.coordinates x) := fun w => ⟨_,h.read w⟩
  exact (LinearMap.injective_iff_surjective.mpr hs) (h.read _)

theorem SliceBasis.resolve (h : SliceBasis F x) (u : V) :
    u = (-lor u (F.normal x)) • F.normal x +
      ∑ i, F.component x u i • F.tangent i x := (h.recover u).symm

end JSPPenrose.RestCorrection
