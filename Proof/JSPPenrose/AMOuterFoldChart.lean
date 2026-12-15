import JSPPenrose.AMOuterFoldBox

/-! Time changes in a normal collar preserve every tangential chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.FoldBox

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {S : Type v} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {C : OpenPartialHomeomorph (ℝ × S) M} {g : M → ℝ} {D : SmoothInitialData M}
    {f : ℝ → ℝ} {r a s t : ℝ} {p : M} {b z : S} {x y w : SpatialPoint}

open NormalCollarChart
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "P₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "E₃" => 𝓘(ℝ,SpatialPoint)
local notation "V" => SpatialPoint
local notation "e₀" => spatialDirection 0

@[simp] theorem shift_zero (a : ℝ) (x : V) : shift a x 0 = x 0 + a := by
  simp [shift,spatialDirection]

@[simp] theorem setTime_zero (s : ℝ) (x : V) : setTime s x 0 = s := by
  simp [setTime]

@[simp] theorem retime_zero (f : ℝ → ℝ) (x : V) : retime f x 0 = f (x 0) :=
  setTime_zero _ _

theorem plus_shift (a : ℝ) (x : V) : setTime (x 0 + a) x = shift a x := by
  simp [setTime]

theorem twice_time (s t : ℝ) (x : V) : setTime s (setTime t x) = setTime s x := by
  rw [setTime,setTime_zero,setTime,setTime,shift,shift,shift,add_assoc,← add_smul]
  congr 2
  ring

omit [IsManifold (𝓡 2) ∞ S] in
theorem product_snd (b : S) (hx : x ∈ (productChart b).target) (s : ℝ) :
    setTime s x ∈ (productChart b).target ∧
      (productChart b).symm (setTime s x) = (s,((productChart b).symm x).2) := by
  have hm := (productChart b).map_target hx
  have hh : (s,((productChart b).symm x).2) ∈ (productChart b).source := by
    rw [productChart_source] at hm ⊢
    exact ⟨trivial,hm.2⟩
  have he := product_swap s ((productChart b).symm x) b
  rw [(productChart b).right_inv hx] at he
  rw [← he]
  exact ⟨(productChart b).map_source hh,(productChart b).left_inv hh⟩

variable (B : FoldBox D g r C)
include B

theorem chart_cover (hp : p ∈ C.target) :
    p ∈ (B.localChart (C.symm p).2).chart.source := by
  refine ⟨hp,?_⟩
  change C.symm p ∈ (productChart (C.symm p).2).source
  rw [productChart_source]
  exact ⟨trivial,mem_chart_source _ _⟩

theorem chart_value (b : S) (hp : p ∈ (B.localChart b).chart.source) :
    (B.localChart b).chart p 0 = g p := by
  have hh := B.chart_time b ((B.localChart b).chart.map_source hp)
  rwa [(B.localChart b).chart.left_inv hp,eq_comm] at hh

theorem target_setTime (b : S) (hx : x ∈ (B.localChart b).chart.target)
    (hs : s ∈ Ioo (-r) r) : setTime s x ∈ (B.localChart b).chart.target := by
  obtain ⟨hp,he⟩ := product_snd b hx.1 s
  refine ⟨hp,?_⟩
  change (productChart b).symm (setTime s x) ∈ C.source
  rw [he,B.mem_source]
  exact hs

theorem target_retime (H : FoldProfile r a f) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) : retime f x ∈ (B.localChart b).chart.target :=
  B.target_setTime b hx (H.maps (B.chart_range b hx))

theorem inverse_setTime (b : S) (hx : x ∈ (B.localChart b).chart.target) (s : ℝ) :
    (B.localChart b).chart.symm (setTime s x) = C (s,((productChart b).symm x).2) := by
  change C ((productChart b).symm (setTime s x)) = _
  rw [(product_snd b hx.1 s).2]

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
