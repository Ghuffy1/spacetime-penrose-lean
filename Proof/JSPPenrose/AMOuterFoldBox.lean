import JSPPenrose.AMOuterOrthogonalCollar
import JSPPenrose.NormalCollarChart
import JSPPenrose.BrayHalfFoldAtlas

/-! Orthogonal time coordinates and smooth profiles used to modify a narrow collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter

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

structure FoldBox (D : SmoothInitialData M) (g : M → ℝ) (r : ℝ)
    (C : OpenPartialHomeomorph (ℝ × S) M) : Prop where
  radius : 0 < r
  source : C.source = Ioo (-r) r ×ˢ univ
  covers : {x | g x = 0} ⊆ C.target
  forward : ContMDiffOn P₃ I₃ ∞ C C.source
  backward : ContMDiffOn I₃ P₃ ∞ C.symm C.target
  time : ∀ t ∈ Ioo (-r) r, ∀ z : S, g (C (t,z)) = t
  velocity : ∀ t ∈ Ioo (-r) r, ∀ z : S, HasMFDerivAt I₁ I₃ (fun s => C (s,z)) t
    ((1:ℝ →L[ℝ] ℝ).smulRight (normalizedGradient D g (C (t,z))))

structure FoldProfile (r a : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < a
  small : a < r
  smooth : ContDiff ℝ ∞ f
  even : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t
  tail : ∀ t, a ≤ |t| → f t = t
  maps : MapsTo f (Ioo (-r) r) (Ioo (-r) r)

namespace FoldBox

variable (B : FoldBox D g r C)

abbrev localChart (b : S) := NormalCollarChart.chart C B.forward B.backward b

def shift (a : ℝ) (x : V) := x + a • e₀
def setTime (s : ℝ) (x : V) := shift (s-x 0) x
def retime (f : ℝ → ℝ) (x : V) := setTime (f (x 0)) x

omit [IsManifold (𝓡 2) ∞ S] in
theorem product_swap (s : ℝ) (z : ℝ × S) (b : S) :
    productChart b (s,z.2) = setTime s (productChart b z) := by
  obtain ⟨t,z⟩ := z
  rw [productChart_apply,productChart_apply]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [shift,setTime,CollarCoordinates.leafInclusion,BoundaryModel.inclusion,
      BoundaryModel.split,BoundaryModel.splitLinearEquiv,spatialDirection]

include B
theorem mem_source (q : ℝ × S) : q ∈ C.source ↔ q.1 ∈ Ioo (-r) r := by
  rw [B.source]
  exact and_iff_left (mem_univ _)

theorem time_range (hp : p ∈ C.target) : (C.symm p).1 ∈ Ioo (-r) r :=
  (B.mem_source _).mp (C.map_target hp)

theorem time_eq (hp : p ∈ C.target) : g p = (C.symm p).1 := by
  have h := B.time _ (B.time_range hp) (C.symm p).2
  rwa [Prod.mk.eta,C.right_inv hp] at h

theorem chart_time (b : S) (hx : x ∈ (B.localChart b).chart.target) :
    g ((B.localChart b).chart.symm x) = x 0 := by
  rw [B.time_eq ((B.localChart b).chart.map_target hx).1]
  exact NormalCollarChart.chart_time C B.forward B.backward b hx

theorem chart_range (b : S) (hx : x ∈ (B.localChart b).chart.target) :
    x 0 ∈ Ioo (-r) r := by
  rw [← productChart_symm_time b]
  exact (B.mem_source _).mp hx.2

end FoldBox

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
