import JSPPenrose.MomentWindow

/-! A global smooth field for each chart direction and a scalar coordinate with compact support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ


def basis : J → E := EuclideanSpace.basisFun J ℝ
def coord (i : J) : E →L[ℝ] ℝ := EuclideanSpace.proj i

lemma decompose (v : E) : ∑ i, coord i v • basis i = v := by
  simpa only [EuclideanSpace.basisFun_repr] using! (EuclideanSpace.basisFun J ℝ).sum_repr v

namespace Window
variable (P : Window o)

def field (P : Window o) (i : J) : SpatialVectorField X := P.χ • axes C (basis i)
def slot (P : Window o) (i : J) : X → ℝ := P.cut (coord i)

lemma field_reg (i : J) : Regular (P.field i) := by
  intro y
  by_cases hy : y ∈ tsupport P.χ
  · exact (P.reg y).smul_section ((Chart.coord (P.inside hy)).axes_reg _)
  apply (contMDiffAt_zeroSection ℝ (SpatialTangent : X → Type _) (x := y)).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport P.χ).isOpen_compl.mem_nhds hy] with z hz
  simp [zeroSection,field,image_eq_zero_of_notMem_tsupport hz]

lemma slot_reg (i : J) : C∞ (P.slot i) := P.cut_reg (coord i).contDiff

def Flat (P : Window o) (x : X) := x ∈ (C).source ∧ P.χ =ᶠ[𝓝 x] (fun _ => 1)

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma near : ∀ᶠ y in 𝓝 o, P.Flat y :=
  Eventually.and (extChartAt_source_mem_nhds (I := 𝓡∂ 3) o)
    (eventually_eventually_nhds.mpr P.one)

variable {P}

lemma Flat.deriv (h : P.Flat x) (hu : ContDiff ℝ ∞ u) (v : SpatialTangent x) :
    δ (P.cut u) x v = D u (C x) (Patch.diff C x v) := by
  have he : P.cut u =ᶠ[𝓝 x] u ∘ (C) := by
    filter_upwards [h.2] with y hy
    simp only [cut,hy,one_mul,Function.comp_apply]
  rw [mvfderiv_eq_of_eventuallyEq he,mvfderiv_comp_apply x
    (hu.differentiable (by simp) _).mdifferentiableAt
    ((Chart.coord h.1).reg.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
  rfl

lemma Flat.axis (h : P.Flat x) (i : J) :
    Patch.diff C x (P.field i x) = basis i := by
  change Patch.diff C x (P.χ x • axes C (basis i) x) = _
  rw [h.2.self_of_nhds,one_smul,(Chart.coord h.1).axes_right]

lemma Flat.coord (h : P.Flat x) (i : J) (v : SpatialTangent x) :
    δ (P.slot i) x v = Local.coord i (Patch.diff C x v) := by
  rw [slot,h.deriv (Local.coord i).contDiff,(Local.coord i).fderiv]

lemma Flat.frame (h : P.Flat x) (v : SpatialTangent x) :
    ∑ i, δ (P.slot i) x v • P.field i x = v := by
  apply (Chart.coord h.1).invertible.injective
  simp only [map_sum,map_smul,h.axis,h.coord]
  exact decompose _

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
