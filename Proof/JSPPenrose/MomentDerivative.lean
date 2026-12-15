import JSPPenrose.MomentFrame
import JSPPenrose.MomentGerm

/-! Exact commutation of chart differentiation and localized tests inside sufficiently small windows. -/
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


def dir (V : SpatialVectorField X) (f : X → ℝ) (x : X) := δ f x (V x)

lemma dir_reg (hv : Regular V) (hf : C∞ f) : C∞ (dir V f) :=
  fun x => (hf x).mvfderiv (hv x) (by simp)

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma dir_zero (hx : x ∉ tsupport f) (V : SpatialVectorField X) : dir V f x = 0 := by
  have h : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [dir,mvfderiv_eq_of_eventuallyEq h,mvfderiv_const]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma dir_supp (V : SpatialVectorField X) (f : X → ℝ) :
    tsupport (dir V f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (dir_zero hn _)

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma dir_product (V : SpatialVectorField X) (hf : C∞ f) (hg : C∞ g) (y : X) :
    dir V (fun x => f x * g x) y = dir V f y * g y + f y * dir V g y := by
  change δ (f*g) y (V y) = _
  rw [mvfderiv_mul ((hf y).mdifferentiableAt (by simp)) ((hg y).mdifferentiableAt (by simp))]
  simp [dir,mul_comm,add_comm]

namespace Window
variable (P : Window o)

lemma dir_cut :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u, JetRegularity.Test (ball (C o) r ∩ Ω) u → ∀ i,
      dir (P.field i) (P.cut u) = P.cut (JetRegularity.diff (basis i) u) := by
  filter_upwards [P.restrict_to_cut P.near] with r hr
  intro u hu i
  funext x
  by_cases h : x ∈ tsupport P.χ
  · by_cases ht : C x ∈ tsupport u
    · have hx := hr x h (hu.supp ht).1
      rw [dir,hx.deriv hu.reg,hx.axis,cut,hx.2.self_of_nhds,one_mul]
      rfl
    rw [dir_zero (fun h' => ht (P.cut_support u h').2)]
    have hn : C x ∉ tsupport (JetRegularity.diff (basis i) u) :=
      fun hx => ht (tsupport_fderiv_apply_subset ℝ (basis i) hx)
    rw [cut,image_eq_zero_of_notMem_tsupport hn,mul_zero]
  rw [dir_zero (fun h' => h (P.cut_support u h').1),cut,
    image_eq_zero_of_notMem_tsupport h,zero_mul]

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
