import JSPPenrose.VariationMasked
import JSPPenrose.BoundaryNeumannLift
import JSPPenrose.ScalarProductRules

/-! A compact conformal test with zero first jet on the entire horizon and strictly positive Laplacian there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


structure ZeroJet (d : SmoothInitialData X) (f : X → ℝ) : Prop where
  smooth : C∞ f
  compact : HasCompactSupport f
  boundary : ∀ x ∈ (𝓡∂ 3).boundary X, f x = 0 ∧ d.gradient f x = 0

lemma square_exists (d : SmoothInitialData X) (e : AsymptoticEnd X) :
    ∃ f : X → ℝ, ZeroJet d f ∧ ∀ x ∈ (𝓡∂ 3).boundary X, 2 ≤ d.laplacian f x := by
  obtain ⟨t,hs,hc,_,hz,hn⟩ := d.exists_compact_normalized_boundary_function e
  have hk : HasCompactSupport (fun x => t x ^ 2) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    refine closure_mono ?_
    intro y hy he
    exact hy (show t y ^ 2 = 0 by rw [show t y = 0 from he];norm_num)
  refine ⟨fun x => t x ^ 2,⟨hs.pow 2,hk,?_⟩,?_⟩
  · intro x hx
    have ht : t x = 0 := hz ⟨x,hx⟩
    rw [d.gradient_square t x ((hs x).mdifferentiableAt (by simp)),ht,mul_zero,zero_smul]
    norm_num
  intro x hx
  let p : BoundaryPoint X := ⟨x,hx⟩
  let N : SpatialTangent x := d.boundaryUnitNormal.value p
  have he : d.metric.inner x (d.gradient t x) (N) = 1 :=
    (d.gradient_pairing _ _ _).trans (hn p)
  have hu : d.metric.inner x (N) (N) = 1 :=
    (d.boundaryUnitNormal.isUnitNormal p).1
  have hh := d.metric_nonneg x (d.gradient t x - N)
  simp only [map_sub,sub_apply,d.metric.symm x (N)
    (d.gradient t x),hu,he] at hh
  rw [d.laplacian_square_of_zero t hs x (hz p),d.tangentNorm_sq]
  linarith only [hh]

omit [T2Space X] in
lemma ray_upper (y : Ray d) (Z : SpatialVectorField X) :
    d.metric.inner y.base (Z y.base) y.v ≤ (pair d Z Z y.base + 1) / 2 := by
  have hh := d.metric_nonneg y.base (Z y.base - y.v)
  simp only [map_sub,sub_apply,d.metric.symm y.base y.v (Z y.base)] at hh
  rw [pair]
  linarith only [hh,y.unit]

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
