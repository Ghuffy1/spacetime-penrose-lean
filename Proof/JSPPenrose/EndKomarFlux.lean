import JSPPenrose.EndPhysicalFlux

/-! The compact Green test of the stationary electric field is normalized by the physical horizon area. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

variable [T2Space X] [T2Space T] [CompactSpace T]
    {a b : T → ℝ} {Z : SurfaceVectorField T}
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a Z b)

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩


variable (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * m^2)
include H L cover hm hu h area

theorem komar (e : AsymptoticEnd X) {c : ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f) (hb : ∀ x ∈ (𝓡∂ 3).boundary X, f x = c) :
    Integrable (fun x => δ f x (electric R x)) d.volume ∧
    (∫ x, δ f x (electric R x) ∂d.volume) = -(4 * Real.pi * m) * c := by
  have hs : Regular (f • electric R) := fun x =>
    (hf x).smul_section (electric_reg R x)
  have hk : IsCompact (closure {x | (f • electric R) x ≠ 0}) := by
    refine hc.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx hz
    exact hx (show f x • electric R x = 0 by rw [hz,zero_smul])
  have he : d.vectorGreenIntegrand (f • electric R) (fun _ => 1) =
      fun x => δ f x (electric R x) := by
    funext x
    simp only [vectorGreenIntegrand,mvfderiv_const,zero_apply,one_mul,zero_add]
    rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
      ((electric_reg R x).mdifferentiableAt (by simp)),H.balance,mul_zero,zero_add]
  obtain ⟨hi,_,ht⟩ := d.integral_vectorGreenIntegrand_eq_boundary e _ (fun _ => 1) hs hk
    contMDiff_const
  rw [he] at hi ht
  refine ⟨hi,ht.trans ?_⟩
  have hq : ∀ x ∈ (𝓡∂ 3).boundary X,
      (1:ℝ) * d.boundaryNormalPairing (f • electric R) x = c * kappa m := by
    intro x hx
    rw [← electric_boundary H L cover hm hu h hx,one_mul,boundaryNormalPairing,
      boundaryNormalPairing,dite_eq_left hx,dite_eq_left hx]
    change d.metric.inner x (f x • electric R x) _ = _
    rw [map_smul,smul_apply,smul_eq_mul,hb x hx]
  rw [setIntegral_congr_fun (show MeasurableSet ((𝓡∂ 3).boundary X) from
    ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).measurableSet)
      (show EqOn _ (fun _ => c * kappa m) _ from hq),
    setIntegral_const,smul_eq_mul,area,kappa]
  field_simp
  ring

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
