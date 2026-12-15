import JSPPenrose.MomentLocalLaw

/-! Uniqueness of every local representative on overlaps, including points on the boundary. -/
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

namespace Local
open ContinuousLinearMap
variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
    {s t : Set X} {Q : Potentials d}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000


lemma Law.pairing_eq (H : Law M w R s) (G : Law M w Q t) (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 x)
    (ha : C∞ a) (hp : smoothCovector p) :
    pairing R a p x = pairing Q a p x := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) x).mem_iff.mp
    (inter_mem hs ht)
  have hr := continuous_pairing R ha hp
  have hq := continuous_pairing Q ha hp
  have he (f : X → ℝ) (hf : InteriorTest f) :
      (∫ y, f y * (b y * (pairing R a p y - pairing Q a p y)) ∂d.volume) = 0 := by
    have hk := (Window.multiply_test hf b.contMDiff).1
    have hx : tsupport (fun y => f y * b y) ⊆ tsupport b := by
      apply closure_mono
      intro y hy hn
      exact hy (by simp [show b y = 0 from hn])
    have h₁ := (H _ _ ha hp _ hk (fun _ hy => (hb (hx hy)).1)).2
    have h₂ := (G _ _ ha hp _ hk (fun _ hy => (hb (hx hy)).2)).2
    simp only [← mul_assoc,mul_sub]
    rw [integral_sub (local_integrable d hk hr) (local_integrable d hk hq)]
    exact sub_eq_zero.mpr (h₁.symm.trans h₂)
  have hz := test_zero d (b.contMDiff.continuous.mul (hr.sub hq)) he x
  change b x * (_ - _) = 0 at hz
  rw [b.eq_one,one_mul] at hz
  exact sub_eq_zero.mp hz

theorem Law.unique (H : Law M w R s) (G : Law M w Q t) (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 x) :
    R.u x = Q.u x ∧ R.Y x = Q.Y x := by
  constructor
  · have hp : smoothCovector (X := X) 0 := fun _ _ => by
      simp only [Pi.zero_apply,zero_apply]
      exact contMDiff_const
    simpa [pairing] using H.pairing_eq G hs ht (contMDiff_const (c := (1:ℝ))) hp
  obtain ⟨V,hV,hx⟩ := through_vector (R.Y x - Q.Y x)
  have hp : smoothCovector (fun y => d.metric.inner y (V y)) :=
    fun _ h => pair_reg d hV h
  have he := H.pairing_eq G hs ht (contMDiff_const (c := (0:ℝ))) hp
  simp only [pairing,mul_zero,zero_add,hx] at he
  by_contra hn
  exact (d.metric.pos _ _ (sub_ne_zero.mpr hn)).ne' (by rw [map_sub,he,sub_self])

end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
