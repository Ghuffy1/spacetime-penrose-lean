import JSPPenrose.MomentLocalBound

/-! Passing from local interior tests to general compact tests by a finite smooth cutoff decomposition. -/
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

theorem localize {L : (X → ℝ) → Prop}
    (hz : L 0)
    (hadd : ∀ f g, InteriorTest f → InteriorTest g → L f → L g → L (f + g))
    (h : ∀ x, ∃ s ∈ 𝓝 x, ∀ f, InteriorTest f → tsupport f ⊆ s → L f)
    (hf : InteriorTest f) : L f := by
  classical
  choose s hs he using h
  have hb (x : X) : ∃ b : X → ℝ, C∞ b ∧ tsupport b ⊆ s x ∧ b =ᶠ[𝓝 x] (fun _ => 1) := by
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) x).mem_iff.mp (hs x)
    exact ⟨b,b.contMDiff,hb,b.eventuallyEq_one⟩
  choose b hr ht ho using hb
  let U := fun x => interior {y | b x y = 1}
  have hu : tsupport f ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (ho x)⟩
  obtain ⟨A,hA⟩ := hf.2.1.isCompact.elim_finite_subcover U (fun _ => isOpen_interior) hu
  clear hu
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have h0 : f = 0 := by
      funext y
      exact image_eq_zero_of_notMem_tsupport fun hy => by simpa using hA hy
    rwa [h0]
  | @insert x A _ ih =>
    have h₁ := Window.multiply_test hf (hr x)
    have h₂ := Window.multiply_test hf ((contMDiff_const (c := (1:ℝ))).sub (hr x))
    have hp : L (fun y => f y * b x y) := by
      apply he x _ h₁.1
      apply Subset.trans _ (ht x)
      apply closure_mono
      intro y hy hn
      exact hy (by simp [show b x y = 0 from hn])
    have hq : L (fun y => f y * (1 - b x y)) := by
      apply ih h₂.1
      intro y hy
      have hn : y ∉ U x := by
        intro hu
        obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy _ (isOpen_interior.mem_nhds hu)
        exact hz' (by simp [show b x z = 1 from interior_subset hz])
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hA (h₂.2 hy))
      obtain ⟨hza,hzy⟩ := mem_iUnion.mp hz
      rcases Finset.mem_insert.mp hza with rfl | hm
      · exact False.elim (hn hzy)
      exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hm,hzy⟩⟩
    have hi := hadd _ _ h₁.1 h₂.1 hp hq
    exact (show ((fun y => f y * b x y) + (fun y => f y * (1 - b x y))) = f from
      funext fun y => by simp only [Pi.add_apply];ring) ▸ hi

end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
