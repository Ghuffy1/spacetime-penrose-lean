import JSPPenrose.VelocityInverse

/-! Gluing local scalar velocities by uniqueness on overlaps. -/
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

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

omit [T2Space X]

/-- Simultaneous differentiability of all spatial derivatives on a neighborhood.
The velocity need only be specified locally. -/
def Admits (x : X) (F : ℝ → X → ℝ) :=
  ∃ a : X → ℝ, ∀ᶠ y in 𝓝 x, ∀ n, Level y n F a

lemma Jet.admits (h : Jet F a) (x : X) : Admits x F :=
  ⟨a,Eventually.of_forall h⟩

lemma Admits.const (x : X) (r : ℝ) : Admits x (fun _ _ => r) :=
  (Jet.const r).admits x

lemma Admits.mul (h : Admits x F) (k : Admits x G) :
    Admits x (fun t y => F t y * G t y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨_,(ha.and hb).mono fun _ h n => (h.1 n).mul (h.2 n)⟩

lemma Admits.add (h : Admits x F) (k : Admits x G) :
    Admits x (fun t y => F t y + G t y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,(ha.and hb).mono fun _ h n => (h.1 n).add (h.2 n)⟩

lemma Admits.sub (h : Admits x F) (k : Admits x G) :
    Admits x (fun t y => F t y - G t y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a-b,(ha.and hb).mono fun _ h n => (h.1 n).sub (h.2 n)⟩

lemma Admits.inv (h : Admits x F) (hn : ∀ᶠ y in 𝓝 x, ∀ t, F t y ≠ 0) :
    Admits x (fun t y => (F t y)⁻¹) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨_,(ha.and (eventually_eventually_nhds.mpr hn)).mono fun _ h n => (h.1 n).inv h.2⟩

lemma Admits.diff (h : Admits x F) (hv : Regular V) :
    Admits x (family V F) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨along V a,ha.mono fun _ h n => (h (n+1)).step hv⟩

lemma Admits.local_eq (h : Admits x F) (he : ∀ᶠ y in 𝓝 x, ∀ t, F t y = G t y) :
    Admits x G := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(ha.and (eventually_eventually_nhds.mpr he)).mono fun _ h n =>
    (h.1 n).local_eq h.2 EventuallyEq.rfl⟩

lemma Admits.close (h : Admits x F) (ha : ∀ᶠ y in 𝓝 x, Change F y (a y)) (n : ℕ) :
    Level x n F a := by
  obtain ⟨b,hb⟩ := h
  apply (hb.self_of_nhds n).local_eq (Eventually.of_forall fun _ _ => rfl)
  filter_upwards [ha,hb] with y k l using (l 0).base.derivative.unique k

lemma of_local (h : ∀ y, Admits y F) (ha : ∀ y, Change F y (a y)) :
    Jet F a := fun x => (h x).close (Eventually.of_forall ha)

lemma glue (h : ∀ y, Admits y F) : ∃ a, Jet F a := by
  have hh := h
  choose a ha using hh
  refine ⟨fun y => a y y, of_local h ?_⟩
  intro y
  exact ((ha y).self_of_nhds 0).base.derivative

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
