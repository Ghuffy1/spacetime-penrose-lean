import JSPPenrose.VariationLocalization

/-! Interior moments of the weighted positive functional on active dominant energy rays. -/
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

structure Ray (d : SmoothInitialData X) where
  base : X
  v : SpatialTangent base
  unit : d.metric.inner base v v ≤ 1
  active : d.intrinsicEnergyDensity base + d.momentumCovector base v = 0

abbrev Slots (d : SmoothInitialData X) := Option (Ray d)

def test (w a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ)
    (f : X → ℝ) : Slots d → ℝ
  | none => 0
  | some y => f y.base * (a y.base + p y.base y.v) / w y.base

def smoothCovector (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) :=
  ∀ V : SpatialVectorField X, Regular V → C∞ (fun x => p x (V x))

structure Interior (w : X → ℝ) (M : Separation.State (Slots d)) (R : Potentials d) : Prop where
  weight : ∀ x, 0 < w x
  law : ∀ (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ),
    C∞ a → smoothCovector p → ∀ f, InteriorTest f →
    Bdd (test (d := d) w a p f) ∧
    M.L (test w a p f) = ∫ x, f x * (R.u x * a x + p x (R.Y x)) ∂d.volume

variable {M : Separation.State (Slots d)}
namespace Interior
variable (H : Interior w M R)
include H

lemma inequality {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
    (ha : C∞ a) (hp : smoothCovector p)
    (h : ∀ y : Ray d, 0 ≤ a y.base + p y.base y.v) (x : X) :
    0 ≤ R.u x * a x + p x (R.Y x) := by
  apply test_nonnegative d ((R.lapse.mul ha).add (hp R.Y R.shift)).continuous _ x
  intro f hf hn
  obtain ⟨hb,he⟩ := H.law _ _ ha hp f hf
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [← he]
  apply M.positive _ hb
  intro y
  cases y with
  | none => exact le_rfl
  | some z => exact div_nonneg (mul_nonneg (hn _) (h z)) (H.weight _).le

lemma lapse (x : X) : 0 ≤ R.u x := by
  have hh : smoothCovector (fun x : X => (0 : SpatialTangent x →L[ℝ] ℝ)) := by
    intro V _
    simp only [zero_apply]
    exact contMDiff_const
  simpa using H.inequality (a := fun _ => 1) contMDiff_const hh (by simp) x

lemma saturated (x : X) :
    R.u x * d.intrinsicEnergyDensity x + d.momentumCovector x (R.Y x) = 0 := by
  have hp : smoothCovector d.momentumCovector :=
    fun _ h y => d.momentumCovector_smoothAt (h y)
  have ha := d.intrinsicEnergyDensity_smooth
  apply test_zero d ((R.lapse.mul ha).add (hp R.Y R.shift)).continuous _ x
  intro f hf
  have hz : test (d := d) w d.intrinsicEnergyDensity d.momentumCovector f = 0 := by
    funext y
    cases y with
    | none => rfl
    | some z => rw [test,z.active,mul_zero,zero_div]; rfl
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [← (H.law _ _ ha hp f hf).2,hz,map_zero]

end Interior
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
