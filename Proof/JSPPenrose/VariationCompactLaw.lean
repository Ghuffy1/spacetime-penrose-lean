import JSPPenrose.VariationRay

/-! Representation of compact interior constraint variations, including derivatives of the cutoff. -/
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

variable {M : Separation.State (Slots d)} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}

def sample (d : SmoothInitialData X) (w a : X → ℝ)
    (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) := test (d := d) w a p (fun _ => 1)

def pairing (R : Potentials d) (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) :=
  fun x => R.u x * a x + p x (R.Y x)

omit [T2Space X] in
lemma continuous_pairing (R : Potentials d) (ha : C∞ a) (hp : smoothCovector p) :
    Continuous (pairing R a p) :=
  ((R.lapse.mul ha).add (hp R.Y R.shift)).continuous

structure OnCompact (K : Set X) (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) : Prop where
  compact : IsCompact K
  inside : K ⊆ (𝓡∂ 3).interior X
  time : C∞ a
  spatial : smoothCovector p
  vanishes : ∀ x ∉ K, a x = 0 ∧ p x = 0

theorem Interior.compact (H : Interior w M R) (e : AsymptoticEnd X)
    {K : Set X} (h : OnCompact K a p) :
    Bdd (sample d w a p) ∧ Integrable (pairing R a p) d.volume ∧
      M.L (sample d w a p) = ∫ x, pairing R a p x ∂d.volume := by
  obtain ⟨η,hr,hc,hi,he⟩ := Twist.interior_support e h.compact h.inside
  have ht : InteriorTest η := ⟨hr,hc,hi⟩
  have hv (x : X) (c : ℝ) (v : SpatialTangent x) :
      η x * (c * a x + p x v) = c * a x + p x v := by
    by_cases hx : x ∈ K
    · rw [he x hx,one_mul]
    simp [(h.vanishes x hx).1,(h.vanishes x hx).2]
  have hm : test (d := d) w a p η = sample d w a p := by
    funext z
    cases z with
    | none => rfl
    | some y =>
      simp only [sample,test,one_mul]
      simpa only [one_mul] using congrArg (fun t : ℝ => t / w y.base) (hv y.base 1 y.v)
  have hh : (fun x => η x * pairing R a p x) = pairing R a p :=
    funext fun x => hv x (R.u x) (R.Y x)
  have hk := local_integrable d ht (continuous_pairing R h.time h.spatial)
  obtain ⟨hb,hv⟩ := H.law _ _ h.time h.spatial _ ht
  change M.L _ = ∫ x, η x * pairing R a p x ∂d.volume at hv
  rw [hm] at hb hv
  rw [hh] at hk hv
  exact ⟨hb,hk,hv⟩

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
