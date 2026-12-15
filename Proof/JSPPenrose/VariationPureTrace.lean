import JSPPenrose.VariationFullPair

/-! The boundary flux of the pure trace curvature variation p equal to half a scalar times the metric. -/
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


def pureTime (d : SmoothInitialData X) (f : X → ℝ) (x : X) := f x * tau d x

def pureSpace (f : X → ℝ) (x : X) := -δ f x

def pureSample (d : SmoothInitialData X) (w f : X → ℝ) :=
  sample d w (pureTime d f) (pureSpace f)

omit [T2Space X] in
lemma pure_zero (d : SmoothInitialData X) (w : X → ℝ) (z : Ray d) (hx : z.base ∉ tsupport f) :
    pureSample d w f (some z) = 0 := by
  obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) hx
  simp only [pureSample,sample,test,pureTime,pureSpace,neg_apply,← d.gradient_pairing f,
    hz,hg,map_zero,zero_apply,zero_mul,neg_zero,add_zero,mul_zero,zero_div]

omit [T2Space X] in
lemma pure_identity (H : Adjoint R) (hf : C∞ f) :
    d.vectorDivergence (f • R.Y) = -pairing R (pureTime d f) (pureSpace f) := by
  funext x
  rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
    ((R.shift x).mdifferentiableAt (by simp)),H.toMomentumTest.div_shift,
    Pi.neg_apply,pairing,pureTime,pureSpace,neg_apply]
  ring

theorem FullPair.pure (J : FullPair M R w) (e : AsymptoticEnd X) (A : Adjoint R)
    (hs : C∞ f) (hk : HasCompactSupport f) (hb : Bdd (pureSample d w f)) :
    M.L (pureSample d w f) =
      ∫ x in (𝓡∂ 3).boundary X, d.boundaryNormalPairing (f • R.Y) x ∂d.surfaceAreaMeasure := by
  have ht : C∞ (pureTime d f) := hs.mul
    (fun x => d.intrinsicTrace_smoothAt (d.tensor_smooth.contMDiffAt (x := x)))
  have hp : smoothCovector (pureSpace f) :=
    fun _ hv x => ((hs x).mvfderiv (hv x) (by simp)).neg
  have hx : SmallEnd (pureSample d w f) := smallEnd_of_compact hk (pure_zero d w)
  have hr : Regular (f • R.Y) := fun x => (hs x).smul_section (R.shift x)
  have hz (x : X) (h : x ∉ tsupport f) : (f • R.Y) x = 0 := by
    change f x • R.Y x = 0
    rw [(test_vanishes (d := d) h).1,zero_smul]
  obtain ⟨hi,he⟩ := compact_flux d e hr hk hz
  rw [pure_identity A hs,integrable_neg_iff] at hi
  rw [pure_identity A hs,Pi.neg_def,integral_neg,neg_inj] at he
  exact (J.law _ _ ht hp hb hx hi).trans he

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
