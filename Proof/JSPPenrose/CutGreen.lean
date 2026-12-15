import JSPPenrose.CutTaper
import JSPPenrose.EnclosureGreenFormula
import JSPPenrose.CompactScalarGreen

/-! The Green identities measure area with a unit defining function and record the original boundary term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


def wallFlux (D : SmoothInitialData X) (g : X → ℝ) :=
  ∫ x in (𝓡∂ 3).boundary X, D.originalBoundaryOutwardFluxDensity g x ∂D.surfaceAreaMeasure

def readFlux (D : SmoothInitialData X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e)
    (g : X → ℝ) :=
  ∫ x in C.carrier, ∂₃ g x (D.surfaceNormalExtension C (R.outwardNormal D) x)
    ∂D.surfaceAreaMeasure

lemma readFlux_eq (D : SmoothInitialData X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e)
    (hg : C∞ g) :
    readFlux D R g = (∫ x in R.region, D.laplacian g x ∂D.volume) - wallFlux D g := by
  rw [R.integral_laplacian_eq_boundaryFlux D g hg,wallFlux,add_sub_cancel_right]
  rfl

lemma Strip.read (h : Strip d R g U K r) : readFlux d R g = C.realArea d := by
  have ha : C.realArea d = d.surfaceAreaMeasure.real C.carrier :=
    congrArg ENNReal.toReal (C.area_eq d)
  rw [ha,readFlux]
  have hc : (∫ _ in C.carrier, (1:ℝ) ∂d.surfaceAreaMeasure) =
      d.surfaceAreaMeasure.real C.carrier := by simp
  rw [← hc]
  refine setIntegral_congr_fun C.isClosed.measurableSet ?_
  intro x hx
  dsimp only
  rw [SmoothInitialData.surfaceNormalExtension,dite_eq_left hx,← d.gradient_pairing]
  have hn : d.gradient g x = (R.outwardNormal d).value ⟨x,hx⟩ := h.normal ⟨x,hx⟩
  rw [hn]
  exact ((R.outwardNormal d).isUnitNormal ⟨x,hx⟩).1

lemma Admissible.green (e : AsymptoticEnd X) (D : SmoothInitialData X)
    (hf : Admissible f) (hg : C∞ g) :
    (∫ x, D.scalarGreenIntegrand g f x ∂D.volume) = wallFlux D g := by
  rw [(D.integral_scalarGreenIntegrand_compact_test e g f hg hf.unit.1 hf.compact).2.2,wallFlux]
  apply setIntegral_congr_fun D.compact_boundary.isClosed.measurableSet
  intro x hx
  dsimp only
  rw [(hf.face x hx).eq_of_nhds,one_mul]

omit [T2Space X] in
lemma lap_cont (D : SmoothInitialData X) (hg : C∞ g) :
    Continuous (D.laplacian g) :=
  continuous_iff_continuousAt.mpr fun x => (D.laplacian_smoothAt (hg x)).continuousAt


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
