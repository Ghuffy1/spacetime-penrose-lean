import JSPPenrose.MixedDirection
import JSPPenrose.MixedBounded
import JSPPenrose.PolynomialCompact

/-! All compact interior directions occur with their prescribed area functional. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

variable (B : Bulk e d P.forcing) (F : ScalarPart P u)
open Asymptotics AsymptoticEnd

open SchwarzschildGraph
variable {I : Type*} (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
  (β : Boost) (J₀ : Operator X →ₗ[ℝ] I → ℝ) (m : ℝ)

variable [TopologicalSpace I] [CompactSpace I] [CompactSpace (BoundaryPoint X)] {t : I}

open Dust

lemma support (h : CompactTest d A L V₁) :
    ∀ᶠ y in cocompact X, A y = 0 ∧ L y = 0 ∧ V₁ y = 0 := by
  obtain ⟨K,hK,_,hk⟩ := h.support
  filter_upwards [hK.compl_mem_cocompact] with y hy
  exact hk _ hy

lemma fixed (h : CompactTest d A L V₁) (z : BoundaryPoint X) :
    ∀ᶠ y in 𝓝 z.val, A y = 0 ∧ L y = 0 := by
  obtain ⟨K,hK,hi,hk⟩ := h.support
  have hn : z.val ∉ K := fun hz =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi hz) z.property
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact ⟨(hk _ hy).1,(hk _ hy).2.1⟩

def compact (hd : e.HasRequiredDecay d) (k : CompactTest d A L V₁)
    (r : Matches d w A L V₁ φ) : Bulk e d w where
  metric := A
  tensor := L
  field := V₁
  height := 0
  impulse := 0
  slot := φ
  good := of_compact k
  smooth := contMDiff_const
  relates := r.2
  limit := r.1
  fixed z := (fixed k z).mono fun _ h => h.1
  face z := by rw [(fixed k z).self_of_nhds.2,Pi.zero_apply,neg_zero,zero_smul]
  vanishes := (support k).mono fun _ h => h.1
  polar := Polar.of_zero hd ((support k).mono fun _ h => h.2.1)

theorem interior (P : Potential e d) (u : X → ℝ)
    (hd : e.HasRequiredDecay d) (he : d.SatisfiesDominantEnergyCondition)
    (h : RegularArea J₀) :
    InteriorDirections (space P u σ β J₀ m) (2 * kappa m) P.forcing J₀ := by
  intro A L T k
  obtain ⟨a,r,_⟩ := Polynomial.sensitivity k he P.forcing_pos
  have ha := small_response (of_compact k) r (support k)
  have hb := bounded_response (of_compact k) r P.forcing_smooth P.forcing_pos ha
  refine ⟨h _ k.metric,a,r,?_⟩
  have hz : Face.signed σ 0 = 0 := by funext y; simp [Face.signed]
  simpa only [compact,hz,smul_zero,inner_zero_right] using
    only_bulk (P:=P) (compact hd k r) σ β J₀ m h hb u

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
