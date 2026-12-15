import JSPPenrose.CutSelected
import JSPPenrose.RestDefiningFunction

/-! The zero-volume record and smooth unit cutoffs near the physical wall. -/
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


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

open SmoothInitialData

structure AtWall (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W) : Prop where
  empty : d.volume (region hb t) = 0
  minimal : d.minimumSmoothEnclosingArea = d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X)

omit [ConnectedSpace X] in
theorem collar_test (e : AsymptoticEnd X) (h : BoundaryHeight d g) (hc : IsCompact K)
    (hr : ∀ y ∈ K, ∂₃ g y ≠ 0) :
    ∃ f : X → ℝ, SmoothUnit f ∧ HasCompactSupport f ∧
      (∀ y ∈ tsupport f, ∂₃ g y ≠ 0) ∧ ∀ y ∈ K ∪ ((𝓡∂ 3).boundary X), f y = 1 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let V := {y | 0 < speed d g y}
  have ho : IsOpen V := isOpen_lt continuous_const (speed_cont d h.smooth)
  have hi : K ∪ ((𝓡∂ 3).boundary X) ⊆ V := by
    rintro y (hy | hy)
    · exact d.gradient_norm_pos (hr y hy)
    exact d.gradient_norm_pos (h.regular ⟨y,hy⟩)
  have hK := hc.union d.compact_boundary
  obtain ⟨S,hS,hs,hv⟩ := exists_compact_between hK ho hi
  obtain ⟨f,hf,hz,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hK.isClosed hs (n := (⊤ : ℕ∞))
  have ht : tsupport f ⊆ S := closure_minimal (fun y hy => by_contra fun h => hy (hz y h)) hS.isClosed
  refine ⟨f,⟨f.property,hb⟩,hS.of_isClosed_subset (isClosed_tsupport _) ht,
    ?_,fun y hy => hf.self_of_nhdsSet y hy⟩
  intro y hy he
  have hp : 0 < speed d g y := hv (ht hy)
  exact hp.ne' (by rw [speed,(d.gradient_eq_zero_iff _ _).mpr he,d.tangentNorm_zero])

omit [ConnectedSpace X] [T2Space X] in
lemma normal_wall (h : BoundaryHeight d g) (hy : x ∈ (𝓡∂ 3).boundary X) :
    d.originalBoundaryOutwardFluxDensity g x = - speed d g x := by
  rw [originalBoundaryOutwardFluxDensity,dite_eq_left hy,← h.normal ⟨x,hy⟩]
  exact congrArg Neg.neg (d.unitGradient_derivative (h.regular ⟨x,hy⟩))

lemma AtWall.volume (h : AtWall hb t) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun p : Filled e => ∫ x in p.region, f x ∂d.volume) (along t) (𝓝 0) := by
  have hp := volume_limit hb t hf hc
  rwa [Measure.restrict_eq_zero.mpr h.empty,integral_zero_measure] at hp
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
