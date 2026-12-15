import JSPPenrose.CutSectionFlux
import JSPPenrose.CutSectionTransport

/-! Calibration computes the entire boundary area and the minimum of the selected exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel
variable {S E : Set X}

open SmoothInitialData Joint
variable {g η f : X → ℝ}
local notation "ι" => (Subtype.val : P.Outside → X)
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

omit [ConnectedSpace X] in
theorem cutoff (d : SmoothInitialData X) (e : AsymptoticEnd X) :
    ∃ f : X → ℝ, SmoothUnit f ∧ HasCompactSupport f ∧
      (∀ y ∈ tsupport f, ∂₃ P.f y ≠ 0) ∧ ∀ y, P.f y = 0 → f y = 1 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let V := {y | 0 < speed d P.f y}
  have ho : IsOpen V := isOpen_lt continuous_const (speed_cont d P.smooth)
  have hi : {y | P.f y = 0} ⊆ V := fun y hy => d.gradient_norm_pos (P.reg y hy)
  obtain ⟨S,hS,hs,hv⟩ := exists_compact_between P.level ho hi
  obtain ⟨f,hf,hz,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) P.level.isClosed hs (n := (⊤ : ℕ∞))
  have ht : tsupport f ⊆ S := closure_minimal (fun y hy => by_contra fun h => hy (hz y h)) hS.isClosed
  refine ⟨f,⟨f.property,hb⟩,hS.of_isClosed_subset (isClosed_tsupport _) ht,
    ?_,fun y hy => hf.self_of_nhdsSet y hy⟩
  intro y hy he
  have hp : 0 < speed d P.f y := hv (ht hy)
  exact hp.ne' (by rw [speed,(d.gradient_eq_zero_iff _ _).mpr he,d.tangentNorm_zero])

def area (d : SmoothInitialData X) :=
  (P.data d).surfaceAreaMeasure.real ((𝓡∂ 3).boundary P.Outside)

theorem area_le (h : P.Represents hb t) (e' : AsymptoticEnd P.Outside) :
    P.area d ≤ d.minimumSmoothEnclosingArea := by
  obtain ⟨f,hf,hc,hr,h₁⟩ := P.cutoff d e
  have hp := fun x => (hf.2 x).1
  have he : wallRead (P.data d) (f ∘ ι) = P.area d := by
    rw [wallRead,area]
    calc
      _ = ∫ _ in (𝓡∂ 3).boundary P.Outside, (1:ℝ) ∂(P.data d).surfaceAreaMeasure :=
        setIntegral_congr_fun (P.data d).compact_boundary.measurableSet
          (fun y hy => h₁ _ ((P.boundary y).mp hy))
      _ = _ := by simp
  rw [← he]
  exact le_of_tendsto_of_tendsto (P.unit_flux h e' hf.1 hp hc hr)
    (area_limit t) (Eventually.of_forall fun p =>
      (weighted_bound d p P.smooth hf.1 hp hr).trans (read_upper d p hf))

omit [ConnectedSpace X] in
theorem min_le (d : SmoothInitialData X) : (P.data d).minimumSmoothEnclosingArea ≤ P.area d := by
  rw [minimumSmoothEnclosingArea_eq_previous]
  refine (P.data d).minimumEnclosingArea_le_boundary.trans_eq ?_
  exact congrArg ENNReal.toReal ((P.data d).boundarySurface.area_eq (P.data d))

theorem area_eq [ConnectedSpace P.Outside] (h : P.Represents hb t)
    (hd : e.HasRequiredDecay d) (hd' : e'.HasRequiredDecay (P.data d))
    (hk : e'.compactSet.Nonempty) :
    P.area d = d.minimumSmoothEnclosingArea ∧
    (P.data d).minimumSmoothEnclosingArea = d.minimumSmoothEnclosingArea := by
  have h₁ := P.area_le h e'
  have h₂ := P.lower hd hd' hk
  exact ⟨le_antisymm h₁ (h₂.trans (P.min_le d)),
    le_antisymm ((P.min_le d).trans h₁) h₂⟩

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
