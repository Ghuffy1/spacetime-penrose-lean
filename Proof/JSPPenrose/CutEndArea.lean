import JSPPenrose.CutFamily
import JSPPenrose.InteriorSurfaceCorrespondence

/-! The same class of filled end cuts computes the smooth infimum in every comparison metric. -/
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


structure Filled {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (e : AsymptoticEnd X) where
  cut : ClosedSurface X
  domain : EndEnclosure cut ((𝓡∂ 3).boundary X) e


variable {p p' : Filled e} {P : ℕ → Filled e}
namespace Filled

abbrev region (p : Filled e) := p.domain.region

def area (D : SmoothInitialData X) (p : Filled e) := p.cut.realArea D

lemma lower (D : SmoothInitialData X) (p : Filled e) :
    D.minimumSmoothEnclosingArea ≤ area D p := by
  rw [D.minimumSmoothEnclosingArea_eq_previous]
  exact D.minimumEnclosingArea_le _ p.domain.surface_encloses

variable [ConnectedSpace X]

omit [ConnectedSpace X] in
lemma interior_nonempty (D : SmoothInitialData X) : D.interiorEnclosingSurfaces.Nonempty := by
  obtain ⟨Y,hY⟩ := D.interiorSmoothEnclosingSurfaces_nonempty
  exact ⟨Y.toClosedSurface hY.2,Y.toClosedSurface_encloses hY.2 hY.1,hY.2⟩

theorem exists_filled (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty) :
    Nonempty (Filled e) := by
  obtain ⟨C,⟨R⟩⟩ := (d.endEnclosingSurfaces_nonempty_iff e hd hk).mpr (interior_nonempty d)
  exact ⟨⟨C,R⟩⟩

theorem minimum (D : SmoothInitialData X) (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty) :
    D.minimumSmoothEnclosingArea =
      JSPPenrose.minimumEnclosingArea (univ : Set (Filled e)) (area D) := by
  have : Nonempty (Filled e) := exists_filled hd hk
  apply le_antisymm
  · apply le_csInf (univ_nonempty.image (area D))
    rintro _ ⟨p,-,rfl⟩
    exact lower D p
  rw [D.minimumSmoothEnclosingArea_eq_interior,D.minimumInteriorSmoothEnclosingArea_eq_previous]
  apply le_csInf ((interior_nonempty D).image (fun Y => Y.realArea D))
  rintro _ ⟨C,⟨⟨H⟩,hC⟩,rfl⟩
  obtain ⟨Y,R,hs,_,_⟩ := H.exists_endEnclosure e d hd hk
    (C.isInterior_of_disjoint_boundary hC) hC
  exact (minimumEnclosingArea_le_cut (admissible:=univ) (area:=area D)
    (fun p _ => p.cut.realArea_nonneg D) (mem_univ (⟨Y,R⟩ : Filled e))).trans (Y.realArea_mono C D hs)

theorem sequence (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty) :
    ∃ P : ℕ → Filled e, Tendsto (fun n => area d (P n)) atTop (𝓝 d.minimumSmoothEnclosingArea) := by
  have : Nonempty (Filled e) := exists_filled hd hk
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (n : ℕ) : ∃ p : Filled e, area d p < d.minimumSmoothEnclosingArea + r n := by
    by_contra! h
    have h' : d.minimumSmoothEnclosingArea + r n ≤ d.minimumSmoothEnclosingArea := by
      conv_rhs => rw [minimum d hd hk]
      apply le_csInf (univ_nonempty.image (area d))
      rintro _ ⟨p,-,rfl⟩
      exact h p
    exact (lt_add_of_pos_right _ (show 0 < r n by unfold r; positivity)).not_ge h'
  choose P hP using hh
  have h := hr.const_add d.minimumSmoothEnclosingArea
  rw [add_zero] at h
  exact ⟨P,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => lower d (P n)) (fun n => (hP n).le)⟩

end Filled


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
