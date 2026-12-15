import JSPPenrose.BrayHalfTiltChoice
import JSPPenrose.BrayHalfRollProfile
import JSPPenrose.AMOuterFoldNormal

/-! Restricting an orthogonal collar to a relatively compact tube. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRollTubeMeas : MeasurableSpace M := borel M
local instance BrayHalfRollTubeBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

theorem narrow [CompactSpace S] (H : FoldBox D g r J) :
    ∃ J' : OpenPartialHomeomorph (ℝ × S) M, FoldBox D g (r/2) J' ∧
      ∃ K : Set M, IsCompact K ∧ J'.target ⊆ K := by
  let L := Ioo (-(r/2)) (r/2) ×ˢ (univ : Set S)
  let K := Icc (-(r/2)) (r/2) ×ˢ (univ : Set S)
  let J' := J.restrOpen L (isOpen_Ioo.prod isOpen_univ)
  have hr := H.radius
  have h₁ : L ⊆ K := prod_mono Ioo_subset_Icc_self Subset.rfl
  have h₂ : K ⊆ J.source := by
    rw [H.source]
    exact prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) Subset.rfl
  have hc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hl (t : ℝ) (ht : t ∈ Ioo (-(r/2)) (r/2)) : t ∈ Ioo (-r) r :=
    ⟨by linarith only [hr,ht.1],by linarith only [hr,ht.2]⟩
  refine ⟨J',⟨half_pos hr,inter_eq_right.mpr (h₁.trans h₂),?_,
    H.forward.mono inter_subset_left,H.backward.mono inter_subset_left,
    fun t ht => H.time t (hl t ht),fun t ht => H.velocity t (hl t ht)⟩,
    J '' K,hc.image_of_continuousOn (J.continuousOn.mono h₂),?_⟩
  · intro p hp
    have ht := H.covers hp
    refine ⟨ht,?_⟩
    change J.symm p ∈ L
    refine ⟨?_,mem_univ _⟩
    rw [← H.time_eq ht,show g p = 0 from hp]
    exact ⟨by linarith,half_pos hr⟩
  intro p hp
  exact ⟨J.symm p,h₁ hp.2,J.right_inv hp.1⟩

theorem tube_exists [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ p, g p = 0 → mvfderiv (I:=I₃) g p ≠ 0)
    (hc : IsCompact {p | g p = 0}) (hn : {p | g p = 0}.Nonempty) :
    ∃ (C : ClosedSurface M) (r : ℝ) (J : OpenPartialHomeomorph (ℝ × C.carrier) M),
      FoldBox D g r J ∧ ∃ K : Set M, IsCompact K ∧ J.target ⊆ K := by
  obtain ⟨C,_,r,h₁,J,h₂,h₃,h₄,h₅,_,h₇⟩ := orthogonal_collar D hi hg hr hc hn
  exact ⟨C,r/2,narrow (J:=J) ⟨h₁,h₂,h₃,h₄,h₅,fun _ h z => (h₇ _ h z).1,
    fun _ h z => (h₇ _ h z).2⟩⟩

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
