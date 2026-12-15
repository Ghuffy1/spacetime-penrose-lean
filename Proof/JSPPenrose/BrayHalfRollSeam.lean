import JSPPenrose.BrayHalfRollCore
import JSPPenrose.AMOuterSmoothedFold

/-! Smooth reflective replacement at arbitrarily small energy cost. -/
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

local instance BrayHalfRollSeamMeas : MeasurableSpace M := borel M
local instance BrayHalfRollSeamBorel : BorelSpace M := ⟨rfl⟩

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

variable {s₀ τ : ℝ} {H : FoldBox D₁ g r J}

variable [SigmaCompactSpace M]

theorem smooth_seam (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (hD : ∀ p, 0 < D.scalarCurvature p)
    (hδ : 0 < ε) (h : Tilt.StrictCut D g φ c a B (ε/2)) :
    ∃ (R : ℝ) (D₂ : SmoothInitialData M) (A : BrayFold D₂ (outside g)),
      Tail (outside g) c R ∧ Disjoint A.O (chartOuterTail c R) ∧
      SeamComparison D D₂ (outside g) c R ε φ ∧
      D₂.volume (frontier (outside g)) = 0 ∧ ∀ p, D₂.secondFundamentalForm p = 0 := by
  let D₁ := D.conformal φ h.tilt h.positive
  obtain ⟨C,r,J,H,K,hK,hJ⟩ := tube_exists D₁ hi h.smooth h.regular h.compact h.nonempty
  obtain ⟨R,hR,ht⟩ := ((eventually_ge_atTop a).and (h.tail.avoids hK)).exists
  have hu := uniform H hD h.smooth h.tilt h.positive h.negative (half_pos hδ)
  obtain ⟨s,h₀,hs,h₁⟩ :=
    ((hu.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos H.radius)))).exists
  have hr : 2*s < r := by linarith only [h₁]
  have hp : 0 < s := hs
  obtain ⟨D₂,A,hz,ho,he,hm⟩ :=
    AMOuter.smoothed_fold H (roll_profile hp hr) hi h.smooth h.tail.nonempty h.frontier
  have hd : Disjoint J.target (chartOuterTail c R) := ht.mono_left hJ
  refine ⟨R,D₂,A,h.tail.mono hR,hd.mono_left ho,
    ⟨h.tilt,h.positive,fun p hy => h.one p (tail_mono c hR hy),?_,?_⟩,
    regular_null D₂ hi h.smooth h.regular,fun p => ?_⟩
  · intro p hy
    rw [(he p (fun hx => disjoint_left.mp hd hx hy)).self_of_nhds]
    ext v w
    rw [show D₁ = D.conformal φ h.tilt h.positive from rfl,D.conformal_metric_inner,
      h.one p (tail_mono c hR hy),one_pow,one_mul]
  · intro t hrt f hf
    have ha := h.estimate t (hR.trans hrt) f hf
    have hb := core_cost h₀ hi h.smooth h.tilt hp hr hD (half_pos hδ)
      (show Retimed H D₂ s from hm) he h.tail t hf
    change (1-ε/2)*coreEnergy D (outside g) c t (φ*f) ≤
      coreEnergy D₁ (outside g) c t f at ha
    linarith only [ha,hb]
  rw [hz]
  rfl

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
