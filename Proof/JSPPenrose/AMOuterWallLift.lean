import JSPPenrose.AMOuterWallDerivative

/-! Extend a compactly supported transition in a physical half-ball by zero in the full coordinate space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

theorem Patch.lift (h : Patch z R) (hf : SmoothUnit f)
    (hs : tsupport f ⊆ (ext z).symm '' disk z R) :
    ∃ u : V → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ (∀ x, u x ∈ Icc (0:ℝ) 1) ∧
      (∫ x, u x ^ 2) = (∫ x in disk z R, f ((ext z).symm x) ^ 2) ∧
      (∫ x, ‖fderiv ℝ u x‖) = ∫ x in disk z R, grad z f x := by
  classical
  let u := (disk z R).indicator (f ∘ (ext z).symm)
  have hm := hs.trans (image_mono disk_subset)
  have hk : IsCompact (tsupport f) := h.compact.of_isClosed_subset (isClosed_tsupport _) hm
  have hc : IsCompact (ext z '' tsupport f) :=
    hk.image_of_continuousOn ((continuousOn_extChartAt z.val).mono (hm.trans h.source))
  have hu : tsupport u ⊆ ext z '' tsupport f := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_cases hd : x ∈ disk z R
    · have hx' : f ((ext z).symm x) ≠ 0 := by
        simpa only [Function.mem_support,u,indicator_of_mem hd,Function.comp_apply] using hx
      exact ⟨_,subset_closure (show (ext z).symm x ∈ Function.support f from hx'),
        (ext z).right_inv (h.target (disk_subset hd))⟩
    exact (hx (indicator_of_notMem hd _)).elim
  have hv : tsupport u ⊆ disk z R := by
    apply hu.trans
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hs hy
    rwa [(ext z).right_inv (h.target (disk_subset hx))]
  have he (x) (hx : x ∈ disk z R) : u =ᶠ[𝓝 x] f ∘ (ext z).symm :=
    (eventually_mem_set.mpr ((open_disk z R).mem_nhds hx)).mono fun _ h => indicator_of_mem h _
  refine ⟨u,contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport _) hu,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ disk z R
    · exact ((h.pull_smooth hf.1 hx).of_le (by simp)).congr_of_eventuallyEq (he x hx)
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hv x) hx))
  · intro x
    by_cases hx : x ∈ disk z R
    · rw [(he x hx).self_of_nhds]
      exact hf.2 _
    simp [u,hx]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ x ∉ disk z R, u x ^ 2 = 0 from fun x hx => by simp [u,hx])]
    exact setIntegral_congr_fun (open_disk _ _).measurableSet fun x hx =>
      congrArg (fun a : ℝ => a^2) (he x hx).self_of_nhds
  have hd : ∀ x ∉ disk z R, ‖fderiv ℝ u x‖ = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (fderiv ℝ u) from fun h => hx (hv (tsupport_fderiv_subset ℝ h))),norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hd]
  exact setIntegral_congr_fun (open_disk _ _).measurableSet fun x hx =>
    congrArg norm (he x hx).fderiv_eq

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
