import JSPPenrose.AMOuterWallSegment
import JSPPenrose.AMOuterWallMismatch

/-! A translated pair of disjoint phases forces variation in their common convex domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 210000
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

theorem shift_bound {v : V} (hk : IsCompact U) (hc : Convex ℝ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ χ y) (hm : MeasurableSet W)
    (hs : W ⊆ U) (ha : MapsTo (fun x => x+v) W U) :
    (∫ x in W, χ x - χ (x+v)) ≤ (∫ x in U, ‖fderiv ℝ χ x‖) * ‖v‖ := by
  let F := fun x t => ‖fderiv ℝ χ (line x v t)‖ * ‖v‖
  have hi := line_int hk hc hf hs ha
  have hd : ContinuousOn (fun x => ‖fderiv ℝ χ x‖) U :=
    fun _ h => ((hf _ h).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  have hshift : Continuous (fun x : V => x+v) := continuous_id'.add continuous_const
  have hvc : ContinuousOn (fun x => χ x - χ (x+v)) (U ∩ (fun x => x+v) ⁻¹' U) := by
    intro x hx
    have ht := (hf _ hx.2).continuousAt.comp (f:=fun x : V => x+v) (x:=x) hshift.continuousAt
    exact ((hf _ hx.1).continuousAt.sub ht).continuousWithinAt
  have hu := hk.inter_right (hk.isClosed.preimage hshift)
  have hu' := (hvc.integrableOn_compact (μ:=dV) hu).mono_set (show W ⊆ _ from fun _ h => ⟨hs h,ha h⟩)
  apply le_trans _ (show (∫ t in Ioc (0:ℝ) 1, (∫ x in U, ‖fderiv ℝ χ x‖) * ‖v‖) ≤ _ by
    simp)
  calc
    _ ≤ ∫ x in W, ∫ t in Ioc (0:ℝ) 1, F x t :=
      setIntegral_mono_on hu' hi.integral_prod_left hm fun _ h => line_estimate hc hf (hs h) (ha h)
    _ = ∫ t in Ioc (0:ℝ) 1, ∫ x in W, F x t := integral_integral_swap hi
    _ ≤ _ := by
      apply setIntegral_mono_on hi.integral_prod_right
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      intro t ht
      change (∫ x in W, ‖fderiv ℝ χ (x + t • v)‖ * ‖v‖) ≤ _
      rw [integral_mul_const]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact shifted_integral (χ:=fun x => ‖fderiv ℝ χ x‖) (t • v)
        (fun _ h => line_mem hc (hs h) (ha h) (Ioc_subset_Icc_self ht))
        (hd.integrableOn_compact hk) (fun _ => norm_nonneg _)

theorem Bounds.pair {v : V} (h : Bounds D z R A) (he : MeasurableSet E)
    (hf : SmoothUnit f) (hk : IsCompact U) (hc : Convex ℝ U) (hi : U ⊆ disk z R)
    (hm : MeasurableSet W) (hs : W ⊆ U) (ha : MapsTo (fun x => x+v) W U)
    (hw : W ⊆ view z R E) (hv : MapsTo (fun x => x+v) W (view z R Eᶜ)) :
    (dV).real W ≤ (∫ x in view z R E, 1 - f ((ext z).symm x)) +
      (∫ x in view z R Eᶜ, f ((ext z).symm x)) + (∫ x in U, grad z f x) * ‖v‖ := by
  let u := f ∘ (ext z).symm
  have hu : ∀ y ∈ U, ContDiffAt ℝ ∞ u y := fun _ hy => h.patch.pull_smooth hf.1 (hi hy)
  have hm' := (h.patch.integrable_pull hf.1.continuous).mono_set
    (show view z R Eᶜ ⊆ disk z R from inter_subset_left)
  have hp := shifted_integral v hv hm' (fun _ => (hf.2 _).1)
  have ht : IntegrableOn (fun x => 1-u x) (view z R E) dV :=
    (h.patch.integrable_pull (smooth_compl hf).1.continuous).mono_set inter_subset_left
  have ht' := setIntegral_mono_set ht (Eventually.of_forall fun _ => sub_nonneg.mpr (hf.2 _).2)
    (Eventually.of_forall hw)
  have he := shift_bound hk hc hu hm hs ha
  have hleft : IntegrableOn u W dV :=
    (h.patch.integrable_pull hf.1.continuous).mono_set (hs.trans hi)
  have hshift : Continuous (fun x : V => x+v) := continuous_id'.add continuous_const
  have hright : IntegrableOn (fun x => u (x+v)) W dV := by
    have hc : ContinuousOn (fun x => u (x+v)) ((fun x => x+v) ⁻¹' U) :=
      fun _ hx => ((hu _ hx).continuousAt.comp (f:=fun x : V => x+v) hshift.continuousAt).continuousWithinAt
    exact (hc.integrableOn_compact ((Homeomorph.addRight v).isCompact_preimage.mpr hk)).mono_set ha
  letI : Fact (dV W < ⊤) := ⟨(measure_mono hs).trans_lt hk.measure_lt_top⟩
  have ht'' : IntegrableOn (fun _ => (1:ℝ)) W dV := integrableOn_const (Fact.out (p:=dV W < ⊤)).ne
  have hsum : (dV).real W =
      (∫ x in W, 1-u x) + (∫ x in W, u (x+v)) + (∫ x in W, u x - u (x+v)) := by
    rw [integral_sub ht'' hleft,integral_sub hleft hright,setIntegral_one_eq_measureReal]
    ring
  rw [hsum]
  exact add_le_add (add_le_add ht' hp) he

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
