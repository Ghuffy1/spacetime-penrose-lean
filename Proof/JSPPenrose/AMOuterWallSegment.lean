import JSPPenrose.AMOuterWallPatch

/-! Fundamental theorem of calculus along segments in compact convex subsets of a half-ball. -/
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

def line (x v : V) (t : ℝ) := x + t • v

theorem line_mem {v : V} (hc : Convex ℝ U) (hx : x ∈ U) (hy : x+v ∈ U)
    (ht : t ∈ Icc (0:ℝ) 1) : line x v t ∈ U := by
  have he : line x v t = (1-t) • x + t • (x+v) := by unfold line; module
  rw [he]
  exact hc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem line_cont (x v : V) : Continuous (line x v) :=
  continuous_const.add (continuous_id'.smul continuous_const)

theorem line_derivative {v : V} (hf : ContDiffAt ℝ ∞ χ (line x v t)) :
    HasDerivAt (χ ∘ line x v) (fderiv ℝ χ (line x v t) v) t := by
  have hl : HasDerivAt (line x v) v t := by
    simpa only [line,id_eq,one_smul] using! ((hasDerivAt_id t).smul_const v).const_add x
  exact (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl

theorem line_estimate {v : V} (hc : Convex ℝ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ χ y) (hx : x ∈ U) (hy : x+v ∈ U) :
    χ x - χ (x+v) ≤ ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ χ (line x v t)‖ * ‖v‖ := by
  have hm : MapsTo (line x v) (Icc (0:ℝ) 1) U := fun _ ht => line_mem hc hx hy ht
  have hd : ContinuousOn (fun t => fderiv ℝ χ (line x v t)) (Icc (0:ℝ) 1) :=
    fun t ht => (((hf _ (hm ht)).continuousAt_fderiv (by simp)).comp
      (line_cont x v).continuousAt).continuousWithinAt
  have hp : ContinuousOn (fun t => fderiv ℝ χ (line x v t) v) (Icc (0:ℝ) 1) :=
    hd.clm_apply continuousOn_const
  have he : χ (x+v) - χ x =
      ∫ t in (0:ℝ)..1, fderiv ℝ χ (line x v t) v := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=χ ∘ line x v) (fun t ht => line_derivative (hf _ (hm
        (by simpa only [uIcc_of_le zero_le_one] using ht)))) hp.intervalIntegrable]
    simp [line]
  apply (le_abs_self _).trans
  rw [abs_sub_comm,← Real.norm_eq_abs,he,intervalIntegral.integral_of_le zero_le_one]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_mono_on (hp.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hd.norm.mul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc fun t _ => ContinuousLinearMap.le_opNorm _ _

theorem shifted_integral (v : V) (h : MapsTo (fun x => x+v) W U) (hi : IntegrableOn χ U dV)
    (hn : ∀ x, 0 ≤ χ x) : (∫ x in W, χ (x+v)) ≤ ∫ x in U, χ x := by
  rw [← (measurePreserving_add_right volume v).setIntegral_image_emb
    (MeasurableEquiv.addRight v).measurableEmbedding χ W]
  exact setIntegral_mono_set hi (Eventually.of_forall hn)
    (Eventually.of_forall (image_subset_iff.mpr h))

theorem line_int {v : V} (hk : IsCompact U) (hc : Convex ℝ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ χ y) (hs : W ⊆ U) (ha : MapsTo (fun x => x+v) W U) :
    Integrable (Function.uncurry (fun x t => ‖fderiv ℝ χ (line x v t)‖ * ‖v‖))
      (((dV).restrict W).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  let K := U ∩ (fun x => x+v) ⁻¹' U
  have hK : IsCompact K := hk.inter_right (hk.isClosed.preimage (continuous_id'.add continuous_const))
  let F : V × ℝ → V := fun x => line x.1 v x.2
  have hF : Continuous F := continuous_fst.add (continuous_snd.smul continuous_const)
  let J := K ×ˢ Icc (0:ℝ) 1
  have hJ : MapsTo F J U := fun _ h => line_mem hc h.1.1 h.1.2 h.2
  have hcont : ContinuousOn (Function.uncurry fun x t => ‖fderiv ℝ χ (line x v t)‖ * ‖v‖) J :=
    fun _ h => ((((hf _ (hJ h)).continuousAt_fderiv (by simp)).comp
      hF.continuousAt).norm.mul continuousAt_const).continuousWithinAt
  rw [Measure.prod_restrict]
  exact (hcont.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
    fun _ h => ⟨⟨hs h.1,ha h.1⟩,Ioc_subset_Icc_self h.2⟩

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
