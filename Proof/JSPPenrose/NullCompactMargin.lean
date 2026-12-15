import JSPPenrose.NullBallSpec
import JSPPenrose.BrayHalfCompactGreen
import JSPPenrose.BrayHalfUpperWall

/-! A compactly supported conformal direction has uniformly bounded constraint cost relative to a strictly positive margin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open AsymptoticEnd WallExterior
variable {x : X} {f g : X → ℝ} {a s : ℝ}

open BrayHalf.Diffuse BrayHalf.Diffuse.Capacity

def slack (d : SmoothInitialData X) (x : X) :=
  d.intrinsicEnergyDensity x - Real.sqrt (d.intrinsicMomentumNormSq x)

def cost (d : SmoothInitialData X) (f : X → ℝ) (x : X) :=
  d.laplacian f x + d.covectorNorm x (d.secondFundamentalForm x (d.gradient f x))

omit [ConnectedSpace X] in
lemma small_fee (hd : ∀ x, 0 < slack d x) (hf : C∞ f) (hc : HasCompactSupport f) :
    ∃ s : ℝ, 0 < s ∧ ∀ x, 4*s*cost d f x ≤ slack d x := by
  let G := fun x => Real.sqrt (d.intrinsicTensorNormSq d.secondFundamentalForm x)
  let U := fun x => d.laplacian f x + G x * spd d f x
  have hh : Continuous (slack d) :=
    d.intrinsicEnergyDensity_smooth.continuous.sub d.intrinsicMomentumNorm_continuous
  have hK : Continuous (d.intrinsicTensorNormSq d.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (d.intrinsicTensorNormSq_smoothAt d.tensor_smooth.contMDiffAt).continuousAt
  have hu : Continuous U :=
    (Cuts.lap_cont d hf).add (hK.sqrt.mul (d.defining_gradient_norm_continuous _ hf))
  have huc : HasCompactSupport U := by
    have hl : HasCompactSupport (d.laplacian f) := hc.of_isClosed_subset (isClosed_tsupport _) (laplacian_support d f)
    have hv : HasCompactSupport (spd d f) := Cuts.speed_supp d hc
    exact hl.add (hv.mul_left (f:=G))
  have hv : Continuous (fun x => U x / slack d x) := hu.div hh fun x => (hd x).ne'
  have hw : HasCompactSupport (fun x => U x / slack d x) := by
    apply huc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_closure
    exact fun he => hx (by change U x / _ = 0; rw [show U x = 0 from he,zero_div])
  obtain ⟨B,hB⟩ := (hw.isCompact_range hv).bddAbove
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(4*C)⁻¹,by positivity,fun x => ?_⟩
  have ha : cost d f x ≤ U x := add_le_add_right
    (d.covectorNorm_tensor_gradient_le d.secondFundamentalForm f x) _
  have hu' := (div_le_iff₀ (hd x)).mp
    (show U x / slack d x ≤ C from le_trans (hB (mem_range_self x)) (le_max_right _ _))
  calc
    _ ≤ 4*(4*C)⁻¹ * (C*slack d x) := mul_le_mul_of_nonneg_left (ha.trans hu') (by positivity)
    _ = _ := by field_simp

omit [ConnectedSpace X] [T2Space X] in
lemma change_DEC (hf : C∞ f) (hn : ∀ x, 0 ≤ f x) (hs : 0 ≤ s)
    (hd : 0 < slack d x) (h : 4*s*cost d f x ≤ slack d x) :
    (d.conformalPerturbation f hf hn s hs).intrinsicDominantEnergyAt x := by
  have hh : 0 ≤ (1+s*f x) * slack d x - 4*s*cost d f x :=
    sub_nonneg.mpr (h.trans (le_mul_of_one_le_left hd.le
      (affineConformalFactor_one_le f hn s hs x)))
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right
    (hh.trans (d.conformalPerturbation_energyMargin_bound f hf hn s hs x))
    (pow_pos (affineConformalFactor_pos f hn s hs x) 5)

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
