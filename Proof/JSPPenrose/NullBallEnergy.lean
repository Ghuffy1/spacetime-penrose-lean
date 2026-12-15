import JSPPenrose.NullPowerBounds
import JSPPenrose.NullCompactMargin

/-! One compactly supported conformal perturbation size works for all sufficiently small retained exteriors. -/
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

namespace BallProfile
variable (B : BallProfile d)

def bump (a : ℝ) : X → ℝ := weight a ∘ B.g

lemma smooth (ha : 0 < a) : C∞ (B.bump a) :=
  (weight_smooth ha).contMDiff.comp B.regular

lemma nonneg (ha : 0 < a) (x : X) : 0 ≤ B.bump a x :=
  weight_nonneg ha (B.unit x)

lemma compact (a : ℝ) : HasCompactSupport (B.bump a) := by
  apply B.support.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_closure
  intro he
  have hu : B.g x = 1 := (sub_eq_zero.mp he).symm
  exact hx (by rw [bump,Function.comp_apply,hu,weight_one])

lemma cost_eq (ha : 0 < a) (x : X) :
    cost d (B.bump a) x =
      deriv (weight a) (B.g x) * d.laplacian B.g x +
      deriv (deriv (weight a)) (B.g x) * (spd d B.g x)^2 +
      |deriv (weight a) (B.g x)| *
        d.covectorNorm x (d.secondFundamentalForm x (d.gradient B.g x)) := by
  rw [cost,bump,laplacian_comp d (weight_smooth ha) B.regular,
    d.gradient_smooth_scalar_comp (weight_smooth ha) B.regular,map_smul,d.covectorNorm_smul]
  rfl

lemma allowed (hd : ∀ x, 0 < slack d x) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x, a ≤ B.g x →
      4*s*cost d (B.bump a) x ≤ slack d x := by
  obtain ⟨r,hr,hs⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp B.source
  obtain ⟨s,hs',h⟩ := small_fee hd (B.smooth hr) (B.compact r)
  refine ⟨s,hs',?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with a ha
  intro x hx
  rcases lt_or_ge (B.g x) r with hl|hl
  · obtain ⟨h₁,_,h₂,h₃⟩ := hs (show B.g x ∈ Ioo (0:ℝ) r from ⟨ha.1.trans_le hx,hl⟩) x rfl
    apply le_trans _ (hd x).le
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [B.cost_eq ha.1]
    exact weight_bound ha.1 hx h₁ h₂ h₃
  have he : cost d (B.bump a) x = cost d (B.bump r) x := by
    rw [B.cost_eq ha.1,B.cost_eq hr,weight_second ha.1 hx,weight_second hr hl,
      weight_first ha.1 ((half_lt_self ha.1).trans_le hx),
      weight_first hr ((half_lt_self hr).trans_le hl)]
  rw [he]
  exact h x

end BallProfile
end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
