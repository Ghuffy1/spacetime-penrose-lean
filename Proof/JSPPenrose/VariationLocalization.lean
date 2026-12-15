import JSPPenrose.VariationOriginalCut
import JSPPenrose.NormalizeCharged

/-! Localization of continuous physical coefficients by compactly supported smooth tests on the interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

lemma local_integrable (d : SmoothInitialData X) (hf : InteriorTest f) (hg : Continuous g) :
    Integrable (fun x => f x * g x) d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  exact (hf.1.continuous.mul hg).integrable_of_hasCompactSupport (hf.2.1.mul_right)

lemma test_nonnegative (d : SmoothInitialData X) (hg : Continuous g)
    (h : ∀ f, InteriorTest f → (∀ x, 0 ≤ f x) →
      0 ≤ ∫ x, f x * g x ∂d.volume) (x : X) : 0 ≤ g x := by
  let : d.volume.IsOpenPosMeasure := d.volume_isOpenPosMeasure
  suffices (𝓡∂ 3).interior X ⊆ {x | 0 ≤ g x} from
    closure_minimal this (isClosed_le continuous_const hg)
      (manifoldInterior_dense x)
  intro y hy
  by_contra hn
  have hh : g y < 0 := lt_of_not_ge hn
  have ho := ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hy
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) y).mem_iff.mp
    (inter_mem ho (hg.continuousAt.eventually (gt_mem_nhds hh)))
  have hf : InteriorTest (b : X → ℝ) :=
    ⟨b.contMDiff,b.hasCompactSupport,fun _ hx => (hb hx).1⟩
  have hc : Continuous (fun x => -(b x * g x)) := (b.continuous.mul hg).neg
  have hp : ∀ x, 0 ≤ -(b x * g x) := by
    intro z
    by_cases he : b z = 0
    · rw [he,zero_mul,neg_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos b.nonneg
      (show g z < 0 from (hb (subset_closure he)).2).le)
  have hs : 0 < ∫ x, -(b x * g x) ∂d.volume := by
    refine (integral_pos_iff_support_of_nonneg hp (local_integrable d hf hg).neg).mpr ?_
    exact hc.isOpen_support.measure_pos d.volume
      ⟨y,show -(b y * g y) ≠ 0 from by rw [b.eq_one,one_mul];exact neg_ne_zero.mpr hh.ne⟩
  rw [integral_neg] at hs
  exact (h _ hf fun _ => b.nonneg).not_gt (neg_pos.mp hs)

lemma test_zero (d : SmoothInitialData X) (hg : Continuous g)
    (h : ∀ f, InteriorTest f → (∫ x, f x * g x ∂d.volume) = 0) (x : X) : g x = 0 := by
  have ht := test_nonnegative d hg (fun f hf _ => (h f hf).ge) x
  have hz := test_nonnegative d hg.neg (fun f hf _ => by
    simp only [Pi.neg_apply,mul_neg,integral_neg,h f hf,neg_zero,le_refl]) x
  exact le_antisymm (neg_nonneg.mp hz) ht

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
