import JSPPenrose.EndJetProject

/-! Differentiating the coordinate Lie derivative and solving the three permuted equations for one lowered shift Hessian. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

local notation "B" => Develop.Form SpatialPoint
variable {g k : E → B}


def First (F : E → P) (g k : E → B) (z : E) :=
  ∀ v w, D g z (shift F z) v w +
    g z (D (shift F) z v) w + g z (D (shift F) z w) v +
    2 * (time F z * k z v w) = 0

def source (F : E → P) (g k : E → B) (z u v w : E) :=
  D (D g) z u (shift F z) v w + D g z (D (shift F) z u) v w +
    D g z u (D (shift F) z v) w + D g z u (D (shift F) z w) v +
    2 * (D (time F) z u * k z v w + time F z * D k z u v w)

def lower (F : E → P) (g : E → B) (z u v w : E) :=
  g z (D (D (shift F)) z u v) w

lemma at_zero (h : DifferentiableAt ℝ f z) (u : E) :
    HasDerivAt (fun t : ℝ => f (z+t • u)) (D f z u) 0 := by
  have hh : DifferentiableAt ℝ f (z+(0:ℝ) • u) := by simpa using h
  simpa only [zero_smul,add_zero] using along (x := z) (v := u) (s := 0) hh

lemma differentiated (h : ∀ᶠ y in 𝓝 z, First F g k y)
    (ht : DifferentiableAt ℝ (time F) z) (hs : ContDiffAt ℝ 2 (shift F) z)
    (hg : ContDiffAt ℝ 2 g z) (hk : DifferentiableAt ℝ k z) (u v w : E) :
    lower F g z u v w + lower F g z u w v + source F g k z u v w = 0 := by
  have hdg := at_zero (hg.differentiableAt (by simp)) u
  have hddg := at_zero ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) u
  have hds := at_zero (hs.differentiableAt (by simp)) u
  have hdds := at_zero ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) u
  have hv := hasDerivAt_const (0:ℝ) v
  have hw := hasDerivAt_const (0:ℝ) w
  have h₁ := ((hddg.clm_apply hds).clm_apply hv).clm_apply hw
  have h₂ := (hdg.clm_apply (hdds.clm_apply hv)).clm_apply hw
  have h₃ := (hdg.clm_apply (hdds.clm_apply hw)).clm_apply hv
  have h₄ := ((at_zero ht u).mul (((at_zero hk u).clm_apply hv).clm_apply hw)).const_mul 2
  have h₀ := ((h₁.add h₂).add h₃).add h₄
  have he := h₀.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ)) (by
    have hh : Tendsto (fun t : ℝ => z+t • u) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun t : ℝ => z+t • u) by fun_prop).tendsto 0
    filter_upwards [hh.eventually h] with t hl using (hl v w).symm)
  have hv' := he.unique (hasDerivAt_const _ _)
  simp only [zero_smul,add_zero,map_zero,add_apply] at hv'
  unfold lower source
  linarith only [hv']

lemma permutation (h : ∀ᶠ y in 𝓝 z, First F g k y)
    (ht : DifferentiableAt ℝ (time F) z) (hs : ContDiffAt ℝ 2 (shift F) z)
    (hg : ContDiffAt ℝ 2 g z) (hk : DifferentiableAt ℝ k z) (u v w : E) :
    lower F g z u v w =
      (source F g k z w u v - source F g k z u v w - source F g k z v u w) / 2 := by
  have he := differentiated h ht hs hg hk
  have hl (u v w : E) : lower F g z u v w = lower F g z v u w := by
    unfold lower
    rw [hs.isSymmSndFDerivAt (by simp) u v]
  linear_combination (he u v w + he v u w - he w u v +
    hl u v w + hl w u v + hl w v u) / 2

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
