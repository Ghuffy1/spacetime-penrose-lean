import JSPPenrose.ExteriorHeightState

/-! The first variation of the physical metric at the flat state. The graph correction has no linear term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def baseEntry (i j : SpatialIndex) (s : State) := s.1 i j
def slopeEntry (i : SpatialIndex) (s : State) := s.2.2 i

variable (n : ℝ) (hn : 0 < n) (i j : SpatialIndex)

def physicalEntry (s : State) :=
  Real.exp (4 * ht n hn s) * (baseEntry i j s +
    (profileLapse n (ht n hn s))^2 * (slopeEntry i s * slopeEntry j s))

def nonlinearEntry (s : State) :=
  physicalEntry n hn i j s - baseEntry i j s - (4 * zValue s) * (1:CovariantTensor) i j

theorem base_smooth : ContDiff ℝ ∞ (baseEntry i j) :=
  (tensorEntryMap i j).contDiff.comp contDiff_fst

theorem slope_smooth : ContDiff ℝ ∞ (slopeEntry i) :=
  (contDiff_pi.mp (contDiff_snd.comp contDiff_snd)) i

theorem physical_smooth : ContDiffAt ℝ ∞ (physicalEntry n hn i j) (flat 0) := by
  have hl := (profileLapse_contDiff n).contDiffAt.comp (flat 0) (ht_smooth n hn 0)
  exact (contDiffAt_const.mul (ht_smooth n hn 0)).exp.mul
    ((base_smooth i j).contDiffAt.add ((hl.pow 2).mul
      ((slope_smooth i).contDiffAt.mul (slope_smooth j).contDiffAt)))

theorem entry_smooth : ContDiffAt ℝ ∞ (nonlinearEntry n hn i j) (flat 0) :=
  ((physical_smooth n hn i j).sub (base_smooth i j).contDiffAt).sub
    ((contDiffAt_const.mul z_smooth.contDiffAt).mul contDiffAt_const)

theorem entry_flat : nonlinearEntry n hn i j (flat 0) = 0 := by
  simp [nonlinearEntry,physicalEntry,ht_flat,show zValue (flat 0) = 0 from rfl,
    show slopeEntry i (flat 0) = 0 from rfl]

theorem entry_differential : fderiv ℝ (nonlinearEntry n hn i j) (flat 0) = 0 := by
  have ht' := ((ht_smooth n hn 0).differentiableAt (by simp)).hasFDerivAt
  have h₁ := ((base_smooth i j).differentiable (by simp) (flat 0)).hasFDerivAt
  have h₂ (v) := ((slope_smooth v).differentiable (by simp) (flat 0)).hasFDerivAt
  have h₃ := (z_smooth.differentiable (by simp) (flat 0)).hasFDerivAt
  have hl := (((profileLapse_contDiff n).contDiffAt.comp (flat 0)
    (ht_smooth n hn 0)).pow 2).differentiableAt (by simp) |>.hasFDerivAt
  have hw := ((ht'.const_mul 4).exp.mul
    (h₁.add (hl.mul ((h₂ i).mul (h₂ j))))).sub h₁
  have h := hw.sub ((h₃.const_mul 4).mul_const ((1:CovariantTensor) i j))
  refine h.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [ht_flat,ht_flat_derivative,show baseEntry i j (flat 0) = (1:CovariantTensor) i j from rfl,
    show slopeEntry i (flat 0) = 0 from rfl,show slopeEntry j (flat 0) = 0 from rfl]

end JSPPenrose.FixedProfileJet.Exterior
