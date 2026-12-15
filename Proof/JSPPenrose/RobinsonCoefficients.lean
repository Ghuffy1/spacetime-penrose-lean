import JSPPenrose.RobinsonDefect

/-! Differentiation and cancellation for scalar Green tests of a static harmonic lapse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {l : ℝ} {T T' T'' : ℝ → ℝ}

def alpha (T : ℝ → ℝ) (l : ℝ) := T (l^2) / (l * (1-l^2)^3)
def beta (T T' : ℝ → ℝ) (l : ℝ) := 6 * T (l^2) / (1-l^2)^4 - 2 * T' (l^2) / (1-l^2)^3

def alphaD (T T' : ℝ → ℝ) (l : ℝ) :=
  2 * T' (l^2) / (1-l^2)^3 - T (l^2) / (l^2 * (1-l^2)^3) + 6 * T (l^2) / (1-l^2)^4

def betaD (T T'' : ℝ → ℝ) (l : ℝ) :=
  48 * l * T (l^2) / (1-l^2)^5 - 4 * l * T'' (l^2) / (1-l^2)^3

lemma alpha_deriv (hl : 0 < l) (hd : 0 < 1-l^2) (h : ∀ s, HasDerivAt T (T' s) s) :
    HasDerivAt (alpha T) (alphaD T T' l) l := by
  have hi := hasDerivAt_id' l
  have hs := hi.pow 2
  have ht := (h _).comp l hs
  have hq := ht.div (hi.mul ((hs.const_sub 1).pow 3)) (by dsimp; positivity)
  convert hq using 1
  · rfl
  dsimp [alphaD]
  field_simp [hd.ne']
  ring

lemma beta_deriv (hd : 0 < 1-l^2) (h : ∀ s, HasDerivAt T (T' s) s)
    (h' : ∀ s, HasDerivAt T' (T'' s) s) :
    HasDerivAt (beta T T') (betaD T T'' l) l := by
  have hs := (hasDerivAt_id' l).pow 2
  have ht := (h _).comp l hs
  have hu := (h' _).comp l hs
  have hq := ((ht.const_mul 6).div ((hs.const_sub 1).pow 4) (by dsimp; positivity)).sub
    ((hu.const_mul 2).div ((hs.const_sub 1).pow 3) (by dsimp; positivity))
  convert hq using 1
  · rfl
  dsimp [betaD]
  field_simp [hd.ne']
  ring

lemma flux_algebra (T T' T'' : ℝ → ℝ) (Q A E : ℝ) (hl : 0 < l) (hd : 0 < 1-l^2) :
    (alphaD T T' l * A + alpha T l * (Q + A/l)) +
        (betaD T T'' l * (2*E) * E + beta T T' l * A) =
      T (l^2) * ((Q + 12*(l/(1-l^2))*A + 24*(l/(1-l^2))^2*(2*E)^2) /
        (l*(1-l^2)^3)) -
      (1-l^2) * T'' (l^2) * ((2*E)/(1-l^2)^4) * (2*l*(2*E)) := by
  unfold alpha alphaD beta betaD
  field_simp [hd.ne']
  ring

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
