import JSPPenrose.ScalarPathValueBounds
import JSPPenrose.ScalarPathLocalValue
import JSPPenrose.PreparedHeightTopology

/-! The scalar solution varies continuously in the supremum norm as both
the parameter and the input vary. No uniform Hölder exponent is needed. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open ProfileHomotopy Metric Filter
variable (A : PreparedHolderProblem data) [ConnectedSpace M]

theorem scalar_joint_value_modulus (s : ℝ) (Z : A.Input) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (t : ℝ) (Y : A.Input), dist t s < δ → dist Y Z < δ →
      ∀ q, |(A.scalar t Y).val q - (A.scalar s Z).val q| < ε := by
  obtain ⟨L,hL,uniform⟩ := A.scalar_change_uniform
  obtain ⟨r,hr,changeScalar⟩ := A.scalar_value_at_parameter s Z (ε/2) (half_pos hε)
  obtain ⟨R,hR,changeFactor⟩ := Metric.continuousAt_iff.mp
    (tensorFactor_continuous.continuousAt (x := s)) ((ε/2)/L) (div_pos (half_pos hε) hL)
  refine ⟨min R r,lt_min hR hr,?_⟩
  intro t Y ht hy q
  have d := changeFactor (ht.trans_le (min_le_left _ _))
  rw [Real.dist_eq,lt_div_iff₀ hL] at d
  have one := (uniform t s Y q).trans_lt d
  have two := changeScalar Y (hy.trans_le (min_le_right _ _)) q
  exact (abs_sub_le _ ((A.scalar s Y).val q) _).trans_lt
    ((add_lt_add one two).trans_eq (add_halves _))

local instance compactDomain (B : PreparedHolderProblem data) :
    CompactSpace B.cut := isCompact_iff_compactSpace.mp B.compact

def scalarValues (x : ℝ × A.Input) : C(A.cut,ℝ) :=
  ⟨fun p => (A.scalar x.1 x.2).val p.val,(A.scalar x.1 x.2).regular.continuousOn.domRestrict⟩

theorem continuous_scalarValues : Continuous A.scalarValues := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨r,hr,modulus⟩ := A.scalar_joint_value_modulus x.1 x.2 (ε/2) (half_pos hε)
  refine ⟨r,hr,?_⟩
  intro y close
  rw [Prod.dist_eq,max_lt_iff] at close
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro p
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs]
  exact (modulus y.1 y.2 close.1 close.2 p.val).le

theorem continuous_scalarPath_values :
    Continuous (fun x : ℝ × A.Input => A.scalarValues (timeParameter x.1,x.2)) := by
  have h : Continuous (fun x : ℝ × A.Input => (timeParameter x.1,x.2)) := by
    unfold timeParameter
    fun_prop
  exact A.continuous_scalarValues.comp h

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
