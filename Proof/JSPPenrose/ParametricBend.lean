import JSPPenrose.ParametricFrame

/-! Symmetry of the covariant derivatives of the parametrized tangents. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {t : E → ℝ} {N : E → V}

def bendTerm (α β : E) (v w : V) : V :=
  (⟪α,v.2⟫ * w.1, ⟪β,v.2⟫ • w.2) + spin α β v w

theorem bendTerm_symm (α β : E) (v w : V) : bendTerm α β v w = bendTerm α β w v := by
  apply Prod.ext
  · simp only [bendTerm,spin,Prod.fst_add]
    ring
  · simp only [bendTerm,spin,Prod.snd_add,real_inner_comm w.2 v.2,mul_comm w.1 v.1]
    abel

theorem param_bend (h : ExteriorPoint m (Y x)) (ht : ContDiffAt ℝ ∞ t x)
    (hy : ContDiffAt ℝ ∞ Y x) (N : E → V) (i j : I) :
    (paramFrame m t Y N).cov i (paramT m t Y j) x =
      (lapseAt m ‖Y x‖ * ∂ᵥ i (∂ᵥ j t) x, sizeAt m ‖Y x‖ • ∂ᵥ i (∂ᵥ j Y) x) +
      bendTerm (timeField m Y x) (spaceField m Y x) (paramT m t Y i x) (paramT m t Y j x) := by
  have hl := (h.lapse_smooth hy).differentiableAt (by simp)
  have ha := (h.size_smooth hy).differentiableAt (by simp)
  have ht' := (space_smooth ht j).differentiableAt (by simp)
  have hy' := (space_smooth hy j).differentiableAt (by simp)
  simp only [paramFrame,SliceFrame.cov,spinFrame,bendTerm,← add_assoc]
  apply congrArg (· + spin (timeField m Y x) (spaceField m Y x) (paramT m t Y i x) (paramT m t Y j x))
  unfold paramT
  rw [space_pair (hl.fun_mul ht') (ha.fun_smul hy'),space_mul hl ht',space_smul ha hy',h.dlapse hy t,h.dsize hy t]
  apply Prod.ext
  · simp only [Prod.fst_add,paramT]
    ring
  · simp only [Prod.snd_add,smul_smul,paramT]
    rw [mul_comm (sizeAt m ‖Y x‖),add_comm]

theorem param_torsion (h : ExteriorPoint m (Y x)) (ht : ContDiffAt ℝ ∞ t x)
    (hy : ContDiffAt ℝ ∞ Y x) (N : E → V) (i j : I) :
    (paramFrame m t Y N).cov i (paramT m t Y j) x =
      (paramFrame m t Y N).cov j (paramT m t Y i) x := by
  rw [param_bend h ht hy,param_bend h ht hy,space_symm ht i j,space_symm hy i j,bendTerm_symm]

end JSPPenrose.RestCorrection
