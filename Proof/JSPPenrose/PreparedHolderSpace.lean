import JSPPenrose.PreparedDirichletNorm
import JSPPenrose.CutHolderLinear
import JSPPenrose.PreparedHolderTerminal

/-! The continuation space uses the intrinsic C¹ norm. Each member has
a positive local Hölder exponent, which can vary between members. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open ChartComparison
variable (A : PreparedHolderProblem data)

def prescriptions : Submodule ℝ A.Field where
  carrier := {f | CutChartGradientHolder A.cut f.val}
  zero_mem' := (zeroPrescription A.cut).property.holder
  add_mem' := fun {f g} hf hg => CutChartGradientHolder.add hf hg f.regular g.regular
  smul_mem' := fun c f hf => CutChartGradientHolder.smul hf f.regular c

abbrev Input := ↥A.prescriptions

def encode (Z : A.Space) : A.Input :=
  ⟨(show A.Field from ⟨Z.val,Z.property.regular,Z.property.off⟩),Z.property.holder⟩

def decode (Z : A.Input) : A.Space :=
  ⟨Z.val.val,Z.val.regular,Z.val.off,Z.property⟩

@[simp] theorem decode_encode (Z : A.Space) : A.decode (A.encode Z) = Z := rfl
@[simp] theorem encode_decode (Z : A.Input) : A.encode (A.decode Z) = Z := rfl
@[simp] theorem decode_zero : A.decode 0 = zeroPrescription A.cut := rfl

variable [ConnectedSpace M]

def scalar (s : ℝ) (Z : A.Input) : A.Field :=
  ⟨A.first s (A.decode Z),((A.solve_spec s (A.decode Z)).regular.of_le (by norm_num)),
    (A.solve_spec s (A.decode Z)).off⟩

def nextField (s : ℝ) (Z : A.Input) : A.Input := A.encode (A.update s (A.decode Z))

theorem nextField_eq_self (s : ℝ) (Z : A.Input) :
    A.nextField s Z = Z ↔ A.update s (A.decode Z) = A.decode Z :=
  ⟨fun h => congrArg A.decode h,fun h => congrArg A.encode h⟩

theorem nextField_four (Z : A.Input) : A.nextField 4 Z = 0 :=
  congrArg A.encode (A.update_four (A.decode Z))

theorem coupled_cut (s : ℝ) (Z : A.Input) (fixed : A.nextField s Z = Z) :
    RegularVariationalCut (ProfileHomotopy.dataAt data s)
      (A.input s (A.scalar s Z).val Z.val.val) A.cut :=
  A.regular_variational_cut_of_fixed s (A.decode Z) ((A.nextField_eq_self s Z).mp fixed)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
