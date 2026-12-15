import JSPPenrose.AMOuterLapJet
import JSPPenrose.AMOuterBochner
import JSPPenrose.AMOuterElementaryJet

/-! Pointwise data on a sequence of graph frames and their orthonormal limits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

abbrev sf (f : Seq) (i j : I) : Seq := der (der f i) j
abbrev Coefficients := I → I → Seq

def center (R : Coefficients) (n : ℕ) : V₂ := fun i j => R i j n 0

def equation (R : Coefficients) (f : Seq) : Seq :=
  fun n z => ∑ i, ∑ j, R i j n z * sf f i j n z

def sqMat (A : V₂) : V₂ := fun i j => d₁ (A i) (A j)
def cubic (A : V₂) : V₂ := fun i j => d₁ (A i) (mv A (A j))

def correction (A : V₂) (i j : I) : V₂ :=
  0 - (ot (A i) (A j) + ot (A j) (A i))

structure Frame (R : Coefficients) (h : Seq) (A : V₂) (T : V₃) : Prop where
  smooth : Reg h
  slope : ∀ i, J₂ (der h i) 0 (A i) (T i)
  metric : ∀ i j, J₂ (R i j) (eye i j) 0 (correction A i j)
  rhs : J₂ (equation R h) 0 0 0

variable {R : Coefficients} {h : Seq} {A : V₂} {T : V₃}

theorem Frame.coeff (F : Frame R h A T) : Coeff (center R) :=
  fun i j => (F.metric i j).val

theorem Frame.curv (F : Frame R h A T) (i j : I) :
    J₁ (sf h i j) (A i j) (T i j) := (F.slope i).derivative j

theorem Frame.sym (F : Frame R h A T) : Sym A := by
  intro i j
  refine tendsto_nhds_unique (F.curv i j).val ((F.curv j i).val.congr' ?_)
  exact F.smooth.mono fun _ hz => pd_comm hz i j

theorem Frame.sym₃ (F : Frame R h A T) : Sym₃ T := by
  constructor
  · intro i j k
    refine tendsto_nhds_unique ((F.curv i j).pdlim k) (((F.curv i k).pdlim j).congr' ?_)
    exact F.smooth.mono fun _ hz => pd_comm (hz.pdiff i) j k
  · intro i j
    ext k
    refine tendsto_nhds_unique ((F.curv i j).pdlim k) (((F.curv j i).pdlim k).congr' ?_)
    exact F.smooth.mono fun _ hz => (pd_congr (pd_comm_near hz i j) k).self_of_nhds

theorem eye_pair (X : V₂) : ∑ i, ∑ j, eye i j * X i j = tr X := by
  rw [tr,d₂_comm]; rfl

theorem Frame.trace (F : Frame R h A T) : tr A = 0 := by
  exact tendsto_nhds_unique (d₂_limit F.coeff (M:=fun n => hess (h n) 0)
    (A:=A) (fun i j => (F.curv i j).val)) F.rhs.val

theorem Frame.trace₃ (F : Frame R h A T) (k : I) : tr (T k) = 0 := by
  have he := J₁.sum fun i => J₁.sum fun j =>
    (F.metric i j).toJ₁.mul (F.curv i j)
  have h0 := tendsto_nhds_unique (he.pdlim k) (F.rhs.pdlim k)
  have ht (i j : I) : T i j k = T k i j := by rw [F.sym₃.1 i j k,F.sym₃.2 i k]
  simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
    mul_zero,zero_add] at h0
  rw [← eye_pair,← h0]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (eye i j * ·) (ht i j).symm

theorem sqMat_sym (A : V₂) : Sym (sqMat A) := fun _ _ => d₁_comm _ _

theorem sqMat_tr (A : V₂) : tr (sqMat A) = d₂ A A := by rw [tr_exp]; rfl

theorem sum_outer {A : V₂} (ha : Sym A) : ∑ i, ot (A i) (A i) = sqMat A := by
  ext i j
  simp only [Finset.sum_apply,ot,Pi.smul_apply,smul_eq_mul,sqMat,d₁]
  exact Finset.sum_congr rfl fun k _ => by rw [ha i k,ha j k]

theorem sqMat_mv {A : V₂} (ha : Sym A) (y : V₁) : mv (sqMat A) y = mv A (mv A y) := by
  ext i
  have h : sqMat A i = mv A (A i) := by ext j; exact d₁_comm _ _
  change d₁ (sqMat A i) y = _
  rw [h,← ha.mv]
  rfl

end JSPPenrose.AMOuter.Curvature
