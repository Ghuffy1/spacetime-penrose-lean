import JSPPenrose.AMOuterTrace
import JSPPenrose.InverseMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar derivatives on a graph coordinate patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

abbrev Field := SpatialPoint → ℝ
abbrev Seq := ℕ → Field
abbrev pd := partialDerivative
def grad (f : Field) (p : SpatialPoint) : V₁ := fun i => pd i f p
def hess (f : Field) (p : SpatialPoint) : V₂ := fun i => grad (pd i f) p

def Germ (f : Field) (p : SpatialPoint) : Prop := ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z

variable {p : SpatialPoint} {f g : Field}

theorem Germ.smooth (h : Germ f p) : ContDiffAt ℝ ∞ f p := h.self_of_nhds
theorem Germ.diff (h : Germ f p) : DifferentiableAt ℝ f p := h.smooth.differentiableAt (by simp)
theorem Germ.near (h : Germ f p) : ∀ᶠ z in 𝓝 p, Germ f z := eventually_eventually_nhds.mpr h

theorem Germ.congr (h : Germ f p) (he : f =ᶠ[𝓝 p] g) : Germ g p := by
  filter_upwards [h,eventually_eventually_nhds.mpr he] with z hz hez
  exact hz.congr_of_eventuallyEq (Filter.EventuallyEq.symm hez)

theorem Germ.pdiff (h : Germ f p) (i : I) : Germ (pd i f) p := by
  filter_upwards [h] with z hz
  exact (hz.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem Germ.add (hf : Germ f p) (hg : Germ g p) : Germ (fun z => f z + g z) p := by
  filter_upwards [hf,hg] with z h k using h.add k

theorem Germ.sub (hf : Germ f p) (hg : Germ g p) : Germ (fun z => f z - g z) p := by
  filter_upwards [hf,hg] with z h k using h.sub k

theorem Germ.mul (hf : Germ f p) (hg : Germ g p) : Germ (fun z => f z * g z) p := by
  filter_upwards [hf,hg] with z h k using h.mul k

theorem germ_const (p : SpatialPoint) (r : ℝ) : Germ (fun _ => r) p := by
  exact Eventually.of_forall fun _ => contDiffAt_const

theorem germ_sum {α : Type*} [Fintype α] {f : α → Field} (hf : ∀ i, Germ (f i) p) :
    Germ (fun z => ∑ i, f i z) p := by
  unfold Germ at *
  filter_upwards [eventually_all.mpr hf] with z hz
  exact ContDiffAt.sum fun i _ => hz i

theorem pd_congr (he : f =ᶠ[𝓝 p] g) (i : I) : pd i f =ᶠ[𝓝 p] pd i g :=
  he.fderiv (𝕜:=ℝ) |>.mono fun _ e => congrArg (fun L => L (spatialDirection i)) e

theorem pd_const (a : ℝ) (i : I) (p : SpatialPoint) : pd i (fun _ => a) p = 0 := by
  simp [pd,partialDerivative]

theorem pd_add (hf : Germ f p) (hg : Germ g p) (i : I) :
    pd i (fun z => f z + g z) p = pd i f p + pd i g p := by
  unfold pd partialDerivative
  rw [fderiv_fun_add hf.diff hg.diff]; rfl

theorem pd_sub (hf : Germ f p) (hg : Germ g p) (i : I) :
    pd i (fun z => f z - g z) p = pd i f p - pd i g p := by
  unfold pd partialDerivative
  rw [fderiv_fun_sub hf.diff hg.diff]; rfl

theorem pd_mul (hf : Germ f p) (hg : Germ g p) (i : I) :
    pd i (fun z => f z * g z) p = pd i f p * g p + f p * pd i g p :=
  partialDerivative_mul hf.diff hg.diff i

theorem pd_unary {φ : ℝ → ℝ} {a : ℝ} (hf : Germ f p) (he : HasDerivAt φ a (f p)) (i : I) :
    pd i (fun z => φ (f z)) p = a * pd i f p := by
  have h := he.comp_hasFDerivAt p hf.diff.hasFDerivAt
  unfold pd partialDerivative
  change fderiv ℝ (φ ∘ f) p _ = _
  rw [h.fderiv]
  simp

theorem pd_comm (h : Germ f p) (i j : I) :
    pd i (pd j f) p = pd j (pd i f) p := by
  have hd := (h.smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hs := h.smooth.isSymmSndFDerivAt (by simp) (spatialDirection i) (spatialDirection j)
  unfold pd partialDerivative
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply] using hs

theorem pd_comm_near (h : Germ f p) (i j : I) :
    pd i (pd j f) =ᶠ[𝓝 p] pd j (pd i f) := h.near.mono fun _ h' => pd_comm h' i j

theorem hess_sym (h : Germ f p) : Sym (hess f p) := fun i j => pd_comm h j i

theorem hess_hess (h : Germ f p) (i j k l : I) :
    pd l (pd k (pd j (pd i f))) p = pd j (pd i (pd l (pd k f))) p := by
  rw [(pd_congr (pd_comm_near (h.pdiff i) k j) l).self_of_nhds,
    pd_comm ((h.pdiff i).pdiff k) l j,
    (pd_congr (pd_congr (pd_comm_near h k i) l) j).self_of_nhds,
    (pd_congr (pd_comm_near (h.pdiff k) l i) j).self_of_nhds]

end JSPPenrose.AMOuter.Curvature
