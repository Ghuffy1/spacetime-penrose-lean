import JSPPenrose.ConeIterate

/-! An explicit formula for recovering the second differential of a metric pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Dual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ
abbrev Triple (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
abbrev Lin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Second (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] E

namespace Instances
scoped instance normDual : NormedAddCommGroup (Dual E) := inferInstance
scoped instance spaceDual : NormedSpace ℝ (Dual E) := inferInstance
scoped instance groupDual : AddCommGroup (Dual E) := (normDual : NormedAddCommGroup (Dual E)).toAddCommGroup
scoped instance topoDual : IsTopologicalAddGroup (Dual E) := inferInstance
scoped instance normForm : NormedAddCommGroup (Form E) := inferInstance
scoped instance spaceForm : NormedSpace ℝ (Form E) := inferInstance
scoped instance groupForm : AddCommGroup (Form E) := (normForm : NormedAddCommGroup (Form E)).toAddCommGroup
scoped instance topoForm : IsTopologicalAddGroup (Form E) := inferInstance
scoped instance normLin : NormedAddCommGroup (Lin E) := inferInstance
scoped instance spaceLin : NormedSpace ℝ (Lin E) := inferInstance
scoped instance groupLin : AddCommGroup (Lin E) := (normLin : NormedAddCommGroup (Lin E)).toAddCommGroup
scoped instance topoLin : IsTopologicalAddGroup (Lin E) := inferInstance
scoped instance normTriple : NormedAddCommGroup (Triple E) := inferInstance
scoped instance spaceTriple : NormedSpace ℝ (Triple E) := inferInstance
scoped instance groupTriple : AddCommGroup (Triple E) := (normTriple : NormedAddCommGroup (Triple E)).toAddCommGroup
scoped instance topoTriple : IsTopologicalAddGroup (Triple E) := inferInstance
scoped instance normSecond : NormedAddCommGroup (Second E) := inferInstance
scoped instance spaceSecond : NormedSpace ℝ (Second E) := inferInstance
scoped instance groupSecond : AddCommGroup (Second E) := (normSecond : NormedAddCommGroup (Second E)).toAddCommGroup
scoped instance topoSecond : IsTopologicalAddGroup (Second E) := inferInstance
end Instances
open scoped Instances

def transpose (A : Lin E) : Dual E →L[ℝ] Dual E := (compL ℝ E E ℝ).flip A

def pull1 (A : Lin E) : Form E →L[ℝ] Form E := (compL ℝ E E (E →L[ℝ] ℝ)).flip A

def transport (A : Lin E) : Form E →L[ℝ] Form E :=
  (compL ℝ E (Dual E) (Dual E) (transpose A)).comp (pull1 A)

def exchange (T : Triple E) : Triple E :=
  ((flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp T.flip

def tFlip (T : Triple E) : Triple E := T.flip

def shift (A : Lin E) (T : Triple E) : Triple E := (transport A).comp T

def lower (T : Triple E) : Triple E := (1/2 : ℝ) • (T + tFlip T - exchange T)

def recover (G : Form E) (dG dB : Triple E) (A : Lin E) : Second E :=
  (compL ℝ E (Dual E) E (A.comp G.inverse)).comp
    (lower (dG - shift A dB))

lemma lower_apply (T : Triple E) (u v w : E) :
    lower T u v w = (T u v w + T v u w - T w u v) / 2 := by
  simp only [lower,smul_apply,add_apply,sub_apply,smul_eq_mul]
  change (1/2:ℝ)*(T u v w + T v u w - T w u v) = _
  ring

lemma recover_apply (G : Form E) (dG dB : Triple E) (A : Lin E) (u v : E) :
    recover G dG dB A u v = A (G.inverse (lower (dG - shift A dB) u v)) := rfl

lemma transport_apply (A : Lin E) (H : Form E) (u v : E) :
    transport A H u v = H (A u) (A v) := rfl

lemma recover_zero (G : Form E) (dG : Triple E) (A : Lin E) (u v : E) :
    recover G dG 0 A u v = A (G.inverse (lower dG u v)) := by
  rw [recover_apply, show shift A 0 = 0 from comp_zero _,sub_zero]

theorem recover_eq [FiniteDimensional ℝ E] (G B : Form E) (dG dB : Triple E)
    (A : Lin E) (H : Second E) (hg : G.IsInvertible) (hs : ∀ u v, B u v = B v u)
    (hi : ∀ u v, G u v = B (A u) (A v))
    (hh : ∀ u v, H u v = H v u)
    (hd : ∀ u v w, dG u v w =
      dB u (A v) (A w) + B (H u v) (A w) + B (A v) (H u w)) :
    H = recover G dG dB A := by
  have ha : Function.Injective A := by
    intro u v huv
    apply hg.injective
    ext w
    rw [hi,hi,huv]
  have hu : Function.Surjective A := LinearMap.injective_iff_surjective.mp
    (show Function.Injective A.toLinearMap from ha)
  ext u v
  rw [recover_apply]
  obtain ⟨z,hz⟩ := hu (H u v)
  conv => lhs; rw [← hz]
  apply congrArg A
  symm
  apply hg.inverse_apply_eq.mpr
  ext w
  rw [lower_apply,hi,hz]
  simp only [sub_apply,shift,comp_apply,transport_apply,hd]
  rw [hh v u,hh w u,hh w v,hs (H u w)]
  ring

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
