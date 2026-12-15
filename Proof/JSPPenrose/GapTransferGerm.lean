import JSPPenrose.GapTransferLimit

/-! The two strict tests hold in a neighborhood of each zero-scale parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {B : CovariantTensor} {d s l k : ℝ} {K : TensorField} {f : SpatialPoint → ℝ}
open AsymptoticEnd


open Elliptic CoupledWarp
variable {ι : Type*} {μ : Filter ι} {X Y' N : ι → SpatialPoint} {V : ι → CartesianPoint}
    {W : ι → CovariantTensor} {E F : ι → ℝ}

abbrev ContactParam := SpatialPoint × SpatialPoint × CovariantTensor × ℝ × ℝ × CartesianPoint

def scaleParam (z : ContactParam × ℝ) : ℝ := z.2 * z.1.2.2.2.2.1
def factorParam (z : ContactParam × ℝ) : ℝ := 1 + scaleParam z * z.1.2.2.2.1
def centerParam (z : ContactParam × ℝ) : SpatialPoint :=
  z.1.1 + (z.2 * z.1.2.2.2.2.1^2) • z.1.2.1
def linearParam (z : ContactParam × ℝ) := stepMatrix z.1.2.2.1 (scaleParam z)

def transferGood (g K : TensorField) (s l k D : ℝ) : Set (ContactParam × ℝ) :=
  {z | 0 < factorParam z ∧ l < transferValue g K s k z.1.1 (centerParam z) z.1.2.1
     (linearParam z) (factorParam z) (z.2 * D) z.1.2.2.2.2.2}

theorem transfer_germ (hg : ContDiffAt ℝ ∞ g x) (hp : (g x).PosDef)
    (hk : ContinuousAt K x) (s D : ℝ) (hl : l < k) (h : v ≠ 0) (n : SpatialPoint)
    (Q : CovariantTensor) (a r : ℝ) :
    ((x,n,Q,a,r,v),0) ∈ interior (transferGood g K s l k D) := by
  let z : ContactParam × ℝ := ((x,n,Q,a,r,v),0)
  have ha : Tendsto factorParam (𝓝 z) (𝓝 1) := by
    simpa [z,factorParam,scaleParam] using (show Continuous factorParam by unfold factorParam scaleParam; fun_prop).tendsto z
  have hy : Tendsto centerParam (𝓝 z) (𝓝 x) := by
    simpa [z,centerParam] using (show Continuous centerParam by unfold centerParam; fun_prop).tendsto z
  have hw : Tendsto linearParam (𝓝 z) (𝓝 1) := by
    simpa [z,linearParam,stepMatrix,scaleParam] using
      (show Continuous linearParam by unfold linearParam stepMatrix scaleParam; fun_prop).tendsto z
  have hd : Tendsto (fun p : ContactParam × ℝ => p.2 * D) (𝓝 z) (𝓝 0) := by
    simpa only [z,zero_mul] using (show Continuous (fun p : ContactParam × ℝ => p.2 * D) by fun_prop).tendsto z
  have hx := continuous_fst.fst.tendsto z
  have hn := continuous_fst.snd.fst.tendsto z
  have hv := continuous_fst.snd.snd.snd.snd.snd.tendsto z
  have ht := transfer_limit hg hp hk s k h hx hy hn hw ha hd hv
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one),ht.eventually (lt_mem_nhds hl)] with p h1 h2
  exact ⟨h1,h2⟩

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
