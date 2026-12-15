import JSPPenrose.ExteriorRay

/-! Limit rules for the finite contractions in the normalized system. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem entry {A : ℕ → CovariantTensor} {B : CovariantTensor}
    (h : Tendsto A atTop (𝓝 B)) (j k : SpatialIndex) :
    Tendsto (fun i => A i j k) atTop (𝓝 (B j k)) :=
  ((tensorEntryMap j k).continuous.tendsto B).comp h

theorem tensor_limit {A : ℕ → CovariantTensor} {B : CovariantTensor}
    (h : ∀ j k, Tendsto (fun i => A i j k) atTop (𝓝 (B j k))) :
    Tendsto A atTop (𝓝 B) := by
  change Tendsto (fun i j k => A i j k) atTop (𝓝 (fun j k => B j k))
  exact tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (h j))

theorem clm_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℕ → E →L[ℝ] F} {B : E →L[ℝ] F}
    {v : ℕ → E} {p : E} (h : Tendsto A atTop (𝓝 B)) (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun i => A i (v i)) atTop (𝓝 (B p)) := by
  have c : Continuous (fun y : (E →L[ℝ] F) × E => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (c.tendsto _).comp (h.prodMk_nhds hv)

theorem pair_limit {A : ℕ → CovariantTensor} {B : CovariantTensor}
    {v : ℕ → CartesianPoint} {p : CartesianPoint}
    (h : Tendsto A atTop (𝓝 B)) (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun i => pair (A i) (v i) (v i)) atTop (𝓝 (pair B p p)) := by
  unfold pair
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    ((entry h j k).mul (hv.apply_nhds j)).mul (hv.apply_nhds k)

theorem sum_zero {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    (h : ∀ i, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, f i n) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (a:=fun _ => (0:ℝ)) Finset.univ (fun i _ => h i)

def Converges (f : ℕ → ℝ) : Prop := ∃ b, Tendsto f atTop (𝓝 b)

variable {f g : ℕ → ℝ}

theorem Converges.add (h : Converges f) (k : Converges g) :
    Converges (fun i => f i + g i) := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := k
  exact ⟨_,hf.add hg⟩

theorem Converges.sub (h : Converges f) (k : Converges g) :
    Converges (fun i => f i - g i) := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := k
  exact ⟨_,hf.sub hg⟩

theorem Converges.mul (h : Converges f) (k : Converges g) :
    Converges (fun i => f i * g i) := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := k
  exact ⟨_,hf.mul hg⟩

theorem Converges.congr (h : Converges f) (e : f =ᶠ[atTop] g) : Converges g :=
  h.imp fun _ t => t.congr' e

theorem Converges.sum {ι : Type*} [Fintype ι] {u : ι → ℕ → ℝ}
    (h : ∀ i, Converges (u i)) : Converges (fun n => ∑ i, u i n) := by
  unfold Converges at h
  choose w hw using h
  exact ⟨_,tendsto_finsetSum _ fun i _ => hw i⟩

end JSPPenrose.FixedProfileJet.Exterior
