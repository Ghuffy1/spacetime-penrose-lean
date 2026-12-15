import JSPPenrose.ExteriorCurrentPositive
import JSPPenrose.ExteriorNoEscape

/-! Quantitative energy control follows by compactness of the normalized jets including the rescaled height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def currentGood (D : Parameters) (U : Fields) (x : SpatialPoint) (k b : ℝ) : Prop :=
  k⁻¹ * D.charge U x < spatialDivergence (D.current U) x + b^2

theorem current_subsequence {D : Parameters} {u : ℕ → Fields} {x : ℕ → SpatialPoint}
    {φ : ℕ → ℕ} {b k : ℕ → ℝ} (R : Ray D)
    (P : Fields → SpatialPoint → ℝ → ℝ → Prop)
    (hu : R.u = u ∘ φ) (hx : R.x = x ∘ φ)
    (h : ∀ᶠ i in atTop, P (R.u i) (R.x i) ((k ∘ φ) i) ((b ∘ φ) i)) :
    ∃ i, P (u i) (x i) (k i) (b i) := by
  rw [hu,hx] at h
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨φ i,hi⟩

theorem some_energy_good {D : Parameters} {u : ℕ → Fields} {x : ℕ → SpatialPoint} {m b : ℕ → ℝ}
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hb : ∀ i, 0 < b i) (hm : Tendsto m atTop atTop)
    (hxm : ∀ i, m i = ‖x i‖) {z : ℝ}
    (hv : Tendsto (fun i => m i * (u i).z (x i)) atTop (𝓝 z))
    (hzero : Tendsto (fun i => (u i).z (x i)) atTop (𝓝 0))
    (hsol : ∀ᶠ i in atTop, D.Solves (u i) (x i))
    {C : ℝ} (hz : ∀ i, |(u i).z (x i)| ≤ C)
    (hg : Tendsto (fun i => (u i).g (x i)) atTop (𝓝 1))
    (hdf : Tendsto (fun i => grad (u i).f (x i)) atTop (𝓝 0))
    (hf : Tendsto (fun i => (b i)⁻¹ * (u i).f (x i)) atTop (𝓝 0))
    (h1 : Tendsto (fun i => (b i)⁻¹ • grad (u i).f (x i)) atTop (𝓝 0))
    (h2 : Tendsto (fun i => ((b i)⁻¹)^2 • grad (u i).f (x i)) atTop (𝓝 0))
    (hw : Tendsto (fun i => m i • grad (u i).f (x i)) atTop (𝓝 0))
    (hdg : Tendsto (fun i => (b i)⁻¹ • fderiv ℝ (u i).g (x i)) atTop (𝓝 0))
    (hc : ∀ k j l, Tendsto (fun i => gamma (u i).g (x i) k j l) atTop (𝓝 0))
    (hc1 : ∀ k j l, Tendsto (fun i => (b i)⁻¹ * gamma (u i).g (x i) k j l) atTop (𝓝 0))
    (hc2 : ∀ v k j l,
      Tendsto (fun i => (b i)⁻¹ * partialD v (fun y => gamma (u i).g y k j l) (x i)) atTop (𝓝 0))
    (hq : Tendsto (fun i => (u i).q (x i) / (b i)^2) atTop (𝓝 0))
    (hr : Tendsto (fun i => (u i).r (x i)) atTop (𝓝 0)) :
    ∃ i, currentGood D (u i) (x i) (k i) (b i) := by
  let a := fun i => scaleJet (b i) (hess (u i).f (x i)) (grad (u i).z (x i))
  obtain ⟨φ,inc,t,e,T,p,ht,he,hT,hp,hn⟩ := capture (u:=u) (x:=x) hb hz
  have h : Scaling a b φ e := ⟨hb,inc,he⟩
  have lt := inc.tendsto_atTop
  let R : Ray D := {
    u := u ∘ φ
    x := x ∘ φ
    a := a ∘ φ
    m := m ∘ φ
    t := t
    T := T
    p := p
    solves := lt.eventually hsol
    large := hm.comp lt
    state := (hg.comp lt).prodMk_nhds (ht.prodMk_nhds (hdf.comp lt))
    zgrad := hp
    fhess := hT
    fsmall := h.scalar hf
    first := h.small (f:=fun i => grad (u i).f (x i)) h1
    second := h.square (f:=fun i => grad (u i).f (x i)) h2
    weighted := hw.comp lt
    metric := h.small (f:=fun i => fderiv ℝ (u i).g (x i)) hdg
    christ := fun k j l => (hc k j l).comp lt
    small := fun k j l => h.scalar (hc1 k j l)
    dchrist := fun v k j l => h.scalar (hc2 v k j l)
    qzero := h.weight hq
    rzero := hr.comp lt }
  have ht0 : t = 0 := tendsto_nhds_unique ht (hzero.comp lt)
  refine current_subsequence (φ:=φ) (b:=b) (k:=k) (u:=u) (x:=x) R (currentGood D) rfl rfl ?_
  exact R.current_good (z:=z) (e:=e) (b:=b ∘ φ) (k:=k ∘ φ) ht0 (fun i => hxm (φ i))
    (hv.comp lt) he hn (hk.comp lt)

end JSPPenrose.FixedProfileJet.Exterior
