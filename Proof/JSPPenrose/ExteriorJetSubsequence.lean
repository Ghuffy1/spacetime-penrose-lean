import JSPPenrose.ExteriorJetControl
import JSPPenrose.ExteriorCurrentCompact

/-! The bounded rescaled jets give a good index for every escaping sequence of fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def jetGood (D : Parameters) (U : Fields) (x : SpatialPoint) (k b : ℝ) : Prop :=
  JetBound (D.A U) U.f U.z x k b

theorem some_jet_good {D : Parameters} {u : ℕ → Fields} {x : ℕ → SpatialPoint} {m b : ℕ → ℝ}
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hb : ∀ i, 0 < b i) (hm : Tendsto m atTop atTop)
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
    ∃ i, jetGood D (u i) (x i) (k i) (b i) := by
  let a := fun i => scaleJet (b i) (hess (u i).f (x i)) (grad (u i).z (x i))
  obtain ⟨φ,inc,t,e,T,p,ht,he,hT,hp,_⟩ := capture (u:=u) (x:=x) hb hz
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
  refine current_subsequence (φ:=φ) (b:=b) (k:=k) (u:=u) (x:=x) R (jetGood D) rfl rfl ?_
  exact R.jet_bounds (b:=b ∘ φ) (K:=k ∘ φ) (hk.comp lt) (fun i => hb (φ i)) (fun _ => rfl)

end JSPPenrose.FixedProfileJet.Exterior
