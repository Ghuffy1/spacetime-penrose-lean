import JSPPenrose.ExteriorQuadraticScale
import JSPPenrose.ExteriorCoefficients

/-! Continuity of the volume-weighted quadratic source for arbitrary limits of the normalized second derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

def full (s : State) (v : CartesianPoint) (H : CovariantTensor) : Input :=
  (s.2.1,v,s.2.2,H)

def energy (n : ℝ) (hn : 0 < n) (s : State) (v : CartesianPoint) (H : CovariantTensor) :=
  vol s * (conformalWeight s.1⁻¹ n hn (reduced s) * quadratic s.1⁻¹ 0 n hn (full s v H))

abbrev EnergyPoint := State × CartesianPoint × CovariantTensor

theorem energy_smooth (n : ℝ) (hn : 0 < n) (t : ℝ) (v : CartesianPoint) (H : CovariantTensor) :
    ContDiffAt ℝ ∞ (fun p : EnergyPoint => energy n hn p.1 p.2.1 p.2.2) (flat t,v,H) := by
  let j := fun p : EnergyPoint => full p.1 p.2.1 p.2.2
  let g := fun p : EnergyPoint => p.1.1
  let i := fun p : EnergyPoint => (g p)⁻¹
  let p : EnergyPoint := (flat t,v,H)
  have hf : ContDiffAt ℝ ∞ (fun y : EnergyPoint => y.1) p := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun y : EnergyPoint => y.2) p := contDiffAt_snd
  have hj : ContDiffAt ℝ ∞ j p :=
    hf.snd.fst.prodMk (hs.fst.prodMk (hf.snd.snd.prodMk hs.snd))
  have pos : ∀ᶠ y in 𝓝 p, 0 ≤ (j y).2.2.1 ⬝ᵥ (i y *ᵥ (j y).2.2.1) := by
    filter_upwards [(continuous_fst.tendsto p).eventually (inverse_positive t)] with y hy using hy _
  have h := (density_fields_contDiffAt (vol ∘ Prod.fst) g i (fun _ => 0) j n hn 0 1 0 0 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ((vol_smooth t).comp p hf)
    hf.fst (inv_smooth (g:=g) hf.fst (by simp [g,p,flat])) contDiffAt_const hj pos contDiffAt_const contDiffAt_const
    contDiffAt_const contDiff_const).2.2
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  simp only [scalarLoad,sub_zero,min_eq_left (by norm_num : (1:ℝ)≤4),one_mul,mul_zero,
    zero_mul,zero_div,add_zero,Function.comp_apply]
  rfl

theorem energy_limit {ι : Type*} {l : Filter ι} (n : ℝ) (hn : 0 < n)
    {s : ι → State} {v : ι → CartesianPoint} {H : ι → CovariantTensor}
    {t : ℝ} {p : CartesianPoint} {A : CovariantTensor}
    (hs : Tendsto s l (𝓝 (flat t))) (hv : Tendsto v l (𝓝 p)) (hH : Tendsto H l (𝓝 A)) :
    Tendsto (fun i => energy n hn (s i) (v i) (H i)) l (𝓝 (energy n hn (flat t) p A)) := by
  have h := (energy_smooth n hn t p A).continuousAt.tendsto.comp (hs.prodMk_nhds (hv.prodMk_nhds hH))
  simpa only [Function.comp_def] using h

end JSPPenrose.FixedProfileJet.Exterior
