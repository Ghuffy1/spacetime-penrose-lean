import JSPPenrose.BrayHalfPhysical
import JSPPenrose.ConformalHessian

/-! A compact search region containing every compact zero-expansion obstacle in its interior. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfWindowMeas : MeasurableSpace M := borel M
local instance BrayHalfWindowBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {G : SmoothInitialData M} {K : Set M} {s t a d : ℝ}

omit [T2Space M] in
theorem mean_flat (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)
    (hh : mvfderiv (I:=𝓡∂ 3) U p = 0)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) :
    (D.conformal U hu hp).levelMeanCurvature f p =
      (U p ^ 2)⁻¹ * D.levelMeanCurvature f p := by
  have h₀ : D.gradient U p = 0 := (D.gradient_eq_zero_iff U p).mpr hh
  have ha := hp p
  have ht := conformal_speed D hu hp f p
  unfold speed at ht
  rw [SmoothInitialData.levelMeanCurvature,SmoothInitialData.levelMeanCurvature,ht,
    D.conformal_laplacian _ _ _ hf.contMDiffAt,D.conformal_unitGradient,
    D.conformal_hessianTensor _ _ _ hf.contMDiffAt]
  simp only [hh,h₀,zero_apply,map_zero,mul_zero,zero_mul,add_zero,sub_zero,
    map_smul,smul_apply,smul_eq_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

/- A continuous upper barrier tending to zero at an end confines every compact
weakly trapped set, including those meeting both halves. -/
omit [T2Space M] in
theorem wall (D G : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hz : ∀ x, G.secondFundamentalForm x = 0) (hq : 0 < q)
    (hg : TensorDecay 2 q (fun y => c.metricInCoordinates G y - 1))
    (ht : ∀ y : SpatialPoint, r < ‖y‖ → y ∈ c.chart.target)
    (hd : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c d)
    (htr : ∀ x ∈ chartOuterTail c t, ∀ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f →
      0 < G.levelMeanCurvature f x → 0 < D.levelMeanCurvature f x) :
    ∃ R : ℝ, ∀ K : Set M, IsCompact K → ExpansionBound D 0 0 K →
      K ⊆ interior (chartOuterTail c R)ᶜ := by
  let b := max (max 1 r) (max d t)
  have hb : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hab : r ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hdb : d ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have htb : t ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ,hρ,hcond⟩ := chart_radial_condition c G hb
    (fun y hy => ht y (hab.trans_lt hy)) hq hg (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hρ' := hb.trans hρ
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (foliation c ρ) := by
    refine extendEnd_smooth c _ _ (truncated_smooth hρ') (r:=ρ) ?_ (fun _ hy => truncated_low hy)
    exact fun x hx => (hd _ hx).mono fun _ hh hm => hh (tail_mono c (hdb.trans hρ.le) hm)
  refine ⟨ρ+2,fun K hK he x hx => ?_⟩
  obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hF.continuous.continuousOn
  have hlt : foliation c ρ p < radialHeight (ρ+2) := by
    by_contra! hn
    have hxc := foliation_superlevel hρ' hn
    have hρx := (show ρ < ρ+1 by linarith).trans hxc.2
    obtain ⟨hv,hpos⟩ := radial_positive G hz hxc.1 (hρ'.trans hρx) (hcond _ hρx.le)
      (foliation_source hxc)
    have hb' := he.maximum (hi p) hp (hF.contMDiffAt.of_le (by simp)) hv
      (hm.isLocalMaxOn)
    rw [zero_mul,add_zero] at hb'
    exact (htr p (tail_mono c (by linarith only [htb,hρ]) hxc) _ hF hpos).not_ge hb'
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hF.continuous.continuousAt (x:=x)).eventually
    (gt_mem_nhds ((show foliation c ρ x ≤ foliation c ρ p from hm hx).trans_lt hlt))] with y hy ht'
  change foliation c ρ y < radialHeight (ρ+2) at hy
  have hy' := tail_mono c (show ρ+1 ≤ ρ+2 by linarith) ht'
  rw [(foliation_source hy').eq_of_nhds] at hy
  exact (radialHeight_lt (by linarith only [hρ'] : 0 < ρ+2) ht'.2).not_ge hy.le

def Window (D : SmoothInitialData M) (K : Set M) : Prop :=
  IsCompact K ∧ ∀ L : Set M, IsCompact L → ExpansionBound D 0 0 L → L ⊆ interior K

theorem Source.window
    (h : Source D Ω c q a F) (ha : 0 < a)
    (hgeom : PreparedHeightGeometry D c b r R q)
    (hΩ : EndOfHalf Ω c) (hop : ∃ s, Disjoint (chartOuterTail b s) Ω)
    (hz : ∀ x, D.secondFundamentalForm x = 0) :
    ∃ K, Window (h.physical ha) K := by
  obtain ⟨d,hd⟩ := hΩ.proper
  obtain ⟨t,ht⟩ := hop
  have hb : ∀ x ∉ b.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail b R := by
    intro x hx
    by_cases hc : x ∈ c.chart.source
    · filter_upwards [c.chart.open_source.mem_nhds hc] with y hy he
      exact disjoint_left.mp hgeom.disjoint hy he.1
    have he := hgeom.core (show x ∈ (c.chart.source ∪ b.chart.source)ᶜ from not_or.mpr ⟨hc,hx⟩)
    filter_upwards [mem_interior_iff_mem_nhds.mp he] with y hy h'
    exact hy (Or.inr h')
  have hz' : ∀ x, (h.normalized ha).secondFundamentalForm x = 0 :=
    conformal_zero (h.zero ha hz) _ _
  obtain ⟨r',hr'⟩ := wall (h.physical ha) (h.normalized ha) c hgeom.interior hz'
    hgeom.positive_rate (h.normalized_decay ha hΩ hgeom.positive_rate hgeom.first_decay)
    (r:=r) (fun _ hy => hgeom.first_exterior hy.le) hd (t:=d)
    (fun x _ f hf hp => by
      rw [Source.normalized,mean_flat _ _ _ (mvfderiv_const a⁻¹) hf] at hp
      exact pos_of_mul_pos_right hp (by positivity))
  obtain ⟨R',hR'⟩ := wall (h.physical ha) D b hgeom.interior hz
    hgeom.positive_rate hgeom.second_decay (r:=R)
    (fun _ hy => hgeom.second_exterior hy.le) hb (t:=t)
    (fun x hx f hf hp => by
      have hn : x ∉ tsupport F := fun hs => disjoint_left.mp ht hx (h.inside hs)
      have he : factor F =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
        simp [factor,hy]
      have hd' : mvfderiv (I:=𝓡∂ 3) (factor F) x = 0 := by
        rw [mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
      rw [Source.physical,mean_flat _ _ _ hd' hf]
      exact mul_pos (inv_pos.mpr (pow_pos (h.factor_positive ha x) _)) hp)
  refine ⟨twoEndTruncation c b r' R',
    isCompact_twoEndTruncation_of_one_cut c b hgeom.initial hgeom.first_exterior hgeom.second_exterior,
    fun L hL he => ?_⟩
  change L ⊆ interior (chartOuterTail c r' ∪ chartOuterTail b R')ᶜ
  rw [compl_union,interior_inter]
  exact subset_inter (hr' L hL he) (hR' L hL he)

end Diffuse

end JSPPenrose.BrayHalf

