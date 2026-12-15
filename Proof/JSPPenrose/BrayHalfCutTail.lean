import JSPPenrose.BrayHalfDeform

/-! Local compact support control and integrable Dirichlet tails. -/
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

local instance BrayHalfCutTailMeas : MeasurableSpace M := borel M
local instance BrayHalfCutTailBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g : M → ℝ} {ε : ℝ} {K : Set M}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem compact_tail [SigmaCompactSpace M] {μ : Measure M}
    (hw : Integrable w μ) (hε : 0 < ε) : ∃ K : Set M, IsCompact K ∧
      ∫ x in Kᶜ, w x ∂μ < ε := by
  have h := tendsto_setIntegral_of_antitone (s:=fun n => (compactCovering M n)ᶜ)
    (fun n => (isCompact_compactCovering M n).isClosed.measurableSet.compl)
    (fun _ _ h => compl_subset_compl.mpr (compactCovering_subset M h))
    ⟨0,hw.integrableOn⟩
  rw [← compl_iUnion,iUnion_compactCovering,compl_univ,setIntegral_empty] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨_,isCompact_compactCovering M n,hn⟩

theorem compact_cut [SigmaCompactSpace M] (hk : IsCompact K) :
    ∃ ρ : M → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
      (∀ x, ρ x ∈ Icc (0:ℝ) 1) ∧ ∀ x ∈ K, ρ x = 1 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,hsub⟩ := exists_compact_superset hk
  obtain ⟨ρ,he,hz,hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    hk.isClosed hsub (n := (⊤ : ℕ∞))
  refine ⟨ρ,ρ.property.continuous,?_,hρ,he.self_of_nhdsSet⟩
  exact hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun x hx => Classical.byContradiction fun hn => hx (hz x hn)) hL.isClosed)

def Away (D : SmoothInitialData M) (Ω : Set M) (U g : M → ℝ) : Prop :=
  ∀ w : M → ℝ, Continuous w → HasCompactSupport w →
    tsupport w ⊆ tsupport (speed D g) → Controlled D Ω U w

omit [T2Space M] in
theorem tsupport_speed (D : SmoothInitialData M) (g : M → ℝ) :
    tsupport (speed D g) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (speed_zero D (a:=0) (notMem_tsupport_iff_eventuallyEq.mp hn))

theorem away_of_control (hg : tsupport g ⊆ Ω \ K)
    (hc : ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ω \ K →
      Controlled D Ω U w) : Away D Ω U g :=
  fun _ hw hk hs => hc _ hw hk (hs.trans ((tsupport_speed D g).trans hg))

def energy (D : SmoothInitialData M) (g : M → ℝ) : ℝ := ∫ x, speed D g x ^ 2 ∂D.volume

def FiniteEnergy (D : SmoothInitialData M) (g : M → ℝ) : Prop :=
  Integrable (fun x => speed D g x ^ 2) D.volume

theorem Away.approx [SigmaCompactSpace M] (h : Away D Ω U g)
    (hg : Cutoff Ω g) (he : FiniteEnergy D g) (hε : 0 < ε) :
    ∃ w e : M → ℝ, Controlled D Ω U w ∧ (∀ x, 0 ≤ w x) ∧ Integrable e D.volume ∧
      (∫ x, e x ∂D.volume) < ε ∧
      ∀ x, w x ≤ speed D g x ∧ (speed D g x - w x) ^ 2 ≤ e x := by
  obtain ⟨K,hK,hk⟩ := compact_tail he hε
  obtain ⟨ρ,hρ,hρ',hb,hone⟩ := compact_cut hK
  have hm := hK.isClosed.measurableSet.compl
  refine ⟨fun x => ρ x * speed D g x,Kᶜ.indicator (fun x => speed D g x ^ 2),
    h _ (hρ.mul (D.defining_gradient_norm_continuous _ hg.smooth)) hρ'.mul_right ?_,
    fun _ => mul_nonneg (hb _).1 (speed_nonneg _ _ _),he.indicator hm,?_,fun x => ?_⟩
  · apply closure_mono
    exact fun _ hx h₀ => hx (mul_eq_zero_of_right _ h₀)
  · rwa [integral_indicator hm]
  have h₀ := speed_nonneg D g x
  have h₁ := mul_le_of_le_one_left h₀ (hb x).2
  refine ⟨h₁,?_⟩
  dsimp only
  by_cases hx : x ∈ K
  · rw [hone x hx,one_mul,sub_self,indicator_of_notMem (notMem_compl_iff.mpr hx)]
    norm_num
  rw [indicator_of_mem (mem_compl hx)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_self _ (mul_nonneg (hb x).1 h₀)) _
end Diffuse

end JSPPenrose.BrayHalf

