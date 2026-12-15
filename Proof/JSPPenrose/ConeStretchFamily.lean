import JSPPenrose.ConeIterate

/-! A directed family of outward dilations smooth and injective on every fixed compact set eventually. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

abbrev Index (M : Type u) [TopologicalSpace M] := Compacts M × ℕ

def time (i : Index M) : ℝ := (i.2 : ℕ)
def growth (i : Index M) := Real.exp (time i)
omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
lemma growth_pos (i : Index M) : 0 < growth i := Real.exp_pos _

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
lemma growth_limit : Tendsto (growth (M := M)) atTop atTop := by
  have ht : Tendsto (fun i : Index M => i.2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact (eventually_ge_atTop ((⊥ : Compacts M),n)).mono fun _ h => h.2
  exact Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

def family (i : Index M) : M → M :=
  (D.stretch i.1.isCompact (t := time i) (by unfold time; positivity)).choose

theorem family_good {K : Set M} (hK : IsCompact K) :
    ∀ᶠ i : Index M in atTop,
      (∀ x ∈ K, D.Scales (D.family i) (time i) x) ∧ InjOn (D.family i) K := by
  let A : Compacts M := ⟨K,hK⟩
  filter_upwards [eventually_ge_atTop (A,(0:ℕ))] with i hi
  have hsub : K ⊆ i.1 := hi.1
  have he := (D.stretch i.1.isCompact (t := time i) (by unfold time; positivity)).choose_spec
  exact ⟨fun _ h => he.1 _ (hsub h),he.2.mono hsub⟩

lemma family_near (p : M) :
    ∀ᶠ z in (atTop : Filter (Index M)) ×ˢ 𝓝 p, D.Scales (D.family z.1) (time z.1) z.2 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hp⟩ := exists_compact_mem_nhds p
  exact Filter.Eventually.prod_mk (D.family_good hK) (show ∀ᶠ x in 𝓝 p, x ∈ K from hp)
    |>.mono fun z hz => hz.1.1 _ hz.2

lemma escape (p : M) :
    Tendsto (fun z : Index M × M => D.R (D.family z.1 z.2)) (atTop ×ˢ 𝓝 p) atTop := by
  have ht : Tendsto (fun z : Index M × M => growth z.1) (atTop ×ˢ 𝓝 p) atTop :=
    growth_limit.comp tendsto_fst
  have hc : Tendsto (fun z : Index M × M => D.R z.2) (atTop ×ˢ 𝓝 p) (𝓝 (D.R p)) :=
    D.smooth.continuous.continuousAt.tendsto.comp tendsto_snd
  exact (ht.atTop_mul_pos (D.base.trans_lt (D.lt p)) hc).congr'
    ((D.family_near p).mono fun _ h => h.2.1.symm)

end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
