import JSPPenrose.StripChartInverse

/-! The collar compression is a smooth embedding on the closed half and gives the required open and closed images and compact complementary core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {Ω : Set M} {g : ℝ → ℝ} {κ : ℝ}

variable {A : CollarStrip Ω X} {H : OpenPartialHomeomorph M N}

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) N]
  [ChartedSpace SurfacePoint X]

variable [T2Space M] [CompactSpace X]

theorem SmoothMatch.injective_move (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (p : M) (hp : p ∈ closure Ω) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (A.move g) p) := by
  by_cases ha : p ∈ A.band
  · have hs := (A.mem_iff.mp ha).1
    have he := (a.coord.contMDiffAt (A.e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have hi := A.box (A.move_mem h ha)
    have hu := (a.reverse.contMDiffAt (A.e.open_target.mem_nhds hi)).mdifferentiableAt (by simp)
    have hg := (h.smooth_prod (X:=X)).mdifferentiable (by simp) (A.e p)
    have hv : mfderiv (𝓡∂ 3) (𝓡∂ 3) (A.move g) p =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (A.e.symm ∘ Prod.map g (id : X → X) ∘ A.e) p :=
      (A.move_germ h hp ha).mfderiv_eq
    rw [hv,mfderiv_comp p hu (hg.comp _ he),mfderiv_comp p hg he]
    exact (strip_chart_injective (H:=A.e.symm) a.reverse a.coord hi).comp
      ((h.prod_injective (A.e p)).comp (strip_chart_injective a.coord a.reverse hs))
  have hv : mfderiv (𝓡∂ 3) (𝓡∂ 3) (A.move g) p = mfderiv (𝓡∂ 3) (𝓡∂ 3) (id : M → M) p :=
    (A.move_out_germ ha).mfderiv_eq
  rw [hv,mfderiv_id]
  exact Function.injective_id

theorem SmoothMatch.injective_differential (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (p : M) (hp : p ∈ closure Ω) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H ∘ A.move g) p) := by
  have hs := a.in_region h hp
  rw [mfderiv_comp p ((a.forward.contMDiffAt (H.open_source.mem_nhds hs)).mdifferentiableAt
    (by simp)) ((a.smooth_move h p hp).mdifferentiableAt (by simp))]
  exact (strip_chart_injective a.forward a.backward hs).comp (a.injective_move h p hp)

variable [T2Space N]

theorem SmoothMatch.embedding (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (ho : IsOpen Ω) : HalfEmbedding Ω (H ∘ A.move g) :=
  ⟨a.injective h,a.smooth h,a.injective_differential h,a.opens h,a.closes h,
    fun _ hp => a.inside _ (a.in_region h (subset_closure hp)),a.compact_core h ho⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
