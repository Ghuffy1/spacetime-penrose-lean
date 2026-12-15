import JSPPenrose.StripCompression

/-! The vertical coordinate covector is bounded on the whole compact collar, with no uniformity required as the collar parameters vary. -/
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

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ N]
  {data : SmoothInitialData M} {base : SmoothInitialData N} {p : M}

theorem strip_differential_bound (data : SmoothInitialData M) {K : Set M} (hk : IsCompact K)
    {f : M → ℝ} (hf : ∀ x ∈ K, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f x) :
    ∃ C > (0:ℝ), ∀ p ∈ K, ∀ v : SpatialTangent p,
      |mvfderiv (I:=𝓡∂ 3) f p v| ≤ C * data.tangentNorm p v := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have h : ContinuousOn (fun p => data.tangentNorm p (data.gradient f p)) K := by
    intro p hp
    have hg := data.gradient_smooth (hf p hp)
    exact (hg.inner_bundle hg).continuousAt.sqrt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.bddAbove_image h
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro p hp v
  have hu : data.tangentNorm p (data.gradient f p) ≤ max C 1 :=
    (hC (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (data.tangentNorm_nonneg p v))
  rw [← data.gradient_pairing,data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm]
  exact abs_real_inner_le_norm (data.gradient f p) v

variable [CompactSpace X]

omit [IsManifold (𝓡∂ 3) ∞ N] in
theorem SmoothMatch.vertical_bound (a : SmoothMatch A H) (data : SmoothInitialData M) :
    ∃ C > (0:ℝ), ∀ x : ℝ × X, x.1 ∈ Icc (-A.B) A.d → ∀ v : ℝ × SurfacePoint,
      |v.1| ≤ C * stripNorm data A.e.symm x v := by
  let f := Prod.fst ∘ A.e
  have hf : ∀ p ∈ A.band, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f p := fun _ hp =>
    (a.coord.contMDiffAt (A.e.open_source.mem_nhds (A.mem_iff.mp hp).1)).fst
  obtain ⟨C,hC,h⟩ := strip_differential_bound data A.compact hf
  refine ⟨C,hC,?_⟩
  intro x hx v
  have h' : x ∈ Icc (-A.B) A.d ×ˢ (univ : Set X) := ⟨hx,mem_univ _⟩
  have he := A.box h'
  have hp : A.e.symm x ∈ A.band := mem_image_of_mem _ h'
  have ht := (hf _ hp).mdifferentiableAt (by simp)
  have hu := (a.reverse.contMDiffAt (A.e.open_target.mem_nhds he)).mdifferentiableAt (by simp)
  have heq : f ∘ A.e.symm =ᶠ[𝓝 x] Prod.fst :=
    (A.e.open_target.eventually_mem he).mono fun _ hy => congrArg Prod.fst (A.e.right_inv hy)
  have hv : mfderiv 𝓟₃ 𝓘(ℝ,ℝ) (f ∘ A.e.symm) x = mfderiv 𝓟₃ 𝓘(ℝ,ℝ) Prod.fst x :=
    heq.mfderiv_eq
  rw [mfderiv_comp x ht hu,mfderiv_fst] at hv
  have hz : mvfderiv (I:=𝓡∂ 3) f (A.e.symm x)
      (mfderiv 𝓟₃ (𝓡∂ 3) A.e.symm x v) = v.1 := congrArg (fun L => L v) hv
  exact (congrArg abs hz.symm).trans_le (h _ hp _)

end JSPPenrose.FixedProfileJet.ExhaustionData
