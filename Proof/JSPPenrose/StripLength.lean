import JSPPenrose.CollarHalfEmbedding

/-! Evaluation of the ambient lengths before and after compression using the two product pullbacks. -/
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

def stripNorm (data : SmoothInitialData M) (f : ℝ × X → M) (x : ℝ × X)
    (v : ℝ × SurfacePoint) :=
  data.tangentNorm (f x) (mfderiv 𝓟₃ (𝓡∂ 3) f x v)

theorem strip_cast_norm (data : SmoothInitialData M) {u v : M} (he : u = v)
    (w : SpatialTangent v) :
    data.tangentNorm u (tangentSpaceCast (𝓡∂ 3) v u w) = data.tangentNorm v w := by
  subst u
  rfl

omit [IsManifold (𝓡∂ 3) ∞ N] in
theorem SmoothMatch.source_norm (a : SmoothMatch A H) (data : SmoothInitialData M)
    (hp : p ∈ A.e.source) (v : SpatialTangent p) :
    stripNorm data A.e.symm (A.e p) (mfderiv (𝓡∂ 3) 𝓟₃ A.e p v) = data.tangentNorm p v := by
  have hv := strip_chart_inverse a.coord a.reverse hp v
  unfold stripNorm
  exact (congrArg (fun w => data.tangentNorm (A.e.symm (A.e p)) w) hv).trans
    (strip_cast_norm data (A.e.left_inv hp) v)

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ N] in
theorem SmoothMatch.move_region (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (ha : p ∈ A.band) :
    A.e.symm (g (A.e p).1,(A.e p).2) ∈ H.source := by
  obtain ⟨_,hl,hu⟩ := A.mem_iff.mp ha
  exact a.positive _ (h.range hl hu)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem SmoothMatch.target_norm (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (base : SmoothInitialData N) (hp : p ∈ closure Ω ∨ p ∈ interior A.band)
    (ha : p ∈ A.band) (v : SpatialTangent p) :
    let w := mfderiv (𝓡∂ 3) 𝓟₃ A.e p v
    base.tangentNorm (H (A.move g p)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H ∘ A.move g) p v) =
      stripNorm base (H ∘ A.e.symm) (g (A.e p).1,(A.e p).2)
        (w.1 * deriv g (A.e p).1,w.2) := by
  let G := Prod.map g (id : X → X)
  have he : H ∘ A.move g =ᶠ[𝓝 p] (H ∘ A.e.symm) ∘ G ∘ A.e := by
    rcases hp with hp|hp
    · exact (A.move_germ h hp ha).mono fun x hx => congrArg H hx
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with x hx
    exact congrArg H (A.move_in hx)
  have hs := (A.mem_iff.mp ha).1
  have hc := (a.coord.contMDiffAt (A.e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hi := (a.reverse.contMDiffAt (A.e.open_target.mem_nhds (A.box
    (A.move_mem h ha)))).mdifferentiableAt (by simp)
  have hb := (a.forward.contMDiffAt (H.open_source.mem_nhds (a.move_region h ha))).mdifferentiableAt
    (by simp)
  have hg := (h.smooth_prod (X:=X)).mdifferentiable (by simp) (A.e p)
  dsimp only
  rw [he.mfderiv_eq,ContinuousLinearMap.comp_apply]
  refine (strip_cast_norm base he.eq_of_nhds _).trans ?_
  rw [mfderiv_comp p (hb.comp _ hi) (hg.comp _ hc),mfderiv_comp p hg hc]
  exact congrArg (fun w => stripNorm base (H ∘ A.e.symm) (G (A.e p)) w)
    (h.differential (A.e p) (mfderiv (𝓡∂ 3) 𝓟₃ A.e p v))

end JSPPenrose.FixedProfileJet.ExhaustionData
