module

public import ProfileEstimates.IntrinsicOuterHeight
public import JSPPenrose.FiniteScalarCalculus
public import JSPPenrose.ClosedTruncationUniqueMDiff

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Height on the closed truncation from the actual one-sided differential. -/
def truncationHeight (data : SmoothInitialData M) (D : Set M) (F Z : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (p : M) : ℝ :=
  CoupledWarp.profileHeight (V := ℝ) scale hs (Z p,data.tangentNorm p (truncationGradient data D F p))

theorem truncationHeight_eq_interior (data : SmoothInitialData M) (D : Set M) (F Z : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) {p : M} (hp : p ∈ interior D) :
    truncationHeight data D F Z scale hs p = CoupledWarp.profileHeight (V := ℝ) scale hs
      (Z p,data.tangentNorm p (data.gradient F p)) := by
  unfold truncationHeight truncationGradient SmoothInitialData.gradient mvfderivWithin mvfderiv
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)]

/-- Closed-region continuity, including across the artificial and physical
faces, obtained by expressing the differential in a smooth local frame. -/
theorem truncationHeight_continuousOn (data : SmoothInitialData M) (D : Set M)
    (F Z : M → ℝ) (scale : ℝ) (hs : 0 < scale) (hD : UniqueMDiffOn (𝓡∂ 3) D)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F D) (hZ : ContinuousOn Z D) :
    ContinuousOn (truncationHeight data D F Z scale hs) D := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner,data.metric.contMDiff,fun _ _ _ => rfl⟩
  let V := truncationGradient data D F
  let w := mvfderivWithin (I := 𝓡∂ 3) F D
  have hpair (y : M) (v : SpatialTangent y) : data.metric.inner y (V y) v = w y v := by
    change inner ℝ (V y) v = _
    exact InnerProductSpace.toDual_symm_apply
  intro x hx
  let tr := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let b := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := tr.localFrame b
  have hf := tr.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ b
  have hb : x ∈ tr.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  let c := fun i y => w y (frame i y)
  have hc (i : SpatialIndex) : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0 (c i) D x := by
    exact ((hF x hx).mvfderivWithin
      ((hf.contMDiffAt tr.open_baseSet hb i).of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).contMDiffWithinAt
      (by norm_num) hD hx)
  have hgram (i j : SpatialIndex) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.frameGram frame y i j) x :=
    (hf.contMDiffAt tr.open_baseSet hb i).inner_bundle (hf.contMDiffAt tr.open_baseSet hb j)
  let q := fun y => ∑ i, (∑ j, (data.frameGram frame y)⁻¹ i j * c j y) * c i y
  have hq : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0 q D x := by
    apply ContMDiffWithinAt.sum
    intro i _
    apply ContMDiffWithinAt.mul _ (hc i)
    apply ContMDiffWithinAt.sum
    intro j _
    exact ((contMDiffAt_matrix_inverse_entry hgram (data.frameGram_det_ne_zero hf hb) i j).of_le (by simp)).contMDiffWithinAt.mul (hc j)
  have heq : (fun y => data.tangentNorm y (V y)) =ᶠ[𝓝[D] x] fun y => Real.sqrt (q y) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (tr.open_baseSet.mem_nhds hb)] with y hy
    unfold SmoothInitialData.tangentNorm
    congr 1
    rw [hpair]
    calc
      _ = w y (∑ i, hf.coeff i y (V y) • frame i y) := congrArg (w y) (hf.coeff_sum_eq V hy)
      _ = q y := by
        simp only [map_sum,map_smul,smul_eq_mul,q]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        simpa only [Matrix.mulVec,dotProduct,hpair] using
          congrFun (data.frameCoefficients_eq_inverse_gram hf hy V) i
  have hn := hq.continuousWithinAt.sqrt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx)
  exact (CoupledWarp.profileHeight_contDiff (V := ℝ) scale hs).continuous.continuousAt.comp_continuousWithinAt
    ((hZ x hx).prodMk hn)

theorem eventually_truncation_height_boundary [T2Space M] [ConnectedSpace M]
    (e : AsymptoticEnd M) (data : SmoothInitialData M) (hdecay : e.HasRequiredDecay data)
    (hcore : e.compactSet.Nonempty) (S : Set M) (hS : IsCompact S)
    (hK : ∀ p ∉ S, data.secondFundamentalForm p = 0)
    (scale epsilon τ : ℝ) (hs : 0 < scale) (he : 0 < epsilon) (hτ : 0 < τ) :
    ∀ᶠ R : ℝ in atTop, let D := (e.outerTail R)ᶜ
      ∀ (F Z : M → ℝ) (a : ℝ), |a| ≤ 1 → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F D →
      ContinuousOn Z D →
      (∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0) →
      SolvesFirstTrace D data F Z a scale τ hs →
      (∀ p ∈ (𝓡∂ 3).boundary M, -epsilon/2 ≤ truncationHeight data D F Z scale hs p) →
      (∀ x : SpatialPoint, ‖x‖ = R → Z (e.chart.symm x) = 0) →
      ContinuousOn (truncationHeight data D F Z scale hs) D ∧
        ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M →
          -epsilon/2 ≤ truncationHeight data D F Z scale hs p := by
  obtain ⟨_,_,houter⟩ := eventually_intrinsic_truncation_outer_height e data hdecay hcore S hS hK
  obtain ⟨r,hr,hcores⟩ := e.exists_radius_core_subset_interior_compl_outerTail data hdecay
  filter_upwards [houter scale epsilon τ hs he hτ,eventually_ge_atTop r] with R hR hlarge
  intro D F Z a ha hF hZ hDir hsolve hphysical hzero
  have hrR := hr.trans_le hlarge
  have hc := hcores R hlarge
  refine ⟨truncationHeight_continuousOn data D F Z scale hs (e.uniqueMDiffOn_compl_outerTail hrR hc) hF hZ,?_⟩
  intro p hp hn
  rcases (e.mem_compl_outerTail_iff_interior_or_sphere hrR.le hc p).mp hp with hi | ⟨hsrc,hsp⟩
  · apply hphysical p
    rw [← ModelWithCorners.compl_interior]
    exact fun hpi => hn ⟨hi,hpi⟩
  · have h := (hR F Z a ha hF hDir hsolve (e.chart p) hsp (hzero _ hsp)).2.1.le
    change -epsilon/2 ≤ truncationHeight data D F Z scale hs (e.chart.symm (e.chart p)) at h
    simpa only [e.chart.left_inv hsrc] using h

end JSPPenrose.FixedProfileJet
