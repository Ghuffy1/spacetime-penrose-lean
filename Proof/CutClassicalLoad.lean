import CutScalarGreen
import CutProfileWeight
import JSPPenrose.IntrinsicProfileFiniteSource

/-! An L² load for a C¹ weighted gradient on the closed physical cut.
The extension of the divergence uses the within-derivative at each face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter MeasureTheory Manifold ManifoldMixedGraph
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance cutLoadMeas : MeasurableSpace M := borel M
local instance cutLoadBorel : BorelSpace M := ⟨rfl⟩

theorem cut_classical_gradient_load [SigmaCompactSpace M] (data : SmoothInitialData M)
    (hint : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (D : Set M) (hk : IsCompact D)
    (unique : UniqueMDiffOn (𝓡∂ 3) D) (d a p : M → ℝ)
    (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d) (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 a D) (hp : ContinuousOn p D) :
    ∃ f : Lp ℝ 2 data.volume,
      (∀ᵐ x ∂data.volume, x ∈ interior D → f x = p x - data.vectorDivergence (a • data.gradient d) x) ∧
      ∀ (t : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 t → HasCompactSupport t → tsupport t ⊆ interior D →
        (∫ x, a x * mvfderiv (I := 𝓡∂ 3) t x (data.gradient d x) + p x*t x ∂data.volume) =
          ∫ x, f x * t x ∂data.volume := by
  classical
  let q (x : M) := a x * data.laplacian d x + mvfderivWithin (I := 𝓡∂ 3) a D x (data.gradient d x)
  let r := fun x => p x - q x
  have grad : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => TotalSpace.mk' SpatialPoint x (data.gradient d x)) :=
    fun x => data.gradient_smooth (hd x)
  have lap : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (data.laplacian d) := fun x => data.laplacian_smoothAt (hd x)
  have der : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 0
      (fun x => mvfderivWithin (I := 𝓡∂ 3) a D x (data.gradient d x)) D :=
    ha.mvfderivWithin (grad.of_le (by simp)).contMDiffOn (by norm_num) unique
  have cq : ContinuousOn q D := (ha.continuousOn.mul lap.continuous.continuousOn).add der.continuousOn
  have cr : ContinuousOn r D := hp.sub cq
  have mem := compact_continuousOn_memLp data D hk r cr
  let f := mem.toLp (D.indicator r)
  have rep : (f : M → ℝ) =ᵐ[data.volume] D.indicator r := mem.coeFn_toLp
  have eq (x : M) (hx : x ∈ interior D) : q x = data.vectorDivergence (a • data.gradient d) x := by
    have dx := ((ha x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt one_ne_zero
    rw [data.vectorDivergence_smul dx ((grad x).mdifferentiableAt (by simp)), data.vectorDivergence_gradient]
    dsimp only [q,mvfderivWithin,mvfderiv]
    rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  refine ⟨f,?_,?_⟩
  · filter_upwards [rep] with x ex hx
    simp only [ex,indicator_of_mem (interior_subset hx),r,eq x hx]
  intro t ht htk sub
  let J (x : M) := mvfderiv (I := 𝓡∂ 3) t x (data.gradient d x)
  let w := fun x => a x*J x + p x*t x
  have cJ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 0 J := ht.mvfderiv (grad.of_le (by simp)) (by norm_num)
  have off (x : M) (hx : x ∉ tsupport t) : t x = 0 ∧ J x = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport hx,?_⟩
    simp only [J,mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx), mvfderiv_zero,zero_apply]
  have int (v : M → ℝ) (cv : ContinuousOn v D) (vanish : ∀ x ∉ tsupport t, v x = 0) : Integrable v data.volume := by
    letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    have same : v = D.indicator v := by
      funext x
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,vanish x (fun h => hx (interior_subset (sub h)))]
    rw [same]
    exact (integrable_indicator_iff hk.isClosed.measurableSet).mpr (cv.integrableOn_compact hk)
  have iw : Integrable w data.volume := int w
    ((ha.continuousOn.mul cJ.continuous.continuousOn).add (hp.mul ht.continuous.continuousOn))
    (fun x hx => by simp only [w,(off x hx).1,(off x hx).2,mul_zero,add_zero])
  have ir : Integrable (fun x => r x*t x) data.volume := int _ (cr.mul ht.continuous.continuousOn)
    (fun x hx => by simp only [(off x hx).1,mul_zero])
  have minus : (∫ x, w x-r x*t x ∂data.volume) = 0 := by
    rw [← integral_cut_weighted_gradient data hint d a t hd ht htk
      (fun x hx => (ha x (interior_subset (sub hx))).contMDiffAt (mem_interior_iff_mem_nhds.mp (sub hx)))]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ tsupport t
    · dsimp only [w,J,r]
      rw [eq x (sub hx)]
      ring
    · simp only [w,(off x hx).1,(off x hx).2,mul_zero,zero_mul,add_zero,sub_zero]
      rw [show mvfderiv (I := 𝓡∂ 3) t x (data.gradient d x) = 0 from (off x hx).2,mul_zero]
  rw [integral_sub iw ir] at minus
  refine (sub_eq_zero.mp minus).trans (integral_congr_ae ?_)
  filter_upwards [rep] with x ex
  by_cases hx : x ∈ tsupport t
  · rw [ex,indicator_of_mem (interior_subset (sub hx))]
  · simp only [(off x hx).1,mul_zero]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.cut_classical_gradient_load
