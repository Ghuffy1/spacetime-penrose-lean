import FirstLogDivergence
import WeakPenrose.CoupledFiniteUpperHeight

/-! C¹ regularity of the actual flux weight, through critical points of
the scalar, for prescribed data of class C¹ only on the closed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.SmoothInitialData
open Bundle Manifold Set Filter CoupledWarp
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem cut_profile_weight_C1 (data : SmoothInitialData M) {D : Set M} (Z g : M → ℝ)
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D)
    (hg : ∀ x ∈ D, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g x)
    (n : ℝ) (hn : 0 < n) : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (data.profileWeight n hn Z g) D := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let sq (x : M) := data.tangentNorm x (data.gradient g x) ^ 2
  have smoothSq (x : M) (hx : x ∈ D) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ sq x := by
    have aux : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
        (fun y => data.metric.inner y (data.gradient g y) (data.gradient g y)) x :=
      (data.gradient_smooth (hg x hx)).inner_bundle (data.gradient_smooth (hg x hx))
    simpa only [sq,data.tangentNorm_sq] using aux
  let side := {p : ℝ × ℝ | 0 ≤ p.2}
  let h (p : ℝ × ℝ) := CoupledWarp.profileHeight (V := ℝ) n hn (p.1,Real.sqrt p.2)
  have regH (p : ℝ × ℝ) (hp : p ∈ side) : ContDiffWithinAt ℝ 1 h side p := by
    refine contDiffWithinAt_one_height_of_normSquare_equation (profileLapse n) (profileLapse_contDiff n)
      (profileLapse_pos n) (profileLapse_monotone hn.le) h Prod.fst Prod.snd hp
      contDiffWithinAt_fst contDiffWithinAt_snd (eventually_mem_nhdsWithin) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : 0 ≤ q.2 := hq
    simpa only [h,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hq'] using
      CoupledWarp.profileHeight_equation (V := ℝ) n hn (q.1,Real.sqrt q.2)
  let P (x : M) := (Z x,sq x)
  have inSide (x : M) : P x ∈ side := by
    change 0 ≤ data.tangentNorm x (data.gradient g x) ^ 2
    exact sq_nonneg _
  have hheight (x : M) (hx : x ∈ D) : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (data.profileHeight n hn Z g) D x := by
    have pC : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ×ℝ) 1 P D x :=
      (hZ x hx).prodMk_space ((smoothSq x hx).of_le (by simp)).contMDiffWithinAt
    have composed := (regH (P x) (inSide x)).contMDiffWithinAt.comp x pC (fun y _ => inSide y)
    have eq : h ∘ P = data.profileHeight n hn Z g := by
      funext y
      simp only [Function.comp_apply,h,P,sq,Real.sqrt_sq (data.tangentNorm_nonneg _ _),SmoothInitialData.profileHeight]
    rw [←eq]
    exact composed
  intro x hx
  let height := data.profileHeight n hn Z g
  let lapse := fun y => profileLapse n (height y)
  have hL : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 lapse D x :=
    ((profileLapse_contDiff n).of_le (by simp)).contMDiff.contMDiffAt.comp_contMDiffWithinAt x (hheight x hx)
  have hden : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (fun y => 1 + lapse y ^ 2 * sq y) D x :=
    contMDiffWithinAt_const.add ((hL.pow 2).mul ((smoothSq x hx).of_le (by simp)).contMDiffWithinAt)
  have pos : 0 < 1 + lapse x ^ 2 * sq x := by dsimp only [sq]; positivity
  let den := fun y => Real.sqrt (1 + lapse y ^ 2 * sq y)
  have root : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 den D x :=
    Real.contDiffAt_sqrt pos.ne' |>.contMDiffAt |>.comp_contMDiffWithinAt x hden
  have quot : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => p.1 / p.2) (lapse x,den x) :=
    contDiffAt_fst.div contDiffAt_snd (Real.sqrt_pos.mpr pos).ne'
  have composed := quot.contMDiffAt.comp_contMDiffWithinAt x (hL.prodMk_space root)
  exact composed

end JSPPenrose.SmoothInitialData
#print axioms JSPPenrose.SmoothInitialData.cut_profile_weight_C1
