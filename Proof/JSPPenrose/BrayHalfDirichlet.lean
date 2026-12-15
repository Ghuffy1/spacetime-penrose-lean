import JSPPenrose.BrayHalfPhysical

/-! The capacity functional on a closed obstacle needs no regularity at its boundary. -/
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

local instance BrayHalfDirichletMeas : MeasurableSpace M := borel M
local instance BrayHalfDirichletBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g : M → ℝ} {K L : Set M} {δ : ℝ}

structure Trial (D : SmoothInitialData M) (Ω K : Set M) (f : M → ℝ) : Prop
    extends EndCutoff Ω f where
  finite : FiniteEnergy D f
  off : Disjoint (tsupport f) K

def dirichlet (D : SmoothInitialData M) (Ω K : Set M) : ℝ :=
  sInf (energy D '' {f | Trial D Ω K f})

theorem dirichlet_le (h : Trial D Ω K f) : dirichlet D Ω K ≤ energy D f := by
  refine csInf_le ⟨0,?_⟩ ⟨_,h,rfl⟩
  rintro _ ⟨g,_,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

theorem dirichlet_near (h : ∃ f, Trial D Ω K f) (hδ : 0 < δ) :
    ∃ g, Trial D Ω K g ∧ energy D g < dirichlet D Ω K + δ := by
  have hn : (energy D '' {f | Trial D Ω K f}).Nonempty := by
    obtain ⟨f,hf⟩ := h
    exact ⟨_,_,hf,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn
    (show dirichlet D Ω K < dirichlet D Ω K + δ from lt_add_of_pos_right _ hδ)
  exact ⟨g,hg,he⟩

theorem Trial.weaken (h : Trial D Ω L f) (hsub : K ⊆ L) : Trial D Ω K f :=
  ⟨h.toEndCutoff,h.finite,h.off.mono_right hsub⟩

def average (f g : M → ℝ) (x : M) : ℝ := (1/2) * (f x + g x)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem average_support (f g : M → ℝ) :
    tsupport (average f g) ⊆ tsupport f ∪ tsupport g := by
  intro x hx
  by_contra hn
  have h₁ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (Or.inl h))
  have h₂ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (Or.inr h))
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [h₁,h₂] with y hy hy'
  simp [average,hy,hy']

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem average_end (hf : EndCutoff Ω f) (hg : EndCutoff Ω g) :
    EndCutoff Ω (average f g) := by
  refine ⟨⟨contMDiff_const.mul (hf.smooth.add hg.smooth),fun x => ?_,fun x hx => ?_⟩,
    (average_support f g).trans (union_subset hf.inside hg.inside),fun a ha => ?_⟩
  · unfold average
    constructor
    · exact mul_nonneg (by norm_num) (add_nonneg (hf.bounds x).1 (hg.bounds x).1)
    linarith only [(hf.bounds x).2,(hg.bounds x).2]
  · simp [average,hf.zero x hx,hg.zero x hx]
  obtain ⟨K,hK,h₁⟩ := hf.limit _ ha
  obtain ⟨L,hL,h₂⟩ := hg.limit _ ha
  refine ⟨_,hK.union hL,fun x hx hn => ?_⟩
  unfold average
  linarith only [h₁ x hx (fun h => hn (Or.inl h)),h₂ x hx (fun h => hn (Or.inr h))]

omit [T2Space M] in
theorem average_gradient (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (x : M) : D.gradient (average f g) x =
      (1/2 : ℝ) • (D.gradient f x + D.gradient g x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have he : D.gradient (fun y => f y + g y) x = D.gradient f x + D.gradient g x := by
    unfold SmoothInitialData.gradient
    rw [mvfderiv_fun_add (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _),map_add]
  rw [← he]
  unfold average
  simpa only [zero_add] using D.gradient_affine (function:=fun y => f y + g y)
    ((hf.add hg).mdifferentiable (by simp) x) 0 (1/2)

omit [T2Space M] in
theorem parallelogram (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (x : M) : speed D (average f g) x ^ 2 =
      (1/2) * (speed D f x ^ 2 + speed D g x ^ 2) -
      (1/4) * speed D (fun y => f y - g y) x ^ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  simp only [speed,D.tangentNorm_sq,average_gradient D hf hg,gradient_sub D hf hg,
    map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

theorem average_energy (hf : Trial D Ω K f) (hg : Trial D Ω K g) :
    Trial D Ω K (average f g) ∧ energy D (average f g) =
      (1/2) * (energy D f + energy D g) - (1/4) * energy D (fun y => f y - g y) := by
  have hd := finite_sub hf.smooth hg.smooth hf.finite hg.finite
  have he : Integrable (fun x => (1/2:ℝ) * (speed D f x ^ 2 + speed D g x ^ 2)) D.volume :=
    (Integrable.add hf.finite hg.finite).const_mul (1/2:ℝ)
  have he' := Integrable.const_mul hd (1/4:ℝ)
  refine ⟨⟨average_end hf.toEndCutoff hg.toEndCutoff,?_,
    (Disjoint.mono_left (average_support f g) (disjoint_union_left.mpr ⟨hf.off,hg.off⟩))⟩,?_⟩
  · unfold FiniteEnergy
    simp_rw [parallelogram D hf.smooth hg.smooth]
    exact he.sub he'
  unfold energy
  simp_rw [parallelogram D hf.smooth hg.smooth]
  rw [integral_sub he he',integral_const_mul,integral_const_mul,integral_add hf.finite hg.finite]

/-- A one-step change in near-capacitary potentials. No nesting of their smooth
zero sets is required, only inclusion of the closed obstacles. -/
theorem variational_increment (hf : Trial D Ω K f) (hg : Trial D Ω L g)
    (hsub : K ⊆ L) (hnear : energy D f ≤ dirichlet D Ω K + δ) :
    energy D (fun y => f y - g y) ≤ 2 * (energy D g - energy D f) + 4*δ := by
  obtain ⟨ha,he⟩ := average_energy hf (hg.weaken hsub)
  linarith only [hnear,dirichlet_le ha,he]

end Diffuse

end JSPPenrose.BrayHalf

