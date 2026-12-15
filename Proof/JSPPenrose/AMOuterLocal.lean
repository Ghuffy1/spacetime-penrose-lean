import JSPPenrose.AMOuterPatch

/-! A locally defining germ can be multiplied by a smooth cutoff without losing its sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open TopologicalSpace
variable [T2Space M] [SigmaCompactSpace M] {f : M → ℝ}

/-- A local defining function makes the two sides explicit. -/
def Defines (E : Set M) (f : M → ℝ) (z : M) : Prop :=
  ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f z ∧ (z ∈ E ↔ f z ≤ 0) ∧
  (z ∈ interior E → f z < 0) ∧ (z ∈ frontier E → mvfderiv (I:=𝓡∂ 3) f z ≠ 0)

def AtFront (E : Set M) : Prop := ∀ p ∈ frontier E, ∃ f, ∀ᶠ z in 𝓝 p, Defines E f z

def Covered (E D : Set M) : Prop := ∃ U f, IsOpen U ∧ D ⊆ U ∧ Patch E U f

theorem local_patch (hh : ∀ᶠ z in 𝓝 p, Defines E f z) :
    ∃ U, U ∈ 𝓝 p ∧ Covered E U := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp hh
  have hd : Disjoint Vᶜ ({p} : Set M) := by simpa using hp
  obtain ⟨ρ,hz,hone,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    ho.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  obtain ⟨W,hW,hw,hw'⟩ := eventually_nhdsSet_iff_exists.mp hz
  obtain ⟨A,hA,ha,ha'⟩ := eventually_nhdsSet_iff_exists.mp hone
  let g := fun z => ρ z * f z
  have heg : ∀ z ∈ A, g z = f z := fun z hz => by simp [g,ha' z hz]
  have h₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g := by
    intro z
    by_cases h : z ∈ V
    · exact (ρ.property z).mul (hV h).1
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) z from
      contMDiffAt_const).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds (hw h)] with x hx
    simp only [g,hw' x hx,zero_mul]
  have hu := hA.inter ho
  refine ⟨A ∩ V,hu.mem_nhds ⟨ha (mem_singleton p),hp⟩,A ∩ V,g,hu,Subset.rfl,h₁,?_,?_,?_,?_,?_⟩
  · intro z hz
    by_cases h : z ∈ V
    · exact mul_nonpos_of_nonneg_of_nonpos (hr z).1 ((hV h).2.1.mp hz)
    simp only [g,hw' z (hw h),zero_mul,le_refl]
  · intro z hz
    by_cases h : z ∈ V
    · exact mul_nonneg (hr z).1 (not_le.mp (mt (hV h).2.1.mpr hz)).le
    simp only [g,hw' z (hw h),zero_mul,le_refl]
  · exact fun z hz he => (not_le.mp (mt (hV hz.2).2.1.mpr he)).trans_eq (heg z hz.1).symm
  · exact fun z hz he => (heg z hz.1).trans_lt ((hV hz.2).2.2.1 he)
  intro z hz he
  have heq : g =ᶠ[𝓝 z] f := (hA.eventually_mem hz.1).mono heg
  exact (show mvfderiv (I:=𝓡∂ 3) g z = mvfderiv (I:=𝓡∂ 3) f z from heq.mfderiv_eq).trans_ne
    ((hV hz.2).2.2.2 he)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
