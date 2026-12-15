import JSPPenrose.EndEnclosure

/-! A maximum on a compact enclosure has nonnegative differential on its outward unit normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H₃ X] [IsManifold I₃ ∞ X]

theorem outward_nonneg_at_max {C : ClosedSurface X} {boundary : Set X}
    (d : SmoothInitialData X) (R : CompactEnclosure C boundary)
    (hregular : closure (interior R.region) = R.region)
    (hfrontier : frontier R.region = C.carrier)
    (hinterior : ∀ p : C.carrier, (I₃).IsInteriorPoint (p : X))
    (p : C.carrier) {f : X → ℝ} (hf : MDifferentiableAt I₃ I₁ f p.val)
    (hmax : IsMaxOn f R.region p.val) :
    0 ≤ δ f p.val ((R.outwardNormal d hregular hfrontier hinterior).value p) := by
  have hs : frontier R.region = range C.embedded.map := by
    rwa [C.range_embedded]
  let φ := C.embedded.outwardDefiningFunction R.region hregular hs hinterior p
  let ν := (R.outwardNormal d hregular hfrontier hinterior).value p
  have hlocal := C.embedded.outwardDefiningFunction_spec R.region hregular hs hinterior p
  have hpoint := hlocal.self_of_nhds
  have hz : φ p.val = 0 := hpoint.2.2.2.mp (mem_range_self p)
  have hp : 0 < δ φ p.val ν :=
    C.embedded.outwardUnitNormal_derivative_pos d R.region hregular hs hinterior p hlocal
  have hd : HasDerivAt (φ ∘ chartRay p.val (-ν)) (δ φ p.val (-ν)) 0 :=
    chartRay_comp_hasDerivAt _ _ (hinterior p) (hpoint.1.mdifferentiableAt (by simp))
  have hneg := eventually_pos_of_hasDerivAt_pos hd.neg
    (by simp [chartRay_zero,hz]) (by rw [map_neg,neg_neg]; exact hp)
  have hnear := (chartRay_continuousAt_zero p.val (-ν) (hinterior p)).eventually
    (by simpa only [chartRay_zero] using! hlocal)
  by_contra! h
  have hdf := chartRay_comp_hasDerivAt p.val (-ν) (hinterior p) hf
  have hpos := eventually_pos_of_hasDerivAt_pos (hdf.sub_const (f p.val))
    (by simp [chartRay_zero]) (by rw [map_neg]; exact neg_pos.mpr h)
  obtain ⟨t,ht₁,ht₂,ht₃⟩ :=
    (hneg.and (hpos.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
  have ht : chartRay p.val (-ν) t ∈ R.region := ht₃.2.2.1.mpr (neg_pos.mp ht₁).le
  exact (sub_pos.mp ht₂).not_ge (hmax ht)

theorem outward_nonneg {C : ClosedSurface X} {boundary : Set X}
    (d : SmoothInitialData X) (R : CompactEnclosure C boundary)
    (hregular : closure (interior R.region) = R.region)
    (hfrontier : frontier R.region = C.carrier)
    (hinterior : ∀ p : C.carrier, (I₃).IsInteriorPoint (p : X))
    (p : C.carrier) {f : X → ℝ} (hf : ContMDiff I₃ I₁ ∞ f)
    (hmax : ∀ x ∈ R.region, f x ≤ f p.val) :
    0 ≤ δ f p.val ((R.outwardNormal d hregular hfrontier hinterior).value p) :=
  outward_nonneg_at_max d R hregular hfrontier hinterior p
    (hf.mdifferentiable (by simp) _) (fun {_} h => hmax _ h)

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
