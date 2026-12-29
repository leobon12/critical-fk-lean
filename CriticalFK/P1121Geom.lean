import CriticalFK.P1121Chart
import CriticalFK.P1013Defs

/-! A spherical hierarchy is moved by a homeomorphism of the sphere and a renaming of its
vertices. Only the Jordan property of a cell uses that the homeomorphism is conformal. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open scoped Classical
namespace CriticalFK.P1121
open S10 P801 P1013

/-- Small sets have small preimages. -/
theorem small_preimage (F : ST3.Sphere ≃ₜ ST3.Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set ST3.Sphere, Metric.diam A < δ → Metric.diam (F ⁻¹' A) < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous F.symm.continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun A hA => ?_⟩
  refine (Metric.diam_le_of_forall_dist_le (half_pos hε).le fun x hx y hy => ?_).trans_lt (half_lt_self hε)
  have h1 := h ((Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
    (show F x ∈ A from hx) (show F y ∈ A from hy)).trans_lt hA)
  rw [F.symm_apply_apply, F.symm_apply_apply] at h1
  exact h1.le

/-- A renaming of vertices which respects parents and children. -/
structure Ren (E : JordanHierarchy) (A : Address → Prop) (τ : Address → Address)
    (J : Address → ℕ → ℕ) : Prop where
  root : A []
  par : ∀ i s, A (i :: s) → A s
  nil : ∀ s, τ s = [] ↔ s = []
  cons : ∀ i s, τ (i :: s) = J s i :: τ s
  act : ∀ s, A s → E.tree.active (τ s)
  bij : ∀ s, A s → BijOn (J s) {i | A (i :: s)} {j | E.tree.active (j :: τ s)}
  inj : InjOn τ {s | A s}

section
variable {E : JordanHierarchy} {A : Address → Prop} {τ : Address → Address} {J : Address → ℕ → ℕ}
  (R : Ren E A τ J) (F : ST3.Sphere ≃ₜ ST3.Sphere)
include R

/-- The children of the new tree fill the same part. -/
theorem children_eq {s : Address} (hs : A s) :
    (⋃ i, ⋃ (_ : A (i :: s)), F ⁻¹' E.tree.domain (τ (i :: s))) =
      F ⁻¹' ⋃ j, ⋃ (_ : E.tree.active (j :: τ s)), E.tree.domain (j :: τ s) := by
  ext x
  simp only [mem_iUnion, mem_preimage, exists_prop]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [R.cons] at hx
    exact ⟨J s i, (R.bij s hs).mapsTo hi, hx⟩
  · rintro ⟨j, hj, hx⟩
    obtain ⟨i, hi, rfl⟩ := (R.bij s hs).surjOn hj
    exact ⟨i, hi, by rw [R.cons]; exact hx⟩

/-- The moved hierarchy. -/
def moved (hj : ∀ s, s ≠ [] → E.tree.active s → JordanDisk (F ⁻¹' E.tree.domain s)) :
    JordanHierarchy where
  tree :=
    { domain := fun s => F ⁻¹' E.tree.domain (τ s)
      active := A
      isOpen := fun s => (E.tree.isOpen _).preimage F.continuous
      parent_active := R.par
      child_closure := fun i s h => by
        rw [← F.preimage_closure, R.cons]
        have h1 := R.act _ h
        rw [R.cons] at h1
        exact preimage_mono (E.tree.child_closure _ _ h1)
      siblings := fun s i j hi hj' hij => by
        rw [← F.preimage_closure, ← F.preimage_closure, R.cons, R.cons]
        have hs := R.par _ _ hi
        exact (E.tree.siblings (τ s) _ _ ((R.bij s hs).mapsTo hi) ((R.bij s hs).mapsTo hj')
          fun e => hij ((R.bij s hs).injOn hi hj' e)).preimage F }
  height s := E.height (τ s)
  root_active := R.root
  jordan s hs ha := hj _ (fun h => hs ((R.nil s).1 h)) (R.act s ha)
  steps i s h := by
    have h1 := R.act _ h
    rw [R.cons] at h1 ⊢
    exact E.steps _ _ h1
  finite_large ε hε := by
    obtain ⟨δ, hδ, h⟩ := small_preimage F hε
    refine Finite.of_finite_image ((E.finite_large δ hδ).subset ?_)
      (R.inj.mono fun s hs => hs.2.1)
    rintro _ ⟨s, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨fun e => h1 ((R.nil s).1 e), R.act s h2, ?_⟩
    by_contra hn
    have h4 := h _ (not_le.1 hn)
    rw [F.preimage_frontier] at h4
    exact absurd h3 (not_le.2 h4)
  dense_children s hs := by
    show F ⁻¹' _ ⊆ closure (⋃ i, ⋃ (_ : A (i :: s)), F ⁻¹' E.tree.domain (τ (i :: s)))
    rw [children_eq R F hs, ← F.preimage_closure]
    exact preimage_mono (E.dense_children _ (R.act s hs))
  shrink a ha hstep := by
    have h1 := E.shrink (fun n => τ (a n)) (fun n => R.act _ (ha n)) fun n => by
      obtain ⟨i, hi⟩ := hstep n
      exact ⟨J (a n) i, by rw [hi, R.cons]⟩
    rw [Metric.tendsto_atTop] at h1 ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := small_preimage F hε
    obtain ⟨N, hN⟩ := h1 δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at h2 ⊢
    exact h _ h2

/-- Regularity of the moved hierarchy, if planar null sets have null preimages. -/
theorem moved_regular (hj : ∀ s, s ≠ [] → E.tree.active s → JordanDisk (F ⁻¹' E.tree.domain s))
    (hn : ∀ Y : Set ST3.Sphere, volume (pt ⁻¹' Y) = 0 → volume (pt ⁻¹' (F ⁻¹' Y)) = 0)
    (hE : TreeRegular E) : TreeRegular (moved R F hj) := by
  constructor
  · intro s hs
    show volume (pt ⁻¹' (F ⁻¹' E.tree.domain (τ s) \
      ⋃ i, ⋃ (_ : A (i :: s)), F ⁻¹' E.tree.domain (τ (i :: s)))) = 0
    rw [children_eq R F hs, ← preimage_sdiff]
    exact hn _ (hE.1 _ (R.act s hs))
  · intro s hs σ hσ hfin
    refine hE.2 _ (R.act s hs) σ hσ ((hfin.image (J s)).subset ?_)
    rintro j ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := (R.bij s hs).surjOn h1
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    show E.height (τ (i :: s)) = _
    rw [R.cons]; exact h2

end

variable (p q : ℂ)

/-- Null sets of the plane have null preimages under the chart. -/
theorem null_pre (Y : Set ST3.Sphere) (h : volume (pt ⁻¹' Y) = 0) :
    volume (pt ⁻¹' (M p q ⁻¹' Y)) = 0 := by
  have h1 : volume (f p q '' (pt ⁻¹' Y ∩ {q}ᶜ)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (((diff_f p q).mono inter_subset_right).restrictScalars ℝ) (measure_mono_null inter_subset_left h)
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 (measure_singleton p))
  by_cases hp : z = p
  · exact Or.inr hp
  · refine Or.inl ⟨g p q z, ⟨?_, g_ne p q hp⟩, f_g p q hp⟩
    show pt (g p q z) ∈ Y
    rw [pt_g p q hp]; exact hz

/-- The preimage of a Jordan cell is a Jordan cell, with or without the pole. -/
theorem jordan_pre {X : Set ST3.Sphere} (hX : JordanDisk X) (hp : pole ∉ X) :
    JordanDisk (M p q ⁻¹' X) := by
  obtain ⟨φ, ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩ := hX
  refine ⟨(M p q).symm ∘ φ, ⟨⟨h1, ⟨h2.1.preimage (M p q).continuous, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact (M p q).isConnected_preimage.2 h2.2
  · intro x hx
    show M p q ((M p q).symm (φ x)) ∈ X
    rw [Homeomorph.apply_symm_apply]; exact h3.mapsTo hx
  · exact fun x hx y hy e => h3.injOn hx hy ((M p q).symm.injective e)
  · intro y hy
    obtain ⟨x, hx, e⟩ := h3.surjOn hy
    exact ⟨x, hx, by show (M p q).symm (φ x) = y; rw [e, Homeomorph.symm_apply_apply]⟩
  · exact (M p q).symm.continuous.comp_continuousOn h4
  · intro z hz hne
    have hl : ∀ y : ℂ, pt y ∈ disc → φ (pt y) = pt (localCoord φ y) := fun y hy => by
      have h8 := h3.mapsTo hy
      show φ (pt y) = pt (value (φ (pt y)))
      induction h9 : φ (pt y) using OnePoint.rec with
      | infty => rw [h9] at h8; exact absurd h8 hp
      | coe w => rfl
    have h10 : φ (pt z) ≠ pole := fun e => hp (e ▸ h3.mapsTo hz)
    have h11 : localCoord φ z ≠ q := fun e => hne (by
      show (M p q).symm (φ (pt z)) = pole
      rw [hl z hz, e, Ms_q])
    have h12 : DifferentiableAt ℂ (f p q ∘ localCoord φ) z :=
      ((diff_f p q).differentiableAt (isOpen_compl_singleton.mem_nhds h11)).comp z (h5 z hz h10)
    refine h12.congr_of_eventuallyEq ?_
    have h13 : ∀ᶠ y in 𝓝 z, pt y ∈ disc :=
      (h1.1.preimage OnePoint.continuous_coe).mem_nhds hz
    filter_upwards [h13] with y hy
    show value ((M p q).symm (φ (pt y))) = value ((M p q).symm (pt (localCoord φ y)))
    rw [← hl y hy]
  · exact (M p q).symm.continuous.comp_continuousOn h6
  · exact fun x hx y hy e => h7 hx hy ((M p q).symm.injective e)

end CriticalFK.P1121
