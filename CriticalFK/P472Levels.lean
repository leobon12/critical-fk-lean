import CriticalFK.P143Contour
import CriticalFK.P142Canonical
import CriticalFK.P183Contour

/-! P472, part 31: links of a contour. A continuous map of the contour which takes equal values at the two ends of every strict link between two open
apertures takes equal values at the two ends of every link. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S07

/-- **Levels which are left at an inner point.** -/
theorem open_levels {f : ℝ → ℝ} {l c : ℝ} (hf : ContinuousOn f (Icc l c)) {Tip Op : Set ℝ} (hO : IsOpen Op) (hd : Disjoint Tip Op)
    (hcov : Ioo l c ⊆ Tip ∪ Op)
    (h2 : ∀ r ∈ Ioo l c, ∀ r' ∈ Ioo l c, r ∈ Tip → r' ∈ Tip → r < r' → f r = f r' → (∀ x ∈ Icc r r', f r ≤ f x) → False)
    (h3 : ∀ x y, l < x → x < y → y < c → ∃ z ∈ Ioo x y, z ∈ Op) {u₀ u₁ : ℝ} (hu : u₀ < u₁) (hl : f l ≤ u₀) (hc : u₁ ≤ f c) (hlc : l ≤ c) :
    ∃ w₀ w₁, u₀ ≤ w₀ ∧ w₀ < w₁ ∧ w₁ ≤ u₁ ∧ ∀ u ∈ Ioo w₀ w₁, ∃ r ∈ Ioo l c ∩ Op, f r = u ∧ ∀ x ∈ Ioc r c, u < f x := by
  have key : ∀ u, ∃ r, u ∈ Ioo u₀ u₁ → r ∈ Ioo l c ∧ f r = u ∧ ∀ x ∈ Ioc r c, u < f x := fun u => by
    by_cases hu' : u ∈ Ioo u₀ u₁
    · set S := Icc l c ∩ f ⁻¹' Iic u with hS
      have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
      have hSn : S.Nonempty := ⟨l, ⟨le_rfl, hlc⟩, (hl.trans hu'.1.le : f l ≤ u)⟩
      obtain ⟨r, hr, hm⟩ := hSc.exists_isGreatest hSn
      have hrc : r < c := lt_of_le_of_ne hr.1.2 fun k => by
        have : f r ≤ u := hr.2
        rw [k] at this; linarith [hu'.2]
      have h4 : ∀ x ∈ Ioc r c, u < f x := fun x hx => by
        by_contra k
        exact absurd (hm ⟨⟨hr.1.1.trans hx.1.le, hx.2⟩, not_lt.1 k⟩) (not_le.2 hx.1)
      have h5 : f r = u := by
        refine le_antisymm hr.2 ?_
        have h6 : Tendsto f (𝓝[Ioc r c] r) (𝓝 (f r)) := (hf r hr.1).mono_left (nhdsWithin_mono _ fun x hx => ⟨hr.1.1.trans hx.1.le, hx.2⟩)
        have : (𝓝[Ioc r c] r).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hrc]; infer_instance
        exact ge_of_tendsto h6 (eventually_nhdsWithin_of_forall fun x hx => (h4 x hx).le)
      refine ⟨r, fun _ => ⟨⟨lt_of_le_of_ne hr.1.1 fun k => ?_, hrc⟩, h5, h4⟩⟩
      rw [← k] at h5; linarith [hu'.1]
    · exact ⟨0, fun k => absurd k hu'⟩
  choose P hP using key
  have mono : ∀ u ∈ Ioo u₀ u₁, ∀ u' ∈ Ioo u₀ u₁, u < u' → P u < P u' := fun u hu u' hu' huu => by
    obtain ⟨a1, a2, a3⟩ := hP u hu
    obtain ⟨b1, b2, b3⟩ := hP u' hu'
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with h | h
    · rw [h, a2] at b2; linarith
    · have := b3 (P u) ⟨h, a1.2.le⟩; linarith
  by_cases hcase : ∃ u ∈ Ioo u₀ u₁, P u ∈ Op
  · obtain ⟨u, hu1, hu2⟩ := hcase
    obtain ⟨a1, a2, a3⟩ := hP u hu1
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO _ hu2
    set x := min (P u + δ / 2) c with hx
    have hxP : P u < x := lt_min (by linarith) a1.2
    obtain ⟨z, hz, hzm⟩ := isCompact_Icc.exists_isMinOn (⟨x, ⟨le_rfl, min_le_right _ _⟩⟩ : (Icc x c).Nonempty)
      (hf.mono (Icc_subset_Icc_left (a1.1.le.trans hxP.le)))
    have hm : u < f z := a3 z ⟨hxP.trans_le hz.1, hz.2⟩
    refine ⟨u, min (f z) u₁, hu1.1.le, lt_min hm hu1.2, min_le_right _ _, fun u' hu' => ?_⟩
    have hu'' : u' ∈ Ioo u₀ u₁ := ⟨hu1.1.trans hu'.1, hu'.2.trans_le (min_le_right _ _)⟩
    obtain ⟨b1, b2, b3⟩ := hP u' hu''
    refine ⟨P u', ⟨b1, hb ?_⟩, b2, b3⟩
    have k1 : P u' < x := by
      by_contra k
      have h4 : f z ≤ f (P u') := hzm (⟨not_lt.1 k, b1.2.le⟩ : P u' ∈ Icc x c)
      rw [b2] at h4
      exact absurd (hu'.2.trans_le (min_le_left _ _)) (not_lt.2 h4)
    have k2 := mono u hu1 u' hu'' hu'.1
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    have := k1.trans_le (min_le_left _ _); linarith
  · exfalso
    push Not at hcase
    have tip : ∀ u ∈ Ioo u₀ u₁, P u ∈ Tip := fun u hu => (hcov (hP u hu).1).resolve_right (hcase u hu)
    obtain ⟨w₀, a1, a2⟩ := exists_between hu
    obtain ⟨w₁, a3, a4⟩ := exists_between a2
    have m0 : w₀ ∈ Ioo u₀ u₁ := ⟨a1, a2⟩
    have m1 : w₁ ∈ Ioo u₀ u₁ := ⟨a1.trans a3, a4⟩
    obtain ⟨b1, b2, b3⟩ := hP w₀ m0
    obtain ⟨c1, c2, c3⟩ := hP w₁ m1
    obtain ⟨z, hz, hzO⟩ := h3 _ _ b1.1 (mono _ m0 _ m1 a3) c1.2
    obtain ⟨y, hy, hym⟩ := isCompact_Icc.exists_isMinOn (⟨z, ⟨le_rfl, (hz.2.trans c1.2).le⟩⟩ : (Icc z c).Nonempty)
      (hf.mono (Icc_subset_Icc_left (b1.1.trans hz.1).le))
    set m := f y with hm
    have hm0 : w₀ < m := b3 y ⟨hz.1.trans_le hy.1, hy.2⟩
    have hm1 : m ≤ w₁ := by rw [← c2]; exact hym (⟨hz.2.le, c1.2.le⟩ : P w₁ ∈ Icc z c)
    have mm : m ∈ Ioo u₀ u₁ := ⟨a1.trans hm0, hm1.trans_lt a4⟩
    obtain ⟨d1, d2, d3⟩ := hP m mm
    have hzm : z < P m := by
      have h4 : z ≤ P m := by
        by_contra k
        exact lt_irrefl _ (d3 y ⟨(not_le.1 k).trans_le hy.1, hy.2⟩)
      exact lt_of_le_of_ne h4 fun k => disjoint_left.1 hd (tip m mm) (k ▸ hzO)
    have below : ∀ u ∈ Ioo w₀ m, P u < z := fun u hu => by
      have hu' : u ∈ Ioo u₀ u₁ := ⟨a1.trans hu.1, hu.2.trans mm.2⟩
      by_contra k
      have h4 := hym (⟨not_lt.1 k, (hP u hu').1.2.le⟩ : P u ∈ Icc z c)
      rw [mem_ofPred_eq, (hP u hu').2.1] at h4
      exact absurd hu.2 (not_lt.2 h4)
    -- the limit from below
    have hmonoI : MonotoneOn P (Ioo w₀ m) := fun u hu u' hu' huu => by
      rcases huu.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (mono u ⟨a1.trans hu.1, hu.2.trans mm.2⟩ u' ⟨a1.trans hu'.1, hu'.2.trans mm.2⟩ h).le
    have hbd : BddAbove (P '' Ioo w₀ m) := ⟨z, by rintro _ ⟨u, hu, rfl⟩; exact (below u hu).le⟩
    have hlim := MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hm0) hmonoI hbd
    set r := sSup (P '' Ioo w₀ m) with hr
    have hev : ∀ᶠ u in 𝓝[<] m, u ∈ Ioo w₀ m := Ioo_mem_nhdsLT hm0
    have hr0 : P w₀ < r := by
      obtain ⟨e, he⟩ := exists_between hm0
      exact (mono _ m0 e ⟨a1.trans he.1, he.2.trans mm.2⟩ he.1).trans_le (le_csSup hbd (mem_image_of_mem _ he))
    have hrz : r ≤ z := csSup_le ((nonempty_Ioo.2 hm0).image _) (by rintro _ ⟨u, hu, rfl⟩; exact (below u hu).le)
    have hrI : r ∈ Ioo l c := ⟨b1.1.trans hr0, hrz.trans_lt (hzm.trans d1.2)⟩
    have hrT : r ∈ Tip := by
      refine (hcov hrI).resolve_right fun k => ?_
      obtain ⟨u, hu1, hu2⟩ := ((hlim.eventually (hO.mem_nhds k)).and hev).exists
      exact hcase u ⟨a1.trans hu2.1, hu2.2.trans mm.2⟩ hu1
    have hfr : f r = m := by
      have h4 : Tendsto (fun u => f (P u)) (𝓝[<] m) (𝓝 (f r)) :=
        (hf r (Ioo_subset_Icc_self hrI)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hev.mono fun u hu =>
          Ioo_subset_Icc_self (hP u ⟨a1.trans hu.1, hu.2.trans mm.2⟩).1⟩)
      refine tendsto_nhds_unique h4 ((tendsto_id'.2 nhdsWithin_le_nhds : Tendsto id (𝓝[<] m) (𝓝 m)).congr' (hev.mono fun u hu => ?_))
      exact (hP u ⟨a1.trans hu.1, hu.2.trans mm.2⟩).2.1.symm
    refine h2 r hrI (P m) d1 hrT (tip m mm) (hrz.trans_lt hzm) (hfr.trans d2.symm) fun x hx => ?_
    rw [hfr]
    refine le_of_forall_lt fun u hu => ?_
    rcases lt_or_ge w₀ u with h5 | h5
    · have hu' : u ∈ Ioo w₀ m := ⟨h5, hu⟩
      have hu3 : u ∈ Ioo u₀ u₁ := ⟨a1.trans h5, hu.trans mm.2⟩
      obtain ⟨e, he1, he2⟩ := exists_between hu
      have h6 : P u < r := (mono u hu3 e ⟨hu3.1.trans he1, he2.trans mm.2⟩ he1).trans_le (le_csSup hbd (mem_image_of_mem _ ⟨h5.trans he1, he2⟩))
      exact (hP u hu3).2.2 x ⟨h6.trans_le hx.1, hx.2.trans d1.2.le⟩
    · exact h5.trans_lt (b3 x ⟨hr0.trans_le hx.1, hx.2.trans d1.2.le⟩)

end CriticalFK.P472
