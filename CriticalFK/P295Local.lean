import CriticalFK.S45Statements

/-! # P295: goodness is local, passes to open subsets and to parts (`GoodLocal`, `GoodPart`) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology InteractingSLE.Dimension

namespace CriticalFK.P295
open S45

/-- An open part of an open arc contains an open arc around each of its points. -/
lemma arc_restrict {c U W : Set ℂ} {g : ℝ → ℂ} (hg : IsEmbedding g) (hr : range g = c ∩ U) (hU : IsOpen U)
    (hW : IsOpen W) {x : ℂ} (hx : x ∈ c ∩ U) (hxW : x ∈ W) :
    ∃ U' ⊆ U ∩ W, IsOpen U' ∧ x ∈ U' ∧ ∃ g' : ℝ → ℂ, IsEmbedding g' ∧ range g' = c ∩ U' := by
  obtain ⟨t, rfl⟩ : x ∈ range g := hr ▸ hx
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hg.continuous) t hxW
  obtain ⟨O, hO, hOb⟩ := hg.isOpen_iff.1 (isOpen_ball (x := t) (ε := r))
  set e := OpenPartialHomeomorph.univBall t r with he
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source t r
  have hre : range e = ball t r := by
    rw [← image_univ, ← hs, e.image_source_eq_target, he, OpenPartialHomeomorph.univBall_target t hr0]
  refine ⟨U ∩ W ∩ O, inter_subset_left, (hU.inter hW).inter hO, ⟨⟨hx.2, hxW⟩, ?_⟩, g ∘ e,
    hg.comp (e.isOpenEmbedding hs).isEmbedding, ?_⟩
  · have : t ∈ g ⁻¹' O := hOb ▸ mem_ball_self hr0
    exact this
  · rw [range_comp, hre]
    ext y
    constructor
    · rintro ⟨s, hsb, rfl⟩
      have h1 : g s ∈ c ∩ U := hr ▸ mem_range_self s
      have h2 : s ∈ g ⁻¹' O := hOb ▸ hsb
      exact ⟨h1.1, ⟨h1.2, hball hsb⟩, h2⟩
    · rintro ⟨hyc, ⟨hyU, -⟩, hyO⟩
      obtain ⟨s, rfl⟩ : y ∈ range g := hr ▸ ⟨hyc, hyU⟩
      exact ⟨s, hOb ▸ hyO, rfl⟩

/-- Small balls around a compact set stay in the open set. -/
lemma exists_scale {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ r > (0 : ℝ), ∀ z ∈ K, closedBall z r ⊆ V := by
  obtain ⟨r, hr, h⟩ := hK.exists_cthickening_subset_open hV hKV
  exact ⟨r, hr, fun z hz => (closedBall_subset_cthickening hz r).trans h⟩

lemma piece_congr {c c' : Set ℂ} {z : ℂ} {R : ℝ} (h : c ∩ ball z R = c' ∩ ball z R) (p : ℂ) :
    piece c z R p = piece c' z R p := by rw [piece, piece, h]

lemma inter_congr {V c c' B : Set ℂ} (h : c ∩ V = c' ∩ V) (hB : B ⊆ V) : c ∩ B = c' ∩ B := by
  rw [← inter_eq_self_of_subset_right hB, ← inter_assoc, h, inter_assoc]

/-- **Goodness passes to open subsets and depends on the trace of `c` there only.** -/
theorem good_mono {Ω V c c' : Set ℂ} (hV : IsOpen V) (hVΩ : V ⊆ Ω) (h : c ∩ V = c' ∩ V) (hg : Good Ω c) :
    Good V c' where
  arcs := by
    refine ⟨?_, fun x hx => ?_⟩
    · have : V \ c' = V ∩ (Ω \ c) := by
        ext x
        have := Set.ext_iff.1 h x
        have h' := @hVΩ x
        simp only [mem_inter_iff, Set.mem_sdiff] at this ⊢
        tauto
      rw [this]
      exact hV.inter hg.arcs.closed
    · rw [← h] at hx
      obtain ⟨U, -, hU, hxU, g, hge, hgr⟩ := hg.arcs.arc x ⟨hx.1, hVΩ hx.2⟩
      obtain ⟨U', hU', hU'o, hxU', g', hg', hgr'⟩ := arc_restrict hge hgr hU hV ⟨hx.1, hxU⟩ hx.2
      have hU'V := hU'.trans inter_subset_right
      exact ⟨U', hU'V, hU'o, hxU', g', hg', by rw [hgr', inter_congr h hU'V]⟩
  h1 := by
    intro K hKV hK β hβ
    obtain ⟨M, ε₀, hε₀, hM⟩ := hg.h1 K (hKV.trans hVΩ) hK β hβ
    obtain ⟨r, hr, hrV⟩ := exists_scale hK hV hKV
    refine ⟨M, min ε₀ (min 1 (r ^ β⁻¹)), by positivity, fun ε hε z hz => ?_⟩
    have h0 := hε.1
    have h1 : ε < ε₀ := hε.2.trans_le (min_le_left _ _)
    have h2 : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ε < r ^ β⁻¹ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h4 : ε ^ β < r := by
      have := Real.rpow_lt_rpow h0.le h3 hβ.1
      rwa [← Real.rpow_mul hr.le, inv_mul_cancel₀ hβ.1.ne', Real.rpow_one] at this
    have h5 : ε < ε ^ β := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt h0 h2 hβ.2
    have hb : ball z (ε ^ β) ⊆ V :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall h4.le)).trans (hrV z hz)
    have hcb : closedBall z ε ⊆ V := (closedBall_subset_ball h5).trans hb
    have : strands c' z ε (ε ^ β) = strands c z ε (ε ^ β) := by
      unfold strands
      rw [inter_congr h hcb]
      simp only [piece_congr (inter_congr h hb)]
    rw [this]
    exact hM ε ⟨h0, h1⟩ z hz
  area := by
    rw [← h]
    exact measure_mono_null (inter_subset_inter_right _ hVΩ) hg.area
  dim := by
    intro K hKV hK
    rw [← inter_congr h hKV]
    exact hg.dim K (hKV.trans hVΩ) hK

/-- Properties of compact sets which are local. -/
lemma compact_ind {Ω : Set ℂ} {P : Set ℂ → Prop} (h0 : P ∅) (hm : ∀ s t, s ⊆ t → P t → P s)
    (hu : ∀ s t, P s → P t → P (s ∪ t))
    (hl : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ K ⊆ U, IsCompact K → P K) :
    ∀ K ⊆ Ω, IsCompact K → P K := by
  intro K hK hKc
  refine hKc.induction_on h0 (fun s t => hm s t) (fun s t => hu s t) fun x hx => ?_
  obtain ⟨U, hU, hxU, hP⟩ := hl x (hK hx)
  obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU hxU
  exact ⟨L, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxL), hP L hLU hL⟩

/-- **Goodness is local.** -/
theorem good_of_local {Ω c : Set ℂ} (h : ∀ x ∈ Ω, ∃ U ⊆ Ω, IsOpen U ∧ x ∈ U ∧ Good U c) : Good Ω c where
  arcs := by
    refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨U, hUΩ, -, hxU, hg⟩ := h x hx.1
      exact mem_of_superset (hg.arcs.closed.mem_nhds ⟨hxU, hx.2⟩) (sdiff_subset_sdiff_left hUΩ)
    · obtain ⟨U, hUΩ, -, hxU, hg⟩ := h x hx.2
      obtain ⟨V, hVU, hV⟩ := hg.arcs.arc x ⟨hx.1, hxU⟩
      exact ⟨V, hVU.trans hUΩ, hV⟩
  h1 := by
    intro K hK hKc β hβ
    refine compact_ind (Ω := Ω) (P := fun K => ∃ M : ℕ, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ K,
      (strands c z ε (ε ^ β)).encard ≤ M) ⟨0, 1, one_pos, by simp⟩ ?_ ?_ ?_ K hK hKc
    · rintro s t hst ⟨M, ε₀, h0, hM⟩
      exact ⟨M, ε₀, h0, fun ε hε z hz => hM ε hε z (hst hz)⟩
    · rintro s t ⟨M, ε₀, h0, hM⟩ ⟨M', ε₀', h0', hM'⟩
      refine ⟨M + M', min ε₀ ε₀', lt_min h0 h0', fun ε hε z hz => ?_⟩
      push_cast
      rcases hz with hz | hz
      · exact (hM ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ z hz).trans le_self_add
      · exact (hM' ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ z hz).trans le_add_self
    · intro x hx
      obtain ⟨U, -, hU, hxU, hg⟩ := h x hx
      exact ⟨U, hU, hxU, fun K hK hKc => hg.h1 K hK hKc β hβ⟩
  area := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨U, -, hU, hxU, hg⟩ := h x hx.2
    refine ⟨c ∩ U, ?_, hg.area⟩
    rw [inter_comm c U, inter_comm c Ω]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))
      (mem_of_superset self_mem_nhdsWithin inter_subset_right)
  dim := by
    intro K hK hKc
    refine (compact_ind (Ω := Ω) (P := fun K => Bornology.IsBounded K ∧ ∃ d < (2 : ℝ), ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, (dyadicCount n (c ∩ K) : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ d)
      ⟨Bornology.isBounded_empty, 0, by norm_num, 0, by simp [dyadicCount, dyadicHits]⟩ ?_ ?_ ?_ K hK hKc).2
    · rintro s t hst ⟨hb, d, hd, C, hC⟩
      refine ⟨hb.subset hst, d, hd, C, hC.mono fun n hn => le_trans ?_ hn⟩
      exact_mod_cast ncard_le_ncard (dyadicHits_mono (inter_subset_inter_right _ hst))
        (dyadicHits_finite (hb.subset inter_subset_right))
    · rintro s t ⟨hb, d, hd, C, hC⟩ ⟨hb', d', hd', C', hC'⟩
      refine ⟨hb.union hb', max d d', max_lt hd hd', |C| + |C'|, ?_⟩
      filter_upwards [hC, hC'] with n hn hn'
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hu : dyadicHits n (c ∩ (s ∪ t)) = dyadicHits n (c ∩ s) ∪ dyadicHits n (c ∩ t) := by
        ext k
        simp only [dyadicHits, mem_ofPred_eq, mem_union, inter_union_distrib_left, union_nonempty]
      have h2 : (dyadicCount n (c ∩ (s ∪ t)) : ℝ) ≤ dyadicCount n (c ∩ s) + dyadicCount n (c ∩ t) := by
        unfold dyadicCount
        rw [hu]
        exact_mod_cast ncard_union_le _ _
      have h3 : C * ((2 : ℝ) ^ n) ^ d ≤ |C| * ((2 : ℝ) ^ n) ^ max d d' :=
        mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
          (by positivity) (abs_nonneg C)
      have h4 : C' * ((2 : ℝ) ^ n) ^ d' ≤ |C'| * ((2 : ℝ) ^ n) ^ max d d' :=
        mul_le_mul (le_abs_self C') (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _))
          (by positivity) (abs_nonneg C')
      rw [add_mul]
      linarith
    · intro x hx
      obtain ⟨U, -, hU, hxU, hg⟩ := h x hx
      exact ⟨U, hU, hxU, fun K hK hKc => ⟨hKc.isBounded, hg.dim K hK hKc⟩⟩

/-- The empty set is good. -/
theorem good_empty {Ω : Set ℂ} (hΩ : IsOpen Ω) : Good Ω ∅ where
  arcs := ⟨by simpa using hΩ, by simp⟩
  h1 := fun K _ _ β _ => ⟨0, 1, one_pos, by simp [strands]⟩
  area := by simp
  dim := fun K _ _ => ⟨0, by norm_num, 0, by simp [dyadicCount, dyadicHits]⟩

/-- `S45.GoodLocal`. -/
theorem GoodLocal_of : S45.GoodLocal := fun Ω _ _ hΩ h =>
  ⟨fun hg _ hx => ⟨Ω, Subset.rfl, hΩ, hx, good_mono hΩ Subset.rfl h hg⟩,
    fun hl => good_mono hΩ Subset.rfl h.symm (good_of_local hl)⟩

/-- The repaired form of `S45.GoodLocal`: also the passage to open subsets. -/
theorem GoodLocal_strong (Ω c c' : Set ℂ) (hΩ : IsOpen Ω) (h : c ∩ Ω = c' ∩ Ω) :
    (Good Ω c ↔ ∀ x ∈ Ω, ∃ U ⊆ Ω, IsOpen U ∧ x ∈ U ∧ Good U c') ∧
      (Good Ω c → ∀ V ⊆ Ω, IsOpen V → Good V c') :=
  ⟨GoodLocal_of Ω c c' hΩ h, fun hg _ hVΩ hV => good_mono hV hVΩ (inter_congr h hVΩ) hg⟩

/-- `S45.GoodPart`. -/
theorem GoodPart_of : S45.GoodPart := by
  intro Ω c a hΩ hac ha hca hg
  refine good_of_local fun x hx => ?_
  by_cases hxa : x ∈ a
  · refine ⟨Ω \ (c \ a), sdiff_subset, hca, ⟨hx, fun h => h.2 hxa⟩, good_mono hca sdiff_subset ?_ hg⟩
    ext y
    have := @hac y
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  · refine ⟨Ω \ a, sdiff_subset, ha, ⟨hx, hxa⟩, good_mono ha sdiff_subset ?_ (good_empty hΩ)⟩
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false]
    tauto

end CriticalFK.P295
