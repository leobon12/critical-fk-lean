import CriticalFK.P32MinimumUnique

/-! Reversing compact minima identifies complementary record events. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRecords
open MoT.Lev MoT.S32L1B RecordPath CauchyRegularity

lemma low_reversed {C : Set ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) (hC : Refl t C)
    (hs : s ∈ C) {y : ℝ≥0 → ℝ} (h : Good y) :
    (fun v => y (t - v) - y t) ∈ Low C (t - s) ↔
      ¬ (infSet y ∩ Icc s t).Nonempty := by
  constructor
  · rintro ⟨v, hv, hbv, n, hn⟩ ⟨u, hu, hus⟩
    have h1 : t - v ≤ s := by rw [tsub_le_iff_left] at hbv ⊢; rwa [add_comm]
    have h2 := (h.mem_iff u).1 hu (t - v) (h1.trans hus.1)
    obtain ⟨c, hc, h3, -, h4⟩ := hC.right hC.top hus.2
      ((h.right u).tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (y u)
        (NNReal.coe_pos.2 (dl_pos n)))))
    have h5 := hn (t - c) (hC.symm c hc) (tsub_le_tsub_left (hus.1.trans h3) t)
    simp only [tsub_tsub_cancel_of_le (hC.le c hc)] at h5
    linarith
  · intro hno
    obtain ⟨r, hr, hmr⟩ := h.attains (zero_le : 0 ≤ s)
    obtain ⟨u, hu, hmu⟩ := h.attains hst
    have h1 : y r < y u := by
      by_contra hle
      rw [not_lt] at hle
      refine hno ⟨u, (h.mem_iff u).2 fun q hq => ?_, hu⟩
      rcases le_total q s with h2 | h2
      · exact hle.trans (hmr q ⟨zero_le, h2⟩)
      · exact hmu q ⟨h2, hq.trans hu.2⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between h1
    obtain ⟨c, hc, -, h3, h4⟩ := hC.right hs hr.2
      ((h.right r).tendsto.eventually (gt_mem_nhds hm1))
    obtain ⟨n, hn⟩ := (tendsto_dl.eventually (gt_mem_nhds (sub_pos.2 hm2))).exists
    refine ⟨t - c, hC.symm c hc, tsub_le_tsub_left h3 t, n, fun w hw hwb => ?_⟩
    simp only [tsub_tsub_cancel_of_le (hC.le c hc)]
    have h5 := hmu (t - w) ⟨by
      rw [le_tsub_iff_right hst] at hwb
      exact le_tsub_of_add_le_left hwb, tsub_le_self⟩
    linarith

lemma low_direct {C : Set ℝ≥0} {b t : ℝ≥0} (hbt : b ≤ t) (hC : Refl t C)
    (hb : b ∈ C) {y : ℝ≥0 → ℝ} (h : Good y) (hnb : b ∉ infSet y)
    (hu : ∀ r v : ℝ≥0, r ≤ t → v ≤ t →
      (∀ w ≤ t, y r ≤ y w) → (∀ w ≤ t, y v ≤ y w) → r = v) :
    (fun v => y (min v t)) ∈ Low C b ↔ (infSet y ∩ Icc b t).Nonempty := by
  obtain ⟨u, hut, hmin⟩ := h.attains (zero_le : 0 ≤ t)
  have hm : ∀ w ≤ t, y u ≤ y w := fun w hw => hmin w ⟨zero_le, hw⟩
  have hur : u ∈ infSet y := (h.mem_iff u).2 fun w hw => hm w (hw.trans hut.2)
  constructor
  · rintro ⟨v, hv, hbv, n, hn⟩
    have hbu : b ≤ u := by
      by_contra hno
      have hub : u ≤ b := (not_le.1 hno).le
      obtain ⟨w, hw, -, hwb, hvw⟩ := hC.right hb hub
        ((h.right u).tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (y u)
          (NNReal.coe_pos.2 (dl_pos n)))))
      have hh := hn w hw hwb
      simp only [min_eq_left (hC.le v hv), min_eq_left (hC.le w hw)] at hh
      linarith [hm v (hC.le v hv)]
    exact ⟨u, hur, hbu, hut.2⟩
  · rintro ⟨v, hvr, hbv, hvt⟩
    have hbu : b ≤ u := by
      by_contra hno
      have huv : u ≤ v := (not_le.1 hno).le.trans hbv
      have hvmin : ∀ w ≤ t, y v ≤ y w := fun w hw =>
        ((h.mem_iff v).1 hvr u huv).trans (hm w hw)
      have he := hu u v hut.2 hvt hm hvmin
      exact hno (he ▸ hbv)
    obtain ⟨r, hr, hmr⟩ := h.attains (zero_le : 0 ≤ b)
    have hlt : y u < y r := by
      refine lt_of_le_of_ne (hm r (hr.2.trans hbt)) ?_
      intro he
      have hrmin : ∀ w ≤ t, y r ≤ y w := fun w hw => he ▸ hm w hw
      have he' := hu u r hut.2 (hr.2.trans hbt) hm hrmin
      have hub : u = b := le_antisymm (he' ▸ hr.2) hbu
      exact hnb (hub ▸ hur)
    obtain ⟨m, hum, hmr'⟩ := exists_between hlt
    obtain ⟨v', hv', huv', -, hyv'⟩ := hC.right hC.top hut.2
      ((h.right u).tendsto.eventually (gt_mem_nhds hum))
    obtain ⟨n, hn⟩ := (tendsto_dl.eventually (gt_mem_nhds (sub_pos.2 hmr'))).exists
    refine ⟨v', hv', hbu.trans huv', n, fun w hw hwb => ?_⟩
    simp only [min_eq_left (hC.le v' hv'), min_eq_left (hC.le w hw)]
    linarith [hmr w ⟨zero_le, hwb⟩]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma neg_ident (hX : IsLevy X P)
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    IdentDistrib (fun ω t => -X t ω) (path X) P P := by
  have hneg : IsLevy (fun t ω => -X t ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  exact MoT.Pf.S27_F1.identDistrib_of_isLevy hneg hX
    (fun t => (neg_law (hLaw t)).identDistrib (hLaw t))

lemma record_meets_add (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    P {ω | (infSet (path X ω) ∩ Icc s t).Nonempty} +
      P {ω | (infSet (path X ω) ∩ Icc (t - s) t).Nonempty} = 1 := by
  obtain ⟨C, hC, hsC⟩ := exists_refl hst.le
  have hneg : IsLevy (fun r ω => -X r ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  have htr : Measurable (fun z : ℝ≥0 → ℝ => fun r => z (min r t)) :=
    Measurable.of_eval fun r => measurable_pi_apply _
  have hid := (reversal (fun r => (hm r).neg) hneg t).trans ((neg_ident hX hLaw).comp htr)
  have he : P {ω | (infSet (path X ω) ∩ Icc (t - s) t).Nonempty} =
      P {ω | (infSet (path X ω) ∩ Icc s t).Nonempty}ᶜ := by
    calc
      _ = P {ω | (fun r => X (min r t) ω) ∈ Low C (t - s)} := measure_congr (by
        filter_upwards [ae_good hX hm hLaw, not_record_at hX hm hLaw (tsub_pos_of_lt hst),
          unique_minimum hX hm hLaw hpoint t] with ω hg hn hu
        exact propext (low_direct tsub_le_self hC (hC.symm s hsC) hg hn hu).symm)
      _ = P {ω | (fun r => X (t - r) ω - X t ω) ∈ Low C (t - s)} := by
        change P ((fun ω r => X (min r t) ω) ⁻¹' Low C (t - s)) =
          P ((fun ω r => X (t - r) ω - X t ω) ⁻¹' Low C (t - s))
        simpa only [Pi.neg_apply, neg_sub_neg, Function.comp_def, path] using
          (hid.measure_mem_eq (measurableSet_Low hC.count (t - s))).symm
      _ = _ := measure_congr (by
        filter_upwards [ae_good hX hm hLaw] with ω hg
        exact propext (low_reversed hst.le hC hsC hg))
  have hnull : NullMeasurableSet {ω | (infSet (path X ω) ∩ Icc s t).Nonempty} P := by
    refine NullMeasurableSet.congr (MoT.S32L1A.measurableSet_meets hst.le
      (f := path X) fun u _ => hm u).nullMeasurableSet ?_
    filter_upwards [ae_good hX hm hLaw] with ω hg
    exact propext (hg.meets_iff hst.le)
  rw [he, measure_add_measure_compl₀ hnull, measure_univ]

#print axioms record_meets_add
end CriticalFK.P32.CauchyRecords
