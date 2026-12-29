import CriticalFK.P2126Close
import CriticalFK.P2126Rare
import CriticalFK.P1688Born
import CriticalFK.P1688Null

/-! P2126: two labels of the key in one pool have different limits, for typical limit scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2126
open I01 P564 P1192 P1688

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales}

/-- An event of the samples in the chart event has at most the number of the lists of ranks times its largest mass for one list. -/
theorem chart_event_le (h : IsBlockExtraction p F L) (B : BorelReads) (j : ℕ) {E : Set (PalmSample × MosaicMarks)} (hE : MeasurableSet E) {β : ℝ≥0∞}
    (hβ : ∀ l, ((p.law.map (p.finite j)).prod (marksWith l)) E ≤ β) {A : Set (Ω × MosaicMarks)}
    (hA : ∀ z ∈ A, z ∈ finiteChartEvent p c bound j → (p.finite j z.1,z.2) ∈ E) :
    finiteChartMeasure p c bound j A ≤ (P551.rankBox_finite (mosaicRequests c.key.requests).length bound).toFinset.card * β := by
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P657.seeds_probability
  have hm : Measurable (p.finite j) := (h.1.1.2.1 j).2.1
  have hf : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1, z.2) := (hm.comp measurable_fst).prodMk measurable_snd
  set R := (P551.rankBox_finite (mosaicRequests c.key.requests).length bound).toFinset
  have e0 : mosaicMarkLaw = Measure.sum marksWith := by
    rw [mosaicMarkLaw, Measure.count, Measure.prod_sum_right]
    exact congrArg Measure.sum (funext fun l => Measure.prod_dirac l)
  have hT : MeasurableSet ((fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) ⁻¹' E ∩ box c bound) :=
    (hf hE).inter (MeasurableSet.univ.prod (MeasurableSet.univ.prod (P551.rankBox_finite _ _).measurableSet))
  have one : ∀ l, (p.law.prod (marksWith l)) ((fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) ⁻¹' E) ≤ β := by
    intro l
    have : IsProbabilityMeasure (p.law.map (p.finite j)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have e : (p.law.prod (marksWith l)).map (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) = (p.law.map (p.finite j)).prod (marksWith l) := by
      have := (Measure.map_prod_map p.law (marksWith l) hm measurable_id).symm
      rwa [Measure.map_id] at this
    rw [← Measure.map_apply hf hE, e]
    exact hβ l
  calc finiteChartMeasure p c bound j A ≤ (p.law.prod mosaicMarkLaw) ((fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) ⁻¹' E ∩ box c bound) := by
        rw [finiteChartMeasure, Measure.restrict_apply₀' (B.marks Ω p h.1 c bound j).1]
        exact measure_mono fun z hz => ⟨hA z hz.1 hz.2,event_box hz.2⟩
    _ = ∑' l, (p.law.prod (marksWith l)) ((fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) ⁻¹' E ∩ box c bound) := by
        rw [e0, Measure.prod_sum_right, Measure.sum_apply _ hT]
    _ = ∑ l ∈ R, (p.law.prod (marksWith l)) ((fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) ⁻¹' E ∩ box c bound) := by
        refine tsum_eq_sum fun l hl => measure_mono_null inter_subset_right ?_
        have hb : box (Ω := Ω) c bound = univ ×ˢ (univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound) := rfl
        rw [hb, Measure.prod_prod, marksWith, Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod (P551.rankBox_finite _ _).measurableSet)]
        have : (fun u : Seeds => (u,l)) ⁻¹' (univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound) = ∅ := by
          ext u
          simpa [R] using hl
        rw [this, measure_empty, mul_zero]
    _ ≤ ∑ l ∈ R, β := Finset.sum_le_sum fun l _ => (measure_mono inter_subset_left).trans (one l)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem no_requests : mosaicRequests (Encodable.encode ([] : MosaicRequests)) = [] := by simp [mosaicRequests]

/-- **At one size** two marked labels of one pool are close with small probability. -/
theorem marks_close_rare (h : IsBlockExtraction p F L) (B : BorelReads) {a : S12.Address} {k l : ℕ} (hkl : l ≠ k) (hk : (a,k+1) ∈ c.key.marks) (j : ℕ) {δ w : ℝ} (hδ : 0 < δ)
    (hw : 0 ≤ w) : finiteChartMeasure p c bound j {z | δ ≤ rimLength (p.finite j z.1) a ∧
      |(birthMarkValue (p.finite j z.1) (a,l+1) : ℝ) - (birthMarkValue (p.finite j z.1) (a,k+1) : ℤ)| ≤ w} ≤
        (P551.rankBox_finite (mosaicRequests c.key.requests).length bound).toFinset.card * ENNReal.ofReal ((7:ℕ) * ((2 * w + 1) / δ)) := by
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have hm : Measurable (p.finite j) := (h.1.1.2.1 j).2.1
  have : IsProbabilityMeasure (p.law.map (p.finite j)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hfair : Fair (p.law.map (p.finite j)) := by rw [(h.1.1.2.1 j).2.2]; exact fair_pair _
  refine chart_event_le h B j (near_measurable (p.scale j) (Encodable.encode ([] : MosaicRequests)) a {l} (k+1) 7 δ w)
    (fun r => near_le hfair (marksWith r) _ _ a {l} (k+1) 7 hδ hw) ?_
  rintro z ⟨h1,h2⟩ hz
  have hb := (mark_born hz.2 hk).birth
  obtain ⟨d,hd,⟨D,pos,rfl⟩,h3⟩ := id hb
  have hC := P964.clear_mosaic a hd
  have e : rimOf (p.finite j z.1) a = D.boundary := by simp [rimOf, hd, freshCaller]
  have e' : rimLength (p.finite j z.1) a = D.boundary.length := by simp [rimLength_eq hd, freshCaller]
  have hl : (rimOf (p.finite j z.1) a).length = rimLength (p.finite j z.1) a := by rw [e,e']
  have hn : D.boundary.Nodup := List.nodup_rotate.1 hC.nodup
  refine ⟨hb,e ▸ hn,?_,by rw [hl]; exact h1,?_,?_⟩
  · rw [hl]; exact_mod_cast hδ.trans_le h1
  · set ps := finiteMosaicPieces (p.finite j z.1) (p.scale j) (Encodable.encode ([] : MosaicRequests)) z.2
    have hbr : (breaks ps (Encodable.encode ([] : MosaicRequests)) a).card ≤ 2 := by
      refine (Finset.card_le_card (t := {0,(rimOf (p.finite j z.1) a).length}) fun i hi => ?_).trans Finset.card_le_two
      simp only [breaks, no_requests, List.length_nil, not_lt_zero, false_and, exists_false, or_false, Finset.mem_filter] at hi
      simpa using hi.2
    unfold obst
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans hbr) (Finset.card_image_le.trans hbr))) Finset.card_le_two))
      (Finset.card_image_le.trans (Finset.card_erase_le.trans (Finset.card_singleton l).le))).trans ?_
    norm_num
  · refine ⟨birthMarkValue (p.finite j z.1) (a,l+1),?_,h2⟩
    unfold obst
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨l,Finset.mem_erase.2 ⟨hkl,by simp⟩,rfl⟩)

/-- **Two labels of the key in one pool have different limits.** -/
theorem places_apart (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ) :
    ∀ᵐ s ∂scaleLaw p L c bound, ∀ g : S12.Address → EntryFrame, (∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) →
      ∀ a ∈ chartCallers c, ∀ k l, (a,k+1) ∈ c.key.marks → (a,l+1) ∈ c.key.marks → place c s g a k = place c s g a l → k = l := by
  let T : S12.Address → ℕ → ℕ → ℕ → Set ChartScales := fun a k l M => {s | ∃ g : S12.Address → EntryFrame,
    (∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) ∧ a ∈ chartCallers c ∧ (a,k+1) ∈ c.key.marks ∧ (a,l+1) ∈ c.key.marks ∧
      l ≠ k ∧ 1 / ((M:ℝ) + 1) < width g a ∧ width g a < (M:ℝ) + 1 ∧ place c s g a k = place c s g a l}
  suffices hT : ∀ a k l M, ∀ᵐ s ∂scaleLaw p L c bound, s ∉ T a k l M by
    filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun k => ae_all_iff.2 fun l => ae_all_iff.2 fun M => hT a k l M] with s hs g hg a ha k l hk hl he
    by_contra hne
    obtain ⟨M1,h1⟩ := exists_nat_one_div_lt (width_pos hg ha)
    obtain ⟨M2,h2⟩ := exists_nat_gt (width g a)
    have hle1 : (M1:ℝ) ≤ (max M1 M2 : ℕ) := by exact_mod_cast le_max_left _ _
    have hle2 : (M2:ℝ) ≤ (max M1 M2 : ℕ) := by exact_mod_cast le_max_right _ _
    refine hs a k l (max M1 M2) ⟨g,hg,ha,hk,hl,fun h => hne h.symm,lt_of_le_of_lt ?_ h1,by linarith,he⟩
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  intro a k l M
  by_cases hkl : l ≠ k ∧ (a,k+1) ∈ c.key.marks
  swap
  · exact .of_forall fun s ⟨g,_,_,h1,_,h2,_⟩ => hkl ⟨h2,h1⟩
  obtain ⟨hkl,hk⟩ := hkl
  set K : ℝ := (M:ℝ) + 1
  have hK : 0 < K := by positivity
  let N : ℝ≥0∞ := (P551.rankBox_finite (mosaicRequests c.key.requests).length bound).toFinset.card
  refine rare_null h hc B bound (A := fun ε j z => p.scale j / K ≤ rimLength (p.finite j z.1) a ∧
    |(birthMarkValue (p.finite j z.1) (a,l+1) : ℝ) - (birthMarkValue (p.finite j z.1) (a,k+1) : ℤ)| ≤ ε * K * p.scale j)
    (C := N * ENNReal.ofReal (15 * K ^ 2)) ?_ (by finiteness) ?_
  · rintro s ⟨g,hg,ha,-,hl,-,w1,w2,he⟩ ε hε
    have hη : 0 < min (width g a - 1 / K) (K - width g a) := lt_min (sub_pos.2 w1) (sub_pos.2 w2)
    refine ((((surely_width hg ha hη).and (surely_place h hc B hg ha hk (half_pos hε))).and (surely_place h hc B hg ha hl (half_pos hε))).and
      ((surely_near hg one_pos).and (surely_large h 0))).mono fun j z ⟨⟨⟨h1,h2⟩,h3⟩,h4,hP⟩ => ?_
    obtain ⟨d,hd,-⟩ := h4 a ha
    obtain ⟨h5,h6⟩ := abs_lt.1 h1
    have h7 := min_le_left (width g a - 1 / K) (K - width g a)
    have h8 := min_le_right (width g a - 1 / K) (K - width g a)
    have r1 : 1 / K < (rimLength (p.finite j z.1) a : ℝ) / p.scale j := by linarith
    have r2 : (rimLength (p.finite j z.1) a : ℝ) / p.scale j < K := by linarith
    rw [lt_div_iff₀ hP] at r1
    rw [div_lt_iff₀ hP] at r2
    have r0 : (0:ℝ) < rimLength (p.finite j z.1) a := lt_trans (by positivity) r1
    refine ⟨by rw [div_eq_mul_one_div, mul_comm]; exact r1.le,?_⟩
    rw [label_mark hd, ← rimLength_eq hd] at h2 h3
    rw [← he] at h3
    have h9 := (abs_sub_le ((birthMarkValue (p.finite j z.1) (a,l+1) : ℝ) / rimLength (p.finite j z.1) a) (place c s g a k)
      ((birthMarkValue (p.finite j z.1) (a,k+1) : ℝ) / rimLength (p.finite j z.1) a))
    rw [abs_sub_comm (place c s g a k)] at h9
    have h10 := h9.trans_lt (add_lt_add h3 h2)
    rw [add_halves, ← sub_div, abs_div, abs_of_pos r0, div_lt_iff₀ r0] at h10
    refine h10.le.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left r2.le hε.le
  · intro ε hε
    filter_upwards [h.1.1.1.eventually_gt_atTop (max 0 (7 / (ε * K)))] with j hj
    have hP : 0 < p.scale j := (le_max_left _ _).trans_lt hj
    have hP' := (le_max_right _ _).trans_lt hj
    rw [div_lt_iff₀ (by positivity)] at hP'
    refine (marks_close_rare h B hkl hk j (div_pos hP hK) (by positivity)).trans ?_
    rw [mul_assoc N, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have e : (((7:ℕ):ℝ) * ((2 * (ε * K * p.scale j) + 1) / (p.scale j / K))) = 14 * K ^ 2 * ε + 7 * K / p.scale j := by
      push_cast; field_simp; ring
    rw [e]
    have : 7 * K / p.scale j ≤ K ^ 2 * ε := by
      rw [div_le_iff₀ hP]
      nlinarith
    linarith

#print axioms places_apart
end CriticalFK.P2126
