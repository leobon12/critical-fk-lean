import CriticalFK.P1192Near

/-! P1192: regular entry data form a Borel set; the limit header of good frames is regular. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1192
open I01 P564

theorem all_measurable {X ι : Type*} [MeasurableSpace X] [Countable ι] {A : ι → X → Prop}
    (h : ∀ i, MeasurableSet {x | A i x}) : MeasurableSet {x | ∀ i, A i x} := by
  convert MeasurableSet.iInter h using 1
  ext x
  simp

theorem some_measurable {X ι : Type*} [MeasurableSpace X] [Countable ι] {A : ι → X → Prop}
    (h : ∀ i, MeasurableSet {x | A i x}) : MeasurableSet {x | ∃ i, A i x} := by
  convert MeasurableSet.iUnion h using 1
  ext x
  simp

/-- The label is a real number between the two ends. -/
theorem between_measurable {X : Type*} [MeasurableSpace X] {f : X → Unit ⊕ ℝ} {a b : X → ℝ}
    (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | ∃ r ∈ Ioo (a x) (b x), f x = .inr r} := by
  have hv : Measurable fun q : Unit ⊕ ℝ => q.elim (fun _ => (0:ℝ)) id :=
    measurable_fun_sum measurable_const measurable_id
  have h1 : MeasurableSet {x | f x ∈ range (Sum.inr : ℝ → Unit ⊕ ℝ)} := hf measurableSet_range_inr
  have h2 : MeasurableSet {x | a x < (f x).elim (fun _ => (0:ℝ)) id} :=
    measurableSet_lt ha (hv.comp hf)
  have h3 : MeasurableSet {x | (f x).elim (fun _ => (0:ℝ)) id < b x} :=
    measurableSet_lt (hv.comp hf) hb
  convert h1.inter (h2.inter h3) using 1
  ext x
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨⟨r,h.symm⟩,?_,?_⟩
    · change a x < (f x).elim _ _; rw [h]; exact hr.1
    · change (f x).elim _ _ < b x; rw [h]; exact hr.2
  · rintro ⟨⟨r,h⟩,h2,h3⟩
    change a x < (f x).elim _ _ at h2
    change (f x).elim _ _ < b x at h3
    rw [← h] at h2 h3
    exact ⟨r,⟨h2,h3⟩,h.symm⟩

/-- Density with rational ends. -/
theorem dense_iff {lo hi : ℝ} {A : ℝ → ℝ → Prop} (hA : ∀ a b a' b', a ≤ a' → b' ≤ b → A a' b' → A a b) :
    (∀ a b, lo ≤ a → a < b → b ≤ hi → A a b) ↔
      ∀ a b : ℚ, lo ≤ a → (a:ℝ) < b → (b:ℝ) ≤ hi → A a b := by
  refine ⟨fun h a b => h a b, fun h a b h1 h2 h3 => ?_⟩
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h2
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hr'
  exact hA _ _ _ _ hr.le ht'.le (h r t (h1.trans hr.le) ht (ht'.le.trans h3))

theorem regularEntry_measurable :
    MeasurableSet {q : (Unit ⊕ ℝ) × EntryMode × EntryExtra | RegularEntry q.1 q.2.1 q.2.2} := by
  have hs : Measurable fun q : (Unit ⊕ ℝ) × EntryMode × EntryExtra => q.1 := measurable_fst
  have hm : Measurable fun q : (Unit ⊕ ℝ) × EntryMode × EntryExtra => q.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hl : ∀ k, Measurable fun q : (Unit ⊕ ℝ) × EntryMode × EntryExtra => q.2.1.2.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_fst.comp measurable_snd))))
  have hf : ∀ k, Measurable fun q : (Unit ⊕ ℝ) × EntryMode × EntryExtra => q.2.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have ha : Measurable fun q : (Unit ⊕ ℝ) × EntryMode × EntryExtra => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hb : Measurable fun q : (Unit ⊕ ℝ) × EntryMode × EntryExtra => q.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hsing : MeasurableSingletonClass (Unit ⊕ ℝ) := by
    refine ⟨fun x => ?_⟩
    cases x with
    | inl u => rw [← image_singleton]; exact measurableSet_inl_image.2 (measurableSet_singleton u)
    | inr r => rw [← image_singleton]; exact measurableSet_inr_image.2 (measurableSet_singleton r)
  obtain ⟨_,_,_⟩ := (good_of Unit).sum (good_of ℝ)
  have hT : T2Space (Unit ⊕ ℝ) := inferInstance
  have hpos : MeasurableSet {q : (Unit ⊕ ℝ) × EntryMode × EntryExtra | ∃ r, 0 < r ∧ q.1 = .inr r} := by
    have : MeasurableSet (Sum.inr '' (Ioi (0:ℝ)) : Set (Unit ⊕ ℝ)) :=
      measurableSet_inr_image.2 measurableSet_Ioi
    convert hs this using 1
    ext q
    exact exists_congr fun r => and_congr Iff.rfl eq_comm
  have hbool : ∀ (h : (Unit ⊕ ℝ) × EntryMode × EntryExtra → Bool), Measurable h → ∀ b,
      MeasurableSet {q | h q = b} := fun h hh b => hh (measurableSet_singleton b)
  have hdense : ∀ q : (Unit ⊕ ℝ) × EntryMode × EntryExtra,
      (∀ a b, q.2.2.2.1 ≤ a → a < b → b ≤ q.2.2.2.2 →
        ∃ k, q.2.2.1 k = true ∧ ∃ x ∈ Ioo a b, q.2.1.2.2.1 k = .inr x) ↔
      ∀ a b : ℚ, q.2.2.2.1 ≤ a → (a:ℝ) < b → (b:ℝ) ≤ q.2.2.2.2 →
        ∃ k, q.2.2.1 k = true ∧ ∃ x ∈ Ioo (a:ℝ) b, q.2.1.2.2.1 k = .inr x := fun q =>
    dense_iff (A := fun a b => ∃ k, q.2.2.1 k = true ∧ ∃ x ∈ Ioo a b, q.2.1.2.2.1 k = .inr x)
      fun a b a' b' h1 h2 ⟨k,hk,x,hx,h⟩ => ⟨k,hk,x,⟨h1.trans_lt hx.1,hx.2.trans_le h2⟩,h⟩
  simp only [RegularEntry, hdense]
  refine (hs (measurableSet_singleton _)).union (hpos.inter ((hbool _ hm true).union ?_))
  refine (measurableSet_le measurable_const ha).inter ((measurableSet_lt ha hb).inter
    ((measurableSet_le hb measurable_const).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))))
  · refine all_measurable fun k => ?_
    exact ((hbool _ (hf k) false).inter (hl k (measurableSet_singleton _))).union
      ((hbool _ (hf k) true).inter (between_measurable (hl k) ha hb))
  · refine all_measurable fun k => all_measurable fun n => ?_
    exact MeasurableSet.imp (hbool _ (hf k) true)
      (MeasurableSet.imp (measurableSet_eq_fun (hl k) (hl n)) (MeasurableSet.const _))
  · refine all_measurable fun a => all_measurable fun b => ?_
    refine MeasurableSet.imp (measurableSet_le ha measurable_const) (MeasurableSet.imp
      (MeasurableSet.const _) (MeasurableSet.imp (measurableSet_le measurable_const hb) ?_))
    refine some_measurable fun k => ?_
    exact (hbool _ (hf k) true).inter (between_measurable (hl k) measurable_const measurable_const)

theorem regularHeader_measurable : MeasurableSet {h : ScaledHeader | RegularHeader h} := by
  refine all_measurable fun i => ?_
  have : Measurable fun h : ScaledHeader => (h.1.2 i,h.1.1.2 i,h.2 i) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
      (((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  exact this regularEntry_measurable

/-- The labels of the pool of g are dense in [0,1]. -/
def Fills (g : EntryFrame) (w : World) : Prop :=
  g.present = true → g.fresh = false → ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∃ k, w.1 g.pool k ∈ Ioo a b

/-- What the header reads beside the mode, at the limit entry. -/
def EntryFrame.extra (g : EntryFrame) (w : World) : EntryExtra :=
  (fun k => insideLabel ((g.mode w).2.2.1 k),g.ends)

theorem frame_regular {g : EntryFrame} {w : World}
    (hg : g.present = true → 0 < g.size ∧ (g.fresh = false → g.Arc))
    (hw : Avoids g w) (hf : Fills g w) : RegularEntry g.scaled (g.mode w) (g.extra w) := by
  by_cases h1 : g.present = true
  swap
  · left; simp [EntryFrame.scaled, h1]
  refine .inr ⟨⟨g.size,(hg h1).1,by simp [EntryFrame.scaled, h1]⟩,?_⟩
  cases h2 : g.fresh with
  | true => left; simp [EntryFrame.mode, h1, h2]
  | false =>
    right
    have hA := (hg h1).2 h2
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := id hA
    have hl : ∀ k, (g.mode w).2.2.1 k = .inr (g.place (w.1 g.pool k)) := fun k => by
      simp [EntryFrame.mode, EntryFrame.labels, h1, h2]
    have he : (g.extra w).2 = (g.start,g.stop) := by simp [EntryFrame.extra, EntryFrame.ends, h1, h2]
    have he1 : (g.extra w).2.1 = g.start := by rw [he]
    have he2 : (g.extra w).2.2 = g.stop := by rw [he]
    have hi : ∀ k, (g.extra w).1 k = decide (g.place (w.1 g.pool k) < 1) := fun k => by
      change insideLabel ((g.mode w).2.2.1 k) = _
      rw [hl]; rfl
    have hin : ∀ u, g.lo < u ∧ u < g.hi → g.place u = g.start + g.slope * (u - g.lo) :=
      fun u h => by rw [EntryFrame.place, ite_eq_left h]
    have hstop : g.stop = g.start + g.slope * (g.hi - g.lo) := rfl
    rw [he1, he2]
    refine ⟨a4,?_,a6,fun k => ?_,fun k n h3 h4 => ?_,fun a b h3 h4 h5 => ?_⟩
    · rw [hstop]; have := mul_pos a5 (sub_pos.2 a2); linarith
    · by_cases h : g.lo < w.1 g.pool k ∧ w.1 g.pool k < g.hi
      · right
        refine ⟨by rw [hi]; exact decide_eq_true (place_lt hA h),_,?_,hl k⟩
        rw [hin _ h, hstop]
        have b1 := mul_pos a5 (sub_pos.2 h.1)
        have b2 := mul_lt_mul_of_pos_left (sub_lt_sub_right h.2 g.lo) a5
        constructor <;> linarith
      · left
        have := (place_eq_one hA _).2 h
        rw [hi, hl, this]
        exact ⟨by simp,rfl⟩
    · rw [hi] at h3
      have h5 := of_decide_eq_true h3
      refine labels_distinct (fun _ _ => hA) hw k n (g.place (w.1 g.pool k)) ?_ ?_ h5.ne
      · simp [EntryFrame.labels, h1, h2]
      · rw [hl, hl] at h4
        simp [EntryFrame.labels, h1, h2, Sum.inr.inj h4]
    · have hinv : ∀ x, g.start ≤ x → x ≤ g.stop → 0 ≤ g.lo + (x - g.start) / g.slope ∧
          g.lo + (x - g.start) / g.slope ≤ g.hi := fun x x1 x2 => by
        constructor
        · have := div_nonneg (sub_nonneg.2 x1) a5.le; linarith
        · have : (x - g.start) / g.slope ≤ g.hi - g.lo := by
            rw [div_le_iff₀ a5]; rw [hstop] at x2; linarith
          linarith
      obtain ⟨k,k1,k2⟩ := hf h1 h2 (g.lo + (a - g.start) / g.slope)
        (g.lo + (b - g.start) / g.slope) (hinv a h3 (h4.le.trans h5)).1
        (by have := div_lt_div_of_pos_right (sub_lt_sub_right h4 g.start) a5; linarith)
        ((hinv b (h3.trans h4.le) h5).2.trans a3)
      have m1 : (a - g.start) / g.slope < w.1 g.pool k - g.lo := by linarith
      have m2 : w.1 g.pool k - g.lo < (b - g.start) / g.slope := by linarith
      rw [div_lt_iff₀ a5] at m1
      rw [lt_div_iff₀ a5] at m2
      have h : g.lo < w.1 g.pool k ∧ w.1 g.pool k < g.hi := by
        constructor
        · have := div_nonneg (sub_nonneg.2 h3) a5.le; linarith
        · have := (hinv b (h3.trans h4.le) h5).2; linarith
      refine ⟨k,by rw [hi]; exact decide_eq_true (place_lt hA h),_,?_,hl k⟩
      rw [hin _ h]
      constructor <;> linarith

#print axioms regularHeader_measurable
#print axioms frame_regular
end CriticalFK.P1192
