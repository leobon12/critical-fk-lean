import CriticalFK.P221RawComponents
import CriticalFK.P211SweepFresh

/-! The revealing filtration of the unstopped tree. It records nonempty
cells even after the original stopping height; all fields remain restrictions
of the same ambient field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

def rawAlive (U : Window) (c : ℝ) (a : List ℕ) : Set (Fld U) :=
  {h | (points (sweepNode U c h a).domain).Nonempty}

def rawDom (U : Window) (c : ℝ) (a : List ℕ) (h : Fld U) : Window :=
  if h ∈ rawAlive U c a then (sweepNode U c h a).domain else ⊥

def rawMean (U : Window) (c : ℝ) (a : List ℕ) (h : Fld U) : ℝ :=
  if h ∈ rawAlive U c a then (sweepNode U c h a).mean * heightGap else 0

def rawLayer (U : Window) (c : ℝ) (a : List ℕ) (h : Fld U) : Layer :=
  if h ∈ rawAlive U c a then
    halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field else emptyLayer

@[instance_reducible]
def rawPast (U : Window) (c : ℝ) : ℕ → MeasurableSpace (Fld U)
  | 0 => ⊥
  | n + 1 => nextPast (rawPast U c n) fun a : Gen n => rawLayer U c a.val

variable {U : Window} {c : ℝ}

theorem rawLayer_eq {a : List ℕ} {h : Fld U} (ha : h ∈ rawAlive U c a) :
    rawLayer U c a h = twoValued (rawDom U c a h) (rawMean U c a h)
      heightGap heightGap (restrictField (rawDom U c a h) h) := by
  rw [rawLayer, rawDom, rawMean, ite_eq_left ha, ite_eq_left ha,
    ite_eq_left ha, P211.field_restrict]
  rfl

theorem mem_rawAlive_succ {a : List ℕ} {i : ℕ} {h : Fld U} :
    h ∈ rawAlive U c (a ++ [i]) ↔
      h ∈ rawAlive U c a ∧ CellIndex (rawDom U c a h) (rawLayer U c a h) i := by
  have hparent : h ∈ rawAlive U c (a ++ [i]) → h ∈ rawAlive U c a :=
    fun hh => hh.mono (P214.sweepNode_domain_subset U c h a [i])
  by_cases ha : h ∈ rawAlive U c a
  · rw [rawDom, rawLayer, ite_eq_left ha, ite_eq_left ha, and_iff_right ha]
    change (points (sweepNode U c h (a ++ [i])).domain).Nonempty ↔ _
    rw [P214.sweepNode_append_singleton]
    change (points (cell _ _ i)).Nonempty ↔ _
    exact ⟨fun ⟨z, hz⟩ => P202.index_of_mem hz, fun hi => ⟨_, P211.cell_nonempty hi⟩⟩
  · exact ⟨fun hh => (ha (hparent hh)).elim, fun hh => (ha hh.1).elim⟩

theorem raw_succ_data {a : List ℕ} {i : ℕ} {h : Fld U}
    (hh : h ∈ rawAlive U c (a ++ [i])) :
    rawDom U c (a ++ [i]) h = cell (rawDom U c a h) (rawLayer U c a h) i ∧
      rawMean U c (a ++ [i]) h = (rawLayer U c a h).label i := by
  have ha := (mem_rawAlive_succ.mp hh).1
  rw [rawDom, rawMean, ite_eq_left hh, ite_eq_left hh, rawDom, rawLayer,
    ite_eq_left ha, ite_eq_left ha, P214.sweepNode_append_singleton]
  exact ⟨rfl, div_mul_cancel₀ _ heightGap_pos.ne'⟩

theorem rawPast_mono {m n : ℕ} (h : m ≤ n) : rawPast U c m ≤ rawPast U c n :=
  monotone_nat_of_le_succ (f := rawPast U c)
    (fun n => (le_sup_left : rawPast U c n ≤ rawPast U c (n + 1))) h

theorem raw_meas_data (n : ℕ) : ∀ a : List ℕ, a.length = n →
    MeasurableSet[rawPast U c n] (rawAlive U c a) ∧
    Measurable[rawPast U c n] (rawDom U c a) ∧
    Measurable[rawPast U c n] (rawMean U c a) := by
  induction n with
  | zero =>
    intro a ha
    obtain rfl := List.length_eq_zero_iff.mp ha
    have h1 : rawAlive U c [] = {h : Fld U | (points U).Nonempty} := rfl
    have h2 : rawDom U c [] = fun _ : Fld U => if (points U).Nonempty then U else ⊥ := rfl
    have h3 : rawMean U c [] = fun _ : Fld U =>
        if (points U).Nonempty then c * heightGap else 0 := rfl
    rw [h1, h2, h3]
    exact ⟨MeasurableSet.const _, measurable_const, measurable_const⟩
  | succ n ih =>
    intro a ha
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = b ++ [i] := by
      rcases List.eq_nil_or_concat a with h | ⟨b, i, h⟩
      · simp [h] at ha
      · exact ⟨b, i, by simpa using h⟩
    have hb : b.length = n := by simpa using ha
    obtain ⟨h1, h2, _⟩ := ih b hb
    have hle : rawPast U c n ≤ rawPast U c (n + 1) := rawPast_mono n.le_succ
    have h2' : Measurable[rawPast U c (n + 1)] (rawDom U c b) := fun B hB => hle _ (h2 hB)
    have hr : Measurable[rawPast U c (n + 1)] (rawLayer U c b) :=
      meas_nextPast (rawPast U c n) (fun a : Gen n => rawLayer U c a.val) ⟨b, hb⟩
    have hl : Measurable[rawPast U c (n + 1)] fun h => (rawLayer U c b h).label i :=
      (P202.measurable_label_apply i).comp hr
    have hcell := @meas_cell (Fld U) (rawPast U c (n + 1)) _ _ h2' hr i
    have hal : MeasurableSet[rawPast U c (n + 1)] (rawAlive U c (b ++ [i])) := by
      have he : rawAlive U c (b ++ [i]) = rawAlive U c b ∩
          {h | CellIndex (rawDom U c b h) (rawLayer U c b h) i} := by
        ext h; exact mem_rawAlive_succ
      rw [he]
      exact (hle _ h1).inter ((h2'.prodMk hr) (P202.measurableSet_cellIndex i))
    refine ⟨hal, ?_, ?_⟩
    · have he : rawDom U c (b ++ [i]) = fun h => if h ∈ rawAlive U c (b ++ [i])
          then cell (rawDom U c b h) (rawLayer U c b h) i else ⊥ := by
        funext h
        by_cases hh : h ∈ rawAlive U c (b ++ [i])
        · rw [ite_eq_left hh, (raw_succ_data hh).1]
        · rw [ite_eq_right hh, rawDom, ite_eq_right hh]
      rw [he]; exact Measurable.ite hal hcell measurable_const
    · have he : rawMean U c (b ++ [i]) = fun h => if h ∈ rawAlive U c (b ++ [i])
          then (rawLayer U c b h).label i else 0 := by
        funext h
        by_cases hh : h ∈ rawAlive U c (b ++ [i])
        · rw [ite_eq_left hh, (raw_succ_data hh).2]
        · rw [ite_eq_right hh, rawMean, ite_eq_right hh]
      rw [he]; exact Measurable.ite hal hl measurable_const

theorem rawDom_le (a : List ℕ) (h : Fld U) : rawDom U c a h ≤ U := by
  unfold rawDom
  split_ifs
  · exact P214.sweepNode_domain_subset_root U c h a
  · exact bot_le

theorem raw_meas_layer_of (hs : TwoValuedFamilySpec twoValuedFamily) {n : ℕ}
    (hn : rawPast U c n ≤ (inferInstance : MeasurableSpace (Fld U)))
    (a : List ℕ) (ha : a.length = n) : Measurable (rawLayer U c a) := by
  obtain ⟨h1, h2, h3⟩ := raw_meas_data (U := U) (c := c) n a ha
  have h2' : Measurable (rawDom U c a) := fun B hB => hn _ (h2 hB)
  have h3' : Measurable (rawMean U c a) := fun B hB => hn _ (h3 hB)
  have h4 : Measurable fun h : Fld U =>
      lay U heightGap heightGap (rawDom U c a h, rawMean U c a h, h) :=
    (meas_lay hs U heightGap heightGap).comp (h2'.prodMk (h3'.prodMk measurable_id))
  have he : rawLayer U c a = fun h => if h ∈ rawAlive U c a then
      lay U heightGap heightGap (rawDom U c a h, rawMean U c a h, h) else emptyLayer := by
    funext h
    by_cases hh : h ∈ rawAlive U c a
    · rw [ite_eq_left hh, rawLayer_eq hh, lay_of_le (rawDom_le a h)]
    · rw [ite_eq_right hh, rawLayer, ite_eq_right hh]
  rw [he]
  exact Measurable.ite (hn _ h1) h4 measurable_const

theorem rawPast_le (hs : TwoValuedFamilySpec twoValuedFamily) (n : ℕ) :
    rawPast U c n ≤ (inferInstance : MeasurableSpace (Fld U)) := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact nextPast_le ih fun a => raw_meas_layer_of hs ih a.val a.property

theorem raw_past_gen (hs : TwoValuedFamilySpec twoValuedFamily) (n : ℕ) :
    Past U (rawPast U c n) (fun a : Gen n => rawAlive U c a.val)
      (fun a => rawDom U c a.val) (fun a => rawMean U c a.val) where
  le := rawPast_le hs n
  malive a := (raw_meas_data n a.val a.property).1
  mD a := (raw_meas_data n a.val a.property).2.1
  mμ a := (raw_meas_data n a.val a.property).2.2
  sub a h := rawDom_le a.val h
  disj a b hab h hh := by
    show Disjoint (points (rawDom U c a.val h)) (points (rawDom U c b.val h))
    rw [rawDom, rawDom, ite_eq_left hh.1, ite_eq_left hh.2]
    exact disjoint_left.mpr fun z hz hz' => hab (Subtype.ext
      (raw_address_unique U c h a.val b.val (a.property.trans b.property.symm) z hz hz'))

theorem raw_rec_gen (hs : TwoValuedFamilySpec twoValuedFamily) (n : ℕ) :
    Rec id (fun a : Gen n => rawAlive U c a.val) (fun a => rawDom U c a.val)
      (fun a => rawMean U c a.val) heightGap heightGap (fun a => rawLayer U c a.val) where
  on _ _ hh := rawLayer_eq hh
  off _ _ hh := ite_eq_right hh
  meas a := raw_meas_layer_of hs (rawPast_le hs n) a.val a.property

end CriticalFK.P221
