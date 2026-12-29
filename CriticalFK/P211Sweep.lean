import CriticalFK.P211Transfer
import CriticalFK.P214Disjoint

/-! P211: the half-layer sweep as a revealing: past, freshness and disks at every generation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

theorem gap_pos : 0 < heightGap := heightGap_pos

theorem field_restrict (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) :
    (sweepNode U c h a).field = restrictField (sweepNode U c h a).domain h := by
  induction a using List.reverseRecOn with
  | nil => exact (Lib.N21_2.restrictField_self (U := U) h).symm
  | append_singleton a i ih =>
      rw [P214.sweepNode_append_singleton]
      show restrictField _ (sweepNode U c h a).field = restrictField _ h
      rw [ih]
      exact Lib.N28_2Fin.restrict_restrict (P202.cell_le' _ _ _) (P214.sweepNode_domain_subset_root U c h a) h

abbrev Gen (n : ℕ) : Type := {a : List ℕ // a.length = n}

variable (U : Window) (c : ℝ)

def alv (a : List ℕ) : Set (Fld U) :=
  {h | (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true}

def dom (a : List ℕ) (h : Fld U) : Window := if h ∈ alv U c a then (sweepNode U c h a).domain else ⊥

def men (a : List ℕ) (h : Fld U) : ℝ := if h ∈ alv U c a then (sweepNode U c h a).mean * heightGap else 0

def rec' (a : List ℕ) (h : Fld U) : Layer :=
  if h ∈ alv U c a then halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean (sweepNode U c h a).field
  else emptyLayer

/-- The past before generation `n`. -/
@[instance_reducible]
def pst : ℕ → MeasurableSpace (Fld U)
  | 0 => ⊥
  | n + 1 => nextPast (pst n) fun a : Gen n => rec' U c a.1

variable {U c}

theorem rec_eq {a : List ℕ} {h : Fld U} (ha : h ∈ alv U c a) :
    rec' U c a h = twoValued (dom U c a h) (men U c a h) heightGap heightGap (restrictField (dom U c a h) h) := by
  rw [rec', dom, men, ite_eq_left ha, ite_eq_left ha, ite_eq_left ha, field_restrict]
  rfl

theorem mem_alv_succ {a : List ℕ} {i : ℕ} {h : Fld U} : h ∈ alv U c (a ++ [i]) ↔
    h ∈ alv U c a ∧ CellIndex (dom U c a h) (rec' U c a h) i ∧
      (rec' U c a h).label i / heightGap ≠ c - 2 ∧ (rec' U c a h).label i / heightGap ≠ c + 2 := by
  by_cases ha : h ∈ alv U c a
  · have h1 : dom U c a h = (sweepNode U c h a).domain := ite_eq_left ha
    have h2 : rec' U c a h = halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean (sweepNode U c h a).field :=
      ite_eq_left ha
    rw [h1, h2]
    simp only [alv, mem_ofPred_eq, P214.sweepNode_append_singleton, nextHalf, decide_eq_true_eq] at ha ⊢
    tauto
  · refine ⟨fun h' => absurd ?_ ha, fun h' => absurd h'.1 ha⟩
    have := h'.1
    rw [P214.sweepNode_append_singleton] at this
    exact P214.nextHalf_present_parent _ _ _ this

theorem succ_data {a : List ℕ} {i : ℕ} {h : Fld U} (hh : h ∈ alv U c (a ++ [i])) :
    dom U c (a ++ [i]) h = cell (dom U c a h) (rec' U c a h) i ∧
      men U c (a ++ [i]) h = (rec' U c a h).label i := by
  have ha := (mem_alv_succ.1 hh).1
  rw [dom, men, ite_eq_left hh, ite_eq_left hh, dom, rec', ite_eq_left ha, ite_eq_left ha, P214.sweepNode_append_singleton]
  exact ⟨rfl, div_mul_cancel₀ _ gap_pos.ne'⟩

theorem pst_mono {m n : ℕ} (h : m ≤ n) : pst U c m ≤ pst U c n :=
  monotone_nat_of_le_succ (f := pst U c) (fun n => (le_sup_left : pst U c n ≤ pst U c (n + 1))) h

/-- The data of generation `n` belong to the past. -/
theorem meas_data (n : ℕ) : ∀ a : List ℕ, a.length = n → MeasurableSet[pst U c n] (alv U c a) ∧
    Measurable[pst U c n] (dom U c a) ∧ Measurable[pst U c n] (men U c a) := by
  induction n with
  | zero =>
    intro a ha
    obtain rfl := List.length_eq_zero_iff.1 ha
    have h1 : alv U c [] = univ := by ext h; simp [alv, sweepNode, rootNode]
    have h2 : dom U c [] = fun _ => U := by funext h; rw [dom, ite_eq_left (h1 ▸ mem_univ h)]; rfl
    have h3 : men U c [] = fun _ => c * heightGap := by funext h; rw [men, ite_eq_left (h1 ▸ mem_univ h)]; rfl
    rw [h1, h2, h3]
    exact ⟨MeasurableSet.univ, measurable_const, measurable_const⟩
  | succ n ih =>
    intro a ha
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = b ++ [i] := by
      rcases List.eq_nil_or_concat a with h | ⟨b, i, h⟩
      · simp [h] at ha
      · exact ⟨b, i, by simpa using h⟩
    have hb : b.length = n := by simpa using ha
    obtain ⟨h1, h2, h3⟩ := ih b hb
    have hle : pst U c n ≤ pst U c (n + 1) := pst_mono n.le_succ
    have h2' : Measurable[pst U c (n + 1)] (dom U c b) := fun B hB => hle _ (h2 hB)
    have hr : Measurable[pst U c (n + 1)] (rec' U c b) :=
      meas_nextPast (pst U c n) (fun a : Gen n => rec' U c a.1) ⟨b, hb⟩
    have hl : Measurable[pst U c (n + 1)] fun h => (rec' U c b h).label i := (P202.measurable_label_apply i).comp hr
    have hl' : Measurable[pst U c (n + 1)] fun h => (rec' U c b h).label i / heightGap := hl.div_const _
    have hcell := @meas_cell (Fld U) (pst U c (n + 1)) _ _ h2' hr i
    have hal : MeasurableSet[pst U c (n + 1)] (alv U c (b ++ [i])) := by
      have e : alv U c (b ++ [i]) = alv U c b ∩ ({h | CellIndex (dom U c b h) (rec' U c b h) i} ∩
          ((fun h => (rec' U c b h).label i / heightGap) ⁻¹' {c - 2}ᶜ ∩
            (fun h => (rec' U c b h).label i / heightGap) ⁻¹' {c + 2}ᶜ)) := by
        ext h; exact mem_alv_succ
      rw [e]
      exact (hle _ h1).inter (((h2'.prodMk hr) (P202.measurableSet_cellIndex i)).inter
        ((hl' (measurableSet_singleton _).compl).inter (hl' (measurableSet_singleton _).compl)))
    refine ⟨hal, ?_, ?_⟩
    · have e : dom U c (b ++ [i]) = fun h => if h ∈ alv U c (b ++ [i]) then cell (dom U c b h) (rec' U c b h) i else ⊥ := by
        funext h
        by_cases hh : h ∈ alv U c (b ++ [i])
        · rw [ite_eq_left hh, (succ_data hh).1]
        · rw [ite_eq_right hh, dom, ite_eq_right hh]
      rw [e]; exact Measurable.ite hal hcell measurable_const
    · have e : men U c (b ++ [i]) = fun h => if h ∈ alv U c (b ++ [i]) then (rec' U c b h).label i else 0 := by
        funext h
        by_cases hh : h ∈ alv U c (b ++ [i])
        · rw [ite_eq_left hh, (succ_data hh).2]
        · rw [ite_eq_right hh, men, ite_eq_right hh]
      rw [e]; exact Measurable.ite hal hl measurable_const

theorem dom_le (a : List ℕ) (h : Fld U) : dom U c a h ≤ U := by
  unfold dom
  split_ifs
  · exact P214.sweepNode_domain_subset_root U c h a
  · exact bot_le

/-- The ambient measurability of the records. -/
theorem meas_rec_of (hs : TwoValuedFamilySpec twoValuedFamily) {n : ℕ}
    (hn : pst U c n ≤ (inferInstance : MeasurableSpace (Fld U))) (a : List ℕ) (ha : a.length = n) :
    Measurable (rec' U c a) := by
  obtain ⟨h1, h2, h3⟩ := meas_data (U := U) (c := c) n a ha
  have h2' : Measurable (dom U c a) := fun B hB => hn _ (h2 hB)
  have h3' : Measurable (men U c a) := fun B hB => hn _ (h3 hB)
  have h4 : Measurable fun h : Fld U => lay U heightGap heightGap (dom U c a h, men U c a h, h) :=
    (meas_lay hs U heightGap heightGap).comp (h2'.prodMk (h3'.prodMk measurable_id))
  have e : rec' U c a = fun h => if h ∈ alv U c a then lay U heightGap heightGap (dom U c a h, men U c a h, h)
      else emptyLayer := by
    funext h
    by_cases hh : h ∈ alv U c a
    · rw [ite_eq_left hh, rec_eq hh, lay_of_le (dom_le a h)]
    · rw [ite_eq_right hh, rec', ite_eq_right hh]
  rw [e]; exact Measurable.ite (hn _ h1) h4 measurable_const

theorem pst_le (hs : TwoValuedFamilySpec twoValuedFamily) (n : ℕ) :
    pst U c n ≤ (inferInstance : MeasurableSpace (Fld U)) := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact nextPast_le ih fun a => meas_rec_of hs ih a.1 a.2

theorem meas_rec (hs : TwoValuedFamilySpec twoValuedFamily) (a : List ℕ) : Measurable (rec' U c a) :=
  meas_rec_of hs (pst_le hs a.length) a rfl

theorem past_gen (hs : TwoValuedFamilySpec twoValuedFamily) (n : ℕ) :
    Past U (pst U c n) (fun a : Gen n => alv U c a.1) (fun a => dom U c a.1) (fun a => men U c a.1) where
  le := pst_le hs n
  malive a := (meas_data n a.1 a.2).1
  mD a := (meas_data n a.1 a.2).2.1
  mμ a := (meas_data n a.1 a.2).2.2
  sub a h := dom_le a.1 h
  disj a b hab h hh := by
    have h1 : dom U c a.1 h = (sweepNode U c h a.1).domain := ite_eq_left hh.1
    have h2 : dom U c b.1 h = (sweepNode U c h b.1).domain := ite_eq_left hh.2
    show Disjoint (points (dom U c a.1 h)) (points (dom U c b.1 h))
    rw [h1, h2]
    exact disjoint_left.2 fun z hz hz' => hab (Subtype.ext
      (P214.sweepNode_address_unique U c h a.1 b.1 (a.2.trans b.2.symm) hh.1.1 hh.2.1 z hz hz'))

theorem rec_gen (hs : TwoValuedFamilySpec twoValuedFamily) (n : ℕ) :
    Rec id (fun a : Gen n => alv U c a.1) (fun a => dom U c a.1) (fun a => men U c a.1) heightGap heightGap
      (fun a => rec' U c a.1) where
  on _ _ hh := rec_eq hh
  off _ _ hh := ite_eq_right hh
  meas a := meas_rec hs a.1

end CriticalFK.P211
