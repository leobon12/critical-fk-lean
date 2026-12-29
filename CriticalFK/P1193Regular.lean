import CriticalFK.P564Entries
import CriticalFK.P564Topology

/-! P1193: the regular data of one entry form a G-delta set. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
namespace CriticalFK.P1193
open I01 P564

/-- All limit data of one entry: size, mode, position of the labels. -/
abbrev Entry := (Unit ⊕ ℝ) × EntryMode × EntryExtra

def regular : Set Entry := {x | RegularEntry x.1 x.2.1 x.2.2}

theorem good_entry : Good Entry :=
  ((good_of Unit).sum (good_of ℝ)).prod (good_mode.prod ((good_of (ℕ → Bool)).prod ((good_of ℝ).prod (good_of ℝ))))

theorem gd_and {X : Type*} [TopologicalSpace X] {p q : X → Prop} (hp : IsGδ {x | p x}) (hq : IsGδ {x | q x}) :
    IsGδ {x | p x ∧ q x} := hp.inter hq

theorem gd_or {X : Type*} [TopologicalSpace X] {p q : X → Prop} (hp : IsGδ {x | p x}) (hq : IsGδ {x | q x}) :
    IsGδ {x | p x ∨ q x} := hp.union hq

theorem gd_all {X ι : Type*} [TopologicalSpace X] [Countable ι] {p : ι → X → Prop} (h : ∀ i, IsGδ {x | p i x}) :
    IsGδ {x | ∀ i, p i x} := by
  rw [setOf_forall]
  exact IsGδ.iInter h

/-- The number of a label. -/
def val : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id

theorem val_continuous : Continuous val := continuous_const.sumElim continuous_id

theorem inside_iff (a b : ℝ) (s : Unit ⊕ ℝ) :
    (∃ y ∈ Ioo a b, s = .inr y) ↔ s ∈ range (Sum.inr : ℝ → Unit ⊕ ℝ) ∧ a < val s ∧ val s < b := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, hy.1, hy.2⟩
  · rintro ⟨⟨y, rfl⟩, h1, h2⟩
    exact ⟨y, ⟨h1, h2⟩, rfl⟩

theorem open_inside {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {s : X → Unit ⊕ ℝ} (ha : Continuous a)
    (hb : Continuous b) (hs : Continuous s) : IsOpen {x | ∃ y ∈ Ioo (a x) (b x), s x = .inr y} := by
  simp only [inside_iff]
  exact (isOpen_range_inr.preimage hs).inter
    ((isOpen_lt ha (val_continuous.comp hs)).inter (isOpen_lt (val_continuous.comp hs) hb))

/-- Density of the labels is a statement on rational intervals. -/
theorem dense_iff (m : EntryMode) (e : EntryExtra) :
    (∀ a b, e.2.1 ≤ a → a < b → b ≤ e.2.2 → ∃ k, e.1 k = true ∧ ∃ x ∈ Ioo a b, m.2.2.1 k = .inr x) ↔
      ∀ p : ℚ × ℚ, (p.1 : ℝ) < e.2.1 ∨ e.2.2 < (p.2 : ℝ) ∨ p.2 ≤ p.1 ∨
        ∃ k, e.1 k = true ∧ ∃ x ∈ Ioo (p.1 : ℝ) p.2, m.2.2.1 k = .inr x := by
  constructor
  · intro h p
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨k, hk, x, hx, hkx⟩ := h p.1 p.2 h1 (by exact_mod_cast h3) h2
    exact h4 k hk x hx hkx
  · intro h a b h1 h2 h3
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    rcases h (p, q) with h | h | h | ⟨k, hk, x, hx, hkx⟩
    · exact absurd h (by simp only [not_lt]; linarith)
    · exact absurd h (by simp only [not_lt]; linarith)
    · exact absurd h (by simp only [not_le]; exact_mod_cast hq1)
    · exact ⟨k, hk, x, ⟨hp1.trans hx.1, hx.2.trans hq2⟩, hkx⟩

theorem regular_gdelta : IsGδ regular := by
  obtain ⟨_, _, _⟩ := good_entry
  let _ := pseudoMetrizableSpacePseudoMetric Entry
  have cs : Continuous fun x : Entry => x.1 := continuous_fst
  have cl : ∀ k, Continuous fun x : Entry => x.2.1.2.2.1 k := fun k =>
    (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_snd))))
  have ci : ∀ k, Continuous fun x : Entry => x.2.2.1 k := fun k =>
    (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have ca : Continuous fun x : Entry => x.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cb : Continuous fun x : Entry => x.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cm : Continuous fun x : Entry => x.2.1.1 := continuous_fst.comp (continuous_fst.comp continuous_snd)
  have oi : ∀ k (b : Bool), IsOpen {x : Entry | x.2.2.1 k = b} := fun k b => (isOpen_discrete {b}).preimage (ci k)
  unfold regular RegularEntry
  refine gd_or ?_ (gd_and ?_ (gd_or ?_ (gd_and ?_ (gd_and ?_ (gd_and ?_ (gd_and ?_ (gd_and ?_ ?_)))))))
  · exact (isClosed_eq cs continuous_const).isGδ
  · have h : IsOpen (Sum.inr '' Ioi (0 : ℝ) : Set (Unit ⊕ ℝ)) := isOpenMap_inr _ isOpen_Ioi
    convert (h.preimage cs).isGδ using 1
    ext x
    exact exists_congr fun r => and_congr_right fun _ => eq_comm
  · exact ((isOpen_discrete {true}).preimage cm).isGδ
  · exact (isClosed_le continuous_const ca).isGδ
  · exact (isOpen_lt ca cb).isGδ
  · exact (isClosed_le cb continuous_const).isGδ
  · refine gd_all fun k => gd_or (gd_and (oi k false).isGδ (isClosed_eq (cl k) continuous_const).isGδ)
      (gd_and (oi k true).isGδ (open_inside ca cb (cl k)).isGδ)
  · refine gd_all fun k => gd_all fun l => ?_
    by_cases hkl : k = l
    · simp only [hkl, implies_true]
      exact IsGδ.univ
    · have h : IsOpen ({x : Entry | x.2.2.1 k = false} ∪ {x | x.2.1.2.2.1 k ≠ x.2.1.2.2.1 l}) :=
        (oi k false).union (isOpen_ne_fun (cl k) (cl l))
      convert h.isGδ using 1
      ext x
      simp only [mem_ofPred_eq, mem_union, hkl, imp_false, ne_eq]
      cases x.2.2.1 k <;> simp
  · simp only [dense_iff]
    refine gd_all fun p => gd_or (isOpen_lt continuous_const ca).isGδ (gd_or (isOpen_lt cb continuous_const).isGδ
      (gd_or ?_ ?_))
    · by_cases h : p.2 ≤ p.1
      · simp only [h]; exact IsGδ.univ
      · simp only [h]; exact IsGδ.empty
    · refine IsOpen.isGδ ?_
      rw [setOf_exists]
      exact isOpen_iUnion fun k => (oi k true).inter (open_inside continuous_const continuous_const (cl k))

end CriticalFK.P1193
