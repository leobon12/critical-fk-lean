import CriticalFK.P201Window

/-! P201: the cells of an open set under their countable names, for a random open set; the
words of S10 (`cell`, `CellIndex`, `cellIndexAt`, `layerMean`) in this form. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- `n` is the name of a cell of `W`. -/
def idx (W : Window) (n : ℕ) : Prop :=
  rationalPoint n ∈ W ∧ ∀ m < n, rationalPoint m ∉ cmp W n

/-- The name of the cell of a point. -/
def ix (W : Window) (z : ℂ) : ℕ :=
  if h : ∃ n, idx W n ∧ z ∈ cmp W n then Nat.find h else 0

theorem cmp_le (W : Window) (n : ℕ) : cmp W n ≤ W := connectedComponentIn_subset _ _

theorem self_cmp {W : Window} {n : ℕ} (h : rationalPoint n ∈ W) : rationalPoint n ∈ cmp W n :=
  mem_connectedComponentIn h

theorem cmp_eq {W : Window} {n m : ℕ} {z : ℂ} (h1 : z ∈ cmp W n) (h2 : z ∈ cmp W m) :
    cmp W n = cmp W m := by
  apply Opens.ext
  show connectedComponentIn (W : Set ℂ) _ = connectedComponentIn (W : Set ℂ) _
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

theorem idx_uniq {W : Window} {n m : ℕ} {z : ℂ} (hn : idx W n) (hm : idx W m) (h1 : z ∈ cmp W n)
    (h2 : z ∈ cmp W m) : n = m := by
  have e := cmp_eq h1 h2
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (e ▸ self_cmp hn.1) (hm.2 n h)
  · exact h
  · exact absurd (e ▸ self_cmp hm.1) (hn.2 m h)

theorem exists_idx {W : Window} {z : ℂ} (hz : z ∈ W) : ∃ n, idx W n ∧ z ∈ cmp W n := by
  set C : Set ℂ := connectedComponentIn (W : Set ℂ) z with hC
  have hCo : IsOpen C := W.isOpen.connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hex : ∃ n, rationalPoint n ∈ C := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hCo z hzC
    obtain ⟨n, hn⟩ := rat_dense (z := z) hε
    exact ⟨n, h hn⟩
  have h1 := Nat.find_spec hex
  have e : (cmp W (Nat.find hex) : Set ℂ) = C := (connectedComponentIn_eq h1).symm
  refine ⟨Nat.find hex, ⟨connectedComponentIn_subset _ _ h1, fun m hm h => ?_⟩, ?_⟩
  · have : rationalPoint m ∈ (cmp W (Nat.find hex) : Set ℂ) := h
    rw [e] at this
    exact Nat.find_min hex hm this
  · show z ∈ (cmp W (Nat.find hex) : Set ℂ)
    rw [e]; exact hzC

theorem ix_eq {W : Window} {n : ℕ} {z : ℂ} (hn : idx W n) (hz : z ∈ cmp W n) : ix W z = n := by
  have h : ∃ n, idx W n ∧ z ∈ cmp W n := ⟨n, hn, hz⟩
  rw [ix, dite_eq_left h]
  exact idx_uniq (Nat.find_spec h).1 hn (Nat.find_spec h).2 hz

theorem ix_spec {W : Window} {z : ℂ} (hz : z ∈ W) : idx W (ix W z) ∧ z ∈ cmp W (ix W z) := by
  obtain ⟨n, h1, h2⟩ := exists_idx hz
  rw [ix_eq h1 h2]; exact ⟨h1, h2⟩

theorem ix_rat {W : Window} {n : ℕ} (hn : idx W n) : ix W (rationalPoint n) = n :=
  ix_eq hn (self_cmp hn.1)

/-- The cell with name `n`, empty if there is none. -/
def cel (W : Window) (n : ℕ) : Window := if idx W n then cmp W n else ⊥

theorem mem_cel {W : Window} {n : ℕ} {z : ℂ} : z ∈ cel W n ↔ z ∈ W ∧ ix W z = n ∧ idx W n := by
  unfold cel
  split_ifs with h
  · constructor
    · intro hz; exact ⟨cmp_le _ _ hz, ix_eq h hz, h⟩
    · rintro ⟨h1, h2, h3⟩; rw [← h2]; exact (ix_spec h1).2
  · exact ⟨fun h => absurd h (by simp), fun h' => absurd h'.2.2 h⟩

theorem mem_cel_ix {W : Window} {z : ℂ} (hz : z ∈ W) : z ∈ cel W (ix W z) :=
  mem_cel.2 ⟨hz, rfl, (ix_spec hz).1⟩

theorem cel_le (W : Window) (n : ℕ) : cel W n ≤ W := fun _ h => (mem_cel.1 h).1

theorem cel_idx {W : Window} {n : ℕ} (h : idx W n) : cel W n = cmp W n := ite_eq_left h

/-! ### Measurability -/

theorem meas_idx (n : ℕ) : MeasurableSet {W : Window | idx W n} := by
  have e : {W : Window | idx W n} = {W : Window | rationalPoint n ∈ points W} ∩
      ⋂ m : {m : ℕ // m < n}, {W : Window | rationalPoint m ∈ points (cmp W n)}ᶜ := by
    ext W
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall, mem_compl_iff]
    rfl
  rw [e]
  exact (meas_mem _).inter (MeasurableSet.iInter fun m => ((meas_cmp n) (meas_mem _)).compl)

theorem meas_cel (n : ℕ) : Measurable fun W : Window => cel W n :=
  Measurable.ite (meas_idx n) (meas_cmp n) measurable_const

theorem meas_ix : Measurable fun q : Window × ℂ => ix q.1 q.2 := by
  have hA : ∀ n, MeasurableSet {q : Window × ℂ | q.2 ∈ cel q.1 n} := fun n =>
    (((meas_cel n).comp measurable_fst).prodMk measurable_snd) meas_mem2
  refine measurable_to_countable' fun n => ?_
  have e : (fun q : Window × ℂ => ix q.1 q.2) ⁻¹' {n} = {q : Window × ℂ | q.2 ∈ cel q.1 n} ∪
      (if n = 0 then {q : Window × ℂ | q.2 ∈ points q.1}ᶜ else ∅) := by
    ext ⟨W, z⟩
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq]
    by_cases hz : z ∈ W
    · have h0 : ¬ (W, z) ∈ (if n = 0 then {q : Window × ℂ | q.2 ∈ points q.1}ᶜ else ∅) := by
        split_ifs
        · exact fun h => h hz
        · exact fun h => h
      simp only [h0, or_false]
      constructor
      · rintro rfl; exact mem_cel_ix hz
      · exact fun h => (mem_cel.1 h).2.1
    · have h1 : z ∉ cel W n := fun h => hz (cel_le _ _ h)
      have h2 : ix W z = 0 := dite_eq_right fun ⟨n, h3, h4⟩ => hz (cmp_le _ _ h4)
      simp only [h1, false_or, h2]
      split_ifs with h
      · exact ⟨fun _ => hz, fun _ => h.symm⟩
      · exact ⟨fun h' => absurd h'.symm h, fun h' => absurd h' (notMem_empty _)⟩
  rw [e]
  refine (hA n).union ?_
  split_ifs
  · exact meas_mem2.compl
  · exact MeasurableSet.empty

/-- A family over a measurable countable index is measurable. -/
theorem meas_diag {X E : Type} [MeasurableSpace X] [MeasurableSpace E] {i : X → ℕ}
    (hi : Measurable i) {f : ℕ → X → E} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => f (i x) x := by
  intro s hs
  have e : (fun x => f (i x) x) ⁻¹' s = ⋃ n, i ⁻¹' {n} ∩ f n ⁻¹' s := by
    ext x; simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (hi (measurableSet_singleton n)).inter (hf n hs)

/-! ### Layers -/

/-- The complement of a trace in a window. -/
def off (V : Window) (A : Layer) : Window :=
  ⟨points V \ A.trace, V.isOpen.sdiff A.closed.isClosed⟩

theorem mem_off {V : Window} {A : Layer} {z : ℂ} : z ∈ off V A ↔ z ∈ V ∧ z ∉ A.trace := Iff.rfl

theorem off_le (V : Window) (A : Layer) : off V A ≤ V := fun _ h => h.1

theorem meas_hit {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {A : Layer | (A.trace ∩ O).Nonempty} := by
  have h1 : MeasurableSet[planeHitting] {S : Set ℂ | (S ∩ O).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩
  have h2 : MeasurableSet[MeasurableSpace.comap Layer.trace planeHitting]
      {A : Layer | (A.trace ∩ O).Nonempty} := ⟨_, h1, rfl⟩
  exact (le_sup_left : _ ≤ MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) _ h2

theorem meas_label : Measurable Layer.label := by
  intro s hs
  exact (le_sup_right : _ ≤ MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) _ ⟨s, hs, rfl⟩

theorem meas_lab (n : ℕ) : Measurable fun A : Layer => A.label n := (measurable_pi_apply n).comp meas_label

/-- A map into layers is measurable if hitting events and labels are. -/
theorem meas_layer {X : Type} [MeasurableSpace X] {f : X → Layer}
    (h1 : ∀ n, MeasurableSet {x | ((f x).trace ∩ bl n).Nonempty})
    (h2 : ∀ n, Measurable fun x => (f x).label n) : Measurable f := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, sup_le_iff]
  constructor
  · rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    refine @measurable_generateFrom _ _ _ _ _ ?_
    rintro _ ⟨O, hO, rfl⟩
    have e : (Layer.trace ∘ f) ⁻¹' {A | (A ∩ O).Nonempty} =
        ⋃ n : {n : ℕ // (bl n : Set ℂ) ⊆ O}, {x | ((f x).trace ∩ bl n).Nonempty} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨z, hz, hzO⟩
        obtain ⟨n, h1, h2⟩ := exists_bl hO hzO
        exact ⟨n, h2, z, hz, h1⟩
      · rintro ⟨n, hn, z, hz, hz'⟩; exact ⟨z, hz, hn hz'⟩
    rw [e]
    exact MeasurableSet.iUnion fun n : {n : ℕ // (bl n : Set ℂ) ⊆ O} => h1 n.1
  · rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    exact measurable_pi_iff.2 h2

theorem meas_off : Measurable fun q : Window × Layer => off q.1 q.2 := by
  refine meas_win_iff fun n => ?_
  have e : {q : Window × Layer | (bl n : Set ℂ) ⊆ points (off q.1 q.2)} =
      {V : Window | (bl n : Set ℂ) ⊆ points V} ×ˢ {A : Layer | (A.trace ∩ bl n).Nonempty}ᶜ := by
    ext ⟨V, A⟩
    simp only [mem_ofPred_eq, mem_prod, mem_compl_iff]
    constructor
    · intro h
      exact ⟨fun z hz => (h hz).1, fun ⟨z, hz, hz'⟩ => (h hz').2 hz⟩
    · rintro ⟨h1, h2⟩ z hz
      exact ⟨h1 hz, fun h => h2 ⟨z, h, hz⟩⟩
  rw [e]
  exact (meas_sub (bl n).isOpen).prod (meas_hit (bl n).isOpen).compl

theorem rawCell_eq (U : Window) (A : Layer) (n : ℕ) : rawCell U A n = cmp (off U A) n := rfl

theorem cellIndex_iff (U : Window) (A : Layer) (n : ℕ) : CellIndex U A n ↔ idx (off U A) n := Iff.rfl

theorem cell_eq (U : Window) (A : Layer) (n : ℕ) : cell U A n = cel (off U A) n := by
  unfold cell cel
  by_cases h : idx (off U A) n
  · rw [ite_eq_left h, ite_eq_left ((cellIndex_iff U A n).2 h)]
    exact Opens.ext (cmp (off U A) n).isOpen.interior_eq
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((cellIndex_iff U A n).1 h')]
    exact Opens.ext interior_empty

theorem mem_cell {U : Window} {A : Layer} {n : ℕ} {z : ℂ} :
    z ∈ points (cell U A n) ↔ z ∈ cel (off U A) n := by rw [cell_eq]; rfl

theorem exists_cell_iff {U : Window} {A : Layer} {z : ℂ} :
    (∃ n, z ∈ points (cell U A n)) ↔ z ∈ off U A := by
  simp only [mem_cell]
  exact ⟨fun ⟨n, h⟩ => cel_le _ _ h, fun h => ⟨_, mem_cel_ix h⟩⟩

theorem cellIndexAt_eq {U : Window} {A : Layer} {z : ℂ} (hz : z ∈ off U A) :
    cellIndexAt U A z = ix (off U A) z := by
  have h := exists_cell_iff.2 hz
  rw [cellIndexAt, dite_eq_left h]
  exact (mem_cel.1 (mem_cell.1 (Nat.find_spec h))).2.1.symm

theorem layerMean_eq (U : Window) (A : Layer) (z : ℂ) :
    layerMean U A z = if z ∈ off U A then A.label (ix (off U A) z) else 0 := by
  unfold layerMean
  by_cases h : z ∈ off U A
  · rw [ite_eq_left h, ite_eq_left (exists_cell_iff.2 h), cellIndexAt_eq h]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (exists_cell_iff.1 h')]

theorem validLayer_iff (U : Window) (A : Layer) :
    ValidLayer U A ↔ frontier (points U) ⊆ A.trace ∧ A.trace ⊆ closure (points U) := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun n hn => ?_, fun z hz => ?_, fun n m hnm => ?_⟩⟩
  · rw [cell_eq, cel_idx ((cellIndex_iff U A n).1 hn)]
    exact isConnected_connectedComponentIn_iff.2 hn.1
  · exact exists_cell_iff.2 hz
  · rw [disjoint_left]
    intro z h1 h2
    exact hnm ((mem_cel.1 (mem_cell.1 h1)).2.1.symm.trans (mem_cel.1 (mem_cell.1 h2)).2.1)

theorem meas_cell (n : ℕ) : Measurable fun q : Window × Layer => cell q.1 q.2 n := by
  simp only [cell_eq]
  exact (meas_cel n).comp meas_off

theorem meas_layerMean : Measurable fun q : (Window × Layer) × ℂ => layerMean q.1.1 q.1.2 q.2 := by
  simp only [layerMean_eq]
  have h1 : Measurable fun q : (Window × Layer) × ℂ => (off q.1.1 q.1.2, q.2) :=
    (meas_off.comp measurable_fst).prodMk measurable_snd
  refine Measurable.ite (h1 meas_mem2) ?_ measurable_const
  exact meas_diag (meas_ix.comp h1) (f := fun n (q : (Window × Layer) × ℂ) => q.1.2.label n)
    fun n => (meas_lab n).comp (measurable_snd.comp measurable_fst)

end CriticalFK.P201
