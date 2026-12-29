import CriticalFK.P488Laws

/-! P488: the record of a disk (split, word, fillings) depends on the disk and the root tape only, and it is readable
measurably; which records have positive mass. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48 S08

def Cells := List Filling
instance : MeasurableSpace Cells := ⊤
instance : DiscreteMeasurableSpace Cells := ⟨fun _ => trivial⟩
instance : Countable Cells := inferInstanceAs (Countable (List Filling))
instance : Inhabited Cells := ⟨([] : List Filling)⟩
abbrev Rec := Word × Cells
abbrev Body := Filling × Root

/-- A tape with a given root sequence. -/
def flat (r : Root) : Tape := glue (r, fun _ _ _ => 0)

/-- The record `δ` is read from disk and root sequence. -/
def Reads (y : Body) (δ : Rec) : Prop :=
  ∃ l, Explores (y.1, flat y.2) δ.1.1 δ.1.2 l ∧ (l.map Piece.filling : List Filling) = δ.2

def cells (y : Word × (ℕ → FDisk)) : Rec := (y.1, List.ofFn fun i : Fin (y.1.2.length + 1) => (y.2 i).1)
def body (x : FDisk) : Body := (x.1, x.2 [])
def join (z : Body × (ℕ → Tape)) : FDisk := (z.1.1, glue (z.1.2, z.2))

/-- `x` has perimeter `k`, its exploration has the word `q` and the pieces `f` (the last survivor, number `q.2.length`, included). -/
def Fits (k : ℕ) (q : Word) (f : ℕ → FDisk) (x : FDisk) : Prop :=
  x.1.1 = k ∧ ∃ l, Explores x q.1 q.2 l ∧ ∀ i < q.2.length + 1, kid x l i = f i

lemma explores_congr {D : Filling} {τ τ' : Tape} (h : τ [] = τ' []) {b : SideLengths} {w : List F14.Step}
    {l : List (Piece D)} (H : Explores (D, τ) b w l) : Explores (D, τ') b w l := by
  have hF : ∀ w, FairWord τ w ↔ FairWord τ' w := fun w => by unfold FairWord; rw [h]
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨h1, ?_, h3, (hF w).1 h4, fun w' l' g1 g2 => h5 w' l' g1 ((hF w').2 g2)⟩
  rw [h2]; dsimp only; rw [h]

lemma fits_of_reads {k : ℕ} {y : Word × (ℕ → FDisk)} {b : Body} (hb : b.1.1 = k) (h : Reads b (cells y)) :
    Fits k y.1 y.2 (join (b, fun i => (y.2 i).2)) := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨hb, l, explores_congr rfl h1, fun i hi => Prod.ext ?_ rfl⟩
  have h3 := congrArg (fun L : List Filling => L[i]?) h2
  simp only [cells, List.getElem?_map, List.getElem?_ofFn, show i < y.1.2.length + 1 from hi, dite_true] at h3
  change ((l[i]?).map Piece.filling).getD _ = _
  rw [h3]; rfl

lemma measurable_cells : Measurable cells := by
  have := P163.countable_step
  have := P163.countable_lengths
  refine measurable_from_prod_countable_right fun q => ?_
  have h1 : Measurable fun f : ℕ → FDisk => fun i : Fin (q.2.length + 1) => (f i).1 := by fun_prop
  have h2 : Measurable fun g : Fin (q.2.length + 1) → Filling => ((q, List.ofFn g) : Rec) := .of_discrete
  exact h2.comp h1

lemma measurable_body : Measurable body := measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
lemma measurable_join : Measurable join :=
  measurable_fst.fst.prodMk (measurable_glue.comp (measurable_fst.snd.prodMk measurable_snd))

lemma measurableSet_reads (δ : Rec) : MeasurableSet {y : Body | Reads y δ} := by
  have := P163.countable_step
  have := P163.countable_lengths
  have hfair : ∀ w : List F14.Step, MeasurableSet {r : Root | FairWord (flat r) w} := by
    intro w
    have e : {r : Root | FairWord (flat r) w} = ⋂ (i : ℕ), ⋂ (a : F14.Step),
        {r : Root | ∀ s runs, w[i]? = some a → a = .face s runs → (s = .left ↔ (r (i + 1) : ℝ) < 1 / 2)} := by
      ext r
      simp only [FairWord, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i a s runs h1 h2 => h i s runs (h2 ▸ h1), fun h i s runs h1 => h i _ s runs h1 rfl⟩
    rw [e]
    refine .iInter fun i => .iInter fun a => ?_
    let A : Set Root := {r | (r (i + 1) : ℝ) < 1 / 2}
    have hA : MeasurableSet A :=
      measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (i + 1))) measurable_const
    have e2 : {r : Root | ∀ s runs, w[i]? = some a → a = .face s runs → (s = .left ↔ (r (i + 1) : ℝ) < 1 / 2)} =
        (A ∩ {_r | ∀ s runs, w[i]? = some a → a = .face s runs → (s = .left ↔ True)}) ∪
        (Aᶜ ∩ {_r | ∀ s runs, w[i]? = some a → a = .face s runs → (s = .left ↔ False)}) := by
      ext r
      by_cases h : (r (i + 1) : ℝ) < 1 / 2
      · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, A, h, not_true, false_and, or_false, true_and]
      · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, A, h, not_false_eq_true, false_and, false_or, true_and]
    rw [e2]
    exact (hA.inter (.const _)).union (hA.compl.inter (.const _))
  have e : {y : Body | Reads y δ} = ⋃ D : Filling, {D} ×ˢ ({_r | 2 ≤ D.1 ∧ ∃ l, Run D (wholePiece D) δ.1.1 δ.1.2 l ∧
      (l.map Piece.filling : List Filling) = δ.2} ∩ ({r : Root | splitOf D.1 (r 0) ∈ ({δ.1.1} : Set SideLengths)} ∩
      ({r | FairWord (flat r) δ.1.2} ∩ ⋂ w' : List F14.Step, ({r | FairWord (flat r) w'}ᶜ ∪
        {_r | (∃ l', Run D (wholePiece D) δ.1.1 w' l') → w'.length ≤ δ.1.2.length})))) := by
    ext ⟨D, r⟩
    simp only [Reads, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_union,
      mem_compl_iff]
    constructor
    · rintro ⟨l, ⟨h1, h2, h3, h4, h5⟩, h6⟩
      exact ⟨D, rfl, ⟨h1, l, h3, h6⟩, h2.symm, h4, fun w' => or_iff_not_imp_left.2 fun h7 ⟨l', h8⟩ =>
        h5 w' l' h8 (not_not.1 h7)⟩
    · rintro ⟨D', rfl, ⟨h1, l, h3, h6⟩, h2, h4, h5⟩
      exact ⟨l, ⟨h1, h2.symm, h3, h4, fun w' l' h7 h8 => (h5 w').resolve_left (not_not.2 h8) ⟨l', h7⟩⟩, h6⟩
  rw [e]
  refine .iUnion fun D => MeasurableSet.of_discrete.prod ((MeasurableSet.const _).inter ?_)
  exact (((measurable_splitOf _).comp (measurable_pi_apply 0)) .of_discrete).inter
    ((hfair _).inter (.iInter fun w' => (hfair _).compl.union (.const _)))

/-- For almost every disk the record is read from disk and root sequence, and only this one. -/
theorem record_ae (h1 : ExplorationExists) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ x ∂finiteLaw k, x.1.1 = k ∧ Reads (body x) (cells (recOf x)) ∧ ∀ δ, Reads (body x) δ → δ = cells (recOf x) := by
  filter_upwards [h1 k hk, finiteLaw_perimeter k] with x ⟨⟨b, w, l, h2⟩, h3⟩ h4
  have hex : ∃ z : SideLengths × List F14.Step × List (Piece x.1), Explores x z.1 z.2.1 z.2.2 := ⟨(b, w, l), h2⟩
  have hs := hex.choose_spec
  set z := hex.choose with hz
  have hrec : recOf x = ((z.1, z.2.1), kid x z.2.2) := by
    simp only [recOf, record, dite_eq_left hex]; rfl
  have hcell : cells (recOf x) = ((z.1, z.2.1), (z.2.2.map Piece.filling : List Filling)) := by
    rw [hrec]
    refine Prod.ext rfl ?_
    have hl := run_length hs.2.2.1
    refine List.ext_getElem? fun i => ?_
    simp only [cells, List.getElem?_ofFn, List.getElem?_map]
    split_ifs with hi
    · rw [List.getElem?_eq_getElem (by omega)]
      simp [kid, List.getElem?_eq_getElem (show i < z.2.2.length by omega)]
    · rw [List.getElem?_eq_none (by omega)]; rfl
  have hroot : (x.2 : Tape) [] = flat (body x).2 [] := rfl
  refine ⟨h4, ?_, ?_⟩
  · rw [hcell]
    exact ⟨z.2.2, explores_congr (D := x.1) hroot hs, rfl⟩
  · rintro ⟨⟨b', w'⟩, L⟩ ⟨l', h5, h6⟩
    obtain ⟨rfl, rfl, h7⟩ := h3 _ _ _ _ _ _ (explores_congr (D := x.1) (τ' := x.2) hroot.symm h5) hs
    rw [hcell]
    exact Prod.ext rfl (h6.symm.trans h7)

lemma recOf_tape (x : FDisk) (i : ℕ) : ((recOf x).2 i).2 = childTape x.2 i := by
  simp only [recOf, record]; split_ifs <;> rfl

/-- The mass of a record. -/
lemma cells_mass (k : ℕ) (q : Word) (f : ℕ → FDisk) : (recLaw k).map cells {cells (q, f)} =
    (∏ i ∈ Finset.range (q.2.length + 1), pl q i {y | y.1 = (f i).1}) * wordLaw k {q} := by
  have := P163.countable_step
  have := P163.countable_lengths
  let S : Set (ℕ → FDisk) := (Finset.range (q.2.length + 1) : Set ℕ).pi fun i => {y | y.1 = (f i).1}
  have hS1 : ∀ i, MeasurableSet {y : FDisk | y.1 = (f i).1} := fun i =>
    measurable_fst (MeasurableSet.of_discrete (s := {(f i).1}))
  have hS : MeasurableSet S := MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hS1 i
  have e : cells ⁻¹' {cells (q, f)} = {q} ×ˢ S := by
    ext ⟨q', f'⟩
    simp only [mem_preimage, mem_singleton_iff, mem_prod, S, Set.mem_pi, Finset.coe_range, mem_Iio, mem_ofPred_eq]
    constructor
    · intro h
      obtain rfl : q' = q := congrArg Prod.fst h
      refine ⟨rfl, fun i hi => ?_⟩
      have h2 : (List.ofFn fun i : Fin (q'.2.length + 1) => (f' i).1) = List.ofFn fun i : Fin (q'.2.length + 1) => (f i).1 :=
        congrArg Prod.snd h
      exact congrFun (List.ofFn_injective h2) ⟨i, hi⟩
    · rintro ⟨rfl, h⟩
      refine Prod.ext rfl (congrArg List.ofFn (funext fun i => h i i.2))
  rw [Measure.map_apply measurable_cells .of_discrete, e, recLaw,
    Measure.bind_apply (MeasurableSet.of_discrete.prod hS) (kernel_measurable _).aemeasurable]
  have h2 : ∀ q' : Word, ((Measure.infinitePi (pl q')).map fun f => (q', f)) ({q} ×ˢ S) =
      ({q} : Set Word).indicator (fun _ => Measure.infinitePi (pl q) S) q' := by
    intro q'
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete.prod hS)]
    by_cases hq : q' = q
    · subst hq; simp
    · have : (fun f : ℕ → FDisk => (q', f)) ⁻¹' ({q} ×ˢ S) = ∅ := by ext f; simp [hq]
      simp [this, hq]
  rw [lintegral_congr h2, lintegral_indicator_const (.of_discrete), Measure.infinitePi_pi _ fun i _ => hS1 i]

end CriticalFK.P488
#print axioms CriticalFK.P488.cells_mass
#print axioms CriticalFK.P488.record_ae
