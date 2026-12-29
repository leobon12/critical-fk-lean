import CriticalFK.P2022Ins
import CriticalFK.P2022Law
import CriticalFK.P1598Prod

/-! P2022: the words which occur. `Data` is what is fixed near one typical scale for one choice of sides: births, places of the recorded entries,
cells. `Sees`: one chart follows these data. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2022
open I01 P1402 P1925
open P1302 (callers readsTarget)
open P1751 (rimLen)
open P1893 (Generic Draft Loose ListsOk SameKind codeAt keyOf)
open H22 (pool layout TakenBy)

/-- Births B, recorded entries f (all numbers below M), number n b of cells of the rim of b (at most q), cells E a which a may take, good cells R. -/
structure Data (c : FiniteChartCode) where
  B : S12.Address → S12.Address
  f : S12.Address → ℕ
  M : ℕ
  q : ℕ
  n : S12.Address → ℕ
  E : S12.Address → Set ℕ
  R : (S12.Address → ℕ) → Prop
  hB : ∀ a ∈ callers c, B a ∈ callers c ∧ B (B a) = B a
  hf : ∀ d, readsTarget c d → f d < M
  hn : ∀ b ∈ callers c, n b ≤ q

variable {c : FiniteChartCode} (D : Data c)

theorem reads_caller {a : S12.Address} (h : readsTarget c a) : a ∈ callers c := P1920.reads_mem h

namespace Data

abbrev Birth : Type := {b : S12.Address // b ∈ callers c ∧ D.B b = b}
instance : Fintype D.Birth := Fintype.ofInjective (β := {b : S12.Address // b ∈ callers c}) (fun b => ⟨b.1, b.2.1⟩) fun a b h => Subtype.ext (by simpa using h)

def birth (a : S12.Address) (ha : a ∈ callers c) : D.Birth := ⟨D.B a, D.hB a ha⟩

/-- Numbers of the recorded entries of the list of b. -/
def Rec (b : S12.Address) : Set ℕ := {i | ∃ d, readsTarget c d ∧ D.B d = b ∧ D.f d = i}

theorem rec_lt {b : S12.Address} {i : ℕ} (h : i ∈ D.Rec b) : i < D.M := by
  obtain ⟨d, h1, -, rfl⟩ := h; exact D.hf d h1

def Lo (a : S12.Address) : Prop := a ∈ callers c ∧ D.B a ≠ a ∧ ¬ readsTarget c a

/-- The recorded entries with values. -/
def pat {α : Type} (b : S12.Address) (val : ℕ → Option α) : List (Option α) := (List.range D.M).map fun i => if i ∈ D.Rec b then val i else none

theorem pat_get {α : Type} {b : S12.Address} {val : ℕ → Option α} {i : ℕ} {v : α} : (D.pat b val)[i]? = some (some v) ↔ i ∈ D.Rec b ∧ val i = some v := by
  unfold pat
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨j, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
    rw [List.getElem_range] at h4
    subst h4
    split_ifs at h2 with h5
    exact ⟨h5, h2⟩
  · rintro ⟨h1, h2⟩
    rw [List.getElem?_range (D.rec_lt h1)]
    simp [h1, h2]

theorem pat_map {α β : Type} {b : S12.Address} {val : ℕ → Option α} (o : β) (h : ∀ i ∈ D.Rec b, (val i).isSome) :
    (D.pat b val).map (Option.map fun _ => o) = D.pat b fun _ => some o := by
  unfold pat
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp]
  split_ifs with h1
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h i h1); rw [hv]; rfl
  · rfl

theorem pat_count {α : Type} {b : S12.Address} {val : ℕ → Option α} (h : ∀ i ∈ D.Rec b, (val i).isSome) :
    ((D.pat b val).countP fun o => o.isSome) = (D.Rec b).ncard := by
  unfold pat
  rw [List.countP_map]
  have e : D.Rec b = ((Finset.range D.M).filter fun i => i ∈ D.Rec b : Finset ℕ) := by
    ext i; simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]; exact ⟨fun h => ⟨D.rec_lt h, h⟩, fun h => h.2⟩
  rw [(congrArg Set.ncard e).trans (Set.ncard_coe_finset _)]
  have e' : ((Finset.range D.M).filter fun i => i ∈ D.Rec b).card = (List.range D.M).countP fun i => decide (i ∈ D.Rec b) := by
    rw [List.countP_eq_length_filter]; rfl
  rw [e']
  refine List.countP_congr fun i _ => ?_
  dsimp only [Function.comp]
  split_ifs with h1
  · simp [h1, h i h1]
  · simp [h1]

/-- The word of the full list of b: the letter `none` at the recorded places. -/
def full (w : D.Birth → List (Option (Fin D.q))) (b : D.Birth) : List (Option (Fin D.q)) := ins (D.pat b.1 fun _ => some none) (w b)

/-- The letter o is a cell which a may take. -/
def Hit (a : S12.Address) (o : Option (Fin D.q)) : Prop := ∃ z, o = some z ∧ z.val < D.n (D.B a) ∧ z.val ∈ D.E a

/-- The letter number i, the cell z, is the first which a may take. -/
def Takes (a : S12.Address) (l : List (Option (Fin D.q))) (i : ℕ) (z : Fin D.q) : Prop :=
  l[i]? = some (some z) ∧ D.Hit a (some z) ∧ ∀ i' < i, ∀ o, l[i']? = some o → ¬ D.Hit a o

/-- Words without `none` whose lists occur. -/
def L₀ : Set (D.Birth → List (Option (Fin D.q))) := {w | (∀ b, none ∉ w b) ∧
  (∀ d (h : readsTarget c d), D.f d < (D.full w (D.birth d (reads_caller h))).length ∧
    ∀ i' < D.f d, ∀ o, (D.full w (D.birth d (reads_caller h)))[i']? = some o → ¬ D.Hit d o) ∧
  (∀ b : D.Birth, D.full w b ≠ [] → ∃ a ∈ callers c, D.B a = b ∧ ((readsTarget c a ∧ D.f a + 1 = (D.full w b).length) ∨
    (D.Lo a ∧ ∃ i z, i + 1 = (D.full w b).length ∧ D.Takes a (D.full w b) i z))) ∧
  ∃ ζ : S12.Address → ℕ, (∀ a (h : D.Lo a), ∃ i z, D.Takes a (D.full w (D.birth a h.1)) i z ∧ ζ a = z.val) ∧ D.R ζ}

def Z (b : D.Birth) : Finset (Fin D.q) := Finset.univ.filter fun z => z.val < D.n b ∧ ∃ a, D.Lo a ∧ D.B a = b ∧ z.val ∈ D.E a

/-- Late words with a letter `none`. -/
def L₁ : Set (D.Birth → List (Option (Fin D.q))) := {w | Late D.M D.Z w ∧ ∃ b, none ∈ w b}

theorem full_length (w : D.Birth → List (Option (Fin D.q))) (b : D.Birth) : (w b).length ≤ (D.full w b).length := le_ins _ _

/-- One birth at which a reader or a loose caller takes the last entry. -/
theorem late_at {w : D.Birth → List (Option (Fin D.q))} {b : D.Birth} {a : S12.Address} (hb : D.B a = b)
    (h : (readsTarget c a ∧ D.f a + 1 = (D.full w b).length) ∨ (D.Lo a ∧ (∃ z, D.Hit a (some z)) ∧
      ∀ i', i' + 1 < (D.full w b).length → ∀ o, (D.full w b)[i']? = some o → ¬ D.Hit a o)) :
    (w b).length ≤ D.M ∨ ∃ z ∈ D.Z b, ∀ i, D.M ≤ i → i + 1 < (w b).length → (w b)[i]? ≠ some (some z) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨z, hz⟩, h3⟩
  · have := D.hf a h1
    have := D.full_length w b
    left; omega
  · obtain ⟨z', e, h4, h5⟩ := hz
    cases e
    refine .inr ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb ▸ h4, a, h1, hb, h5⟩, fun i _ hi hw => ?_⟩
    obtain ⟨i', -, h7, h8⟩ := ins_up (D.pat b.1 fun _ => some none) (w b) i _ hw
    exact h3 i' (h8 hi) _ h7 ⟨z, rfl, h4, h5⟩

theorem late₀ {w : D.Birth → List (Option (Fin D.q))} (hw : w ∈ D.L₀) : Late D.M D.Z w := by
  intro b
  by_cases h0 : D.full w b = []
  · left
    have := D.full_length w b
    rw [h0] at this; simp at this; simp [this]
  · obtain ⟨a, -, hb, h⟩ := hw.2.2.1 b h0
    refine D.late_at hb (h.imp id fun h => ⟨h.1, ?_⟩)
    obtain ⟨-, i, z, h1, h2, h3, h4⟩ := h
    exact ⟨⟨z, h3⟩, fun i' hi' => h4 i' (by omega)⟩

end Data

/-- The chart x follows the data D with cells e and tolerance d. -/
structure Sees (e : S12.Address → ℕ → ℝ) (d : ℝ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  draft : Draft c P m x
  code : codeAt c P m x = c
  birth : ∀ a ∈ callers c, poolBirth x a = D.B a
  targets : Targets c D.f P m x
  may : ∀ a ∈ callers c, ∀ v < rimLen x (D.B a), ∀ i, InCell (D.n (D.B a)) (e (D.B a)) P d v i → (May x (D.B a) a v ↔ i ∈ D.E a)
  cells : ∀ a, D.Lo a → ∃ i < D.n (D.B a), i ∈ D.E a
  good : ∀ τ ζ : S12.Address → ℕ, (∀ a, D.Lo a → τ a < rimLen x (D.B a) ∧ ζ a ∈ D.E a ∧ InCell (D.n (D.B a)) (e (D.B a)) P d (τ a) (ζ a)) →
    (codeWith c P m x τ = c ↔ D.R ζ)

end CriticalFK.P2022
