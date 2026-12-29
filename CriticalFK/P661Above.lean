import CriticalFK.P661Node
import CriticalFK.P661Pair

/-! P661: the limit nodes of the strict ancestors of an address, and its length, sign and freshness, are functions of what lies above it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem sizeFrom_congr (Φ : FanSpace T Z) {z z' : Z} : ∀ a b : List ℕ, (∀ c, c <+: a → c ≠ a → Φ.path z (b ++ c) = Φ.path z' (b ++ c)) →
    Φ.sizeFrom z b a = Φ.sizeFrom z' b a
  | [], _, _ => rfl
  | i :: a, b, h => by
    have h0 : Φ.path z b = Φ.path z' b := by simpa using h [] (List.nil_prefix) (by simp)
    simp only [FanSpace.sizeFrom, h0]
    rw [sizeFrom_congr Φ a (b ++ [i]) fun c hc hn => by
      simpa using h (i :: c) (List.cons_prefix_cons.2 ⟨rfl, hc⟩) (by simpa using hn)]

/-- All direction bits: the central sign at the two roots. -/
def dirOf (Φ : FanSpace T Z) (β : Bool) (z : Z) (a : List ℕ) : Bool := if a = [] then β else Φ.rightward z a

section above
variable {Φ : FanSpace T Z} {z z' : Z} {a : List ℕ}

theorem last_split {b : List ℕ} {i : ℕ} (h : b.getLast? = some i) : b.dropLast <+: b ∧ b.dropLast ≠ b := by
  have hb : b ≠ [] := by rintro rfl; simp at h
  refine ⟨List.dropLast_prefix b, fun h2 => ?_⟩
  have := congrArg List.length h2
  have := List.length_pos_iff.2 hb
  simp at *; omega

/-- What depends on the strict ancestors only. -/
theorem same_frame (h : ∀ c, c <+: a → c ≠ a → Φ.node z c = Φ.node z' c) {β : Bool} :
    Φ.rim z a = Φ.rim z' a ∧ Φ.size z a = Φ.size z' a ∧ Φ.positive z a = Φ.positive z' a ∧ dirOf Φ β z a = dirOf Φ β z' a := by
  have hp : ∀ c, c <+: a → c ≠ a → Φ.path z c = Φ.path z' c := fun c hc hn => by simp only [FanSpace.path, h c hc hn]
  refine ⟨rim_congr Φ h, sizeFrom_congr Φ a [] fun c hc hn => by simpa using hp c hc hn, ?_, ?_⟩
  · unfold FanSpace.positive
    cases hl : a.getLast? with
    | none => rfl
    | some i => obtain ⟨h1, h2⟩ := last_split hl; simp only [hp _ h1 h2]
  · unfold dirOf FanSpace.rightward
    split_ifs
    · rfl
    · cases hl : a.getLast? with
      | none => rfl
      | some i => obtain ⟨h1, h2⟩ := last_split hl; simp only [hp _ h1 h2]

theorem fresh_congr (h : Φ.rim z a = Φ.rim z' a) : Φ.Fresh z a ↔ Φ.Fresh z' a := by unfold FanSpace.Fresh; rw [h]

/-- The limit node is a function of the nodes up to `b`, of the source number at `b` and of all lists. -/
theorem nodeLim_congr {b : List ℕ} (h : ∀ c, c <+: b → Φ.node z c = Φ.node z' c) (hm : Φ.marks z b 0 = Φ.marks z' b 0)
    (hl : ∀ c i, Φ.marks z c (i + 1) = Φ.marks z' c (i + 1)) (n : ℕ) (r : ℝ) (β : Bool) :
    nodeLim Φ n r (dirOf Φ β z b) z b = nodeLim Φ n r (dirOf Φ β z' b) z' b := by
  obtain ⟨h1, h2, h3, h4⟩ := same_frame (β := β) fun c hc _ => h c hc
  have h5 := h b List.prefix_rfl
  have h6 : Φ.path z b = Φ.path z' b := by simp only [FanSpace.path, h5]
  have h7 := propext (fresh_congr h1)
  have h8 : ∀ j, entryAt Φ z b j = entryAt Φ z' b j := fun j => by unfold entryAt; rw [h1, hl]
  have h9 : ∀ j, slotOf Φ z b j = slotOf Φ z' b j := fun j => by unfold slotOf placeAt; simp only [h1, h7, h8, hm]
  unfold nodeLim
  simp only [h2, h3, h4, h5, h6, h7, h9, hm]

end above

/-- Strict ancestors in the common tree: the other side, or a strict ancestor on the same side. -/
theorem ancestor_cases {A B : List ℕ} (h : B <+: A) (hn : B ≠ A) :
    (sideOf B).1 = !(sideOf A).1 ∨ ((sideOf B).1 = (sideOf A).1 ∧ (sideOf B).2 <+: (sideOf A).2 ∧ (sideOf B).2 ≠ (sideOf A).2) := by
  match A, B, h, hn with
  | [], B, h, hn => exact absurd (List.prefix_nil.1 h) hn
  | 0 :: a, [], _, _ => left; rfl
  | (i + 1) :: a, [], _, _ => right; exact ⟨rfl, List.nil_prefix, by simp [sideOf]⟩
  | i :: a, j :: b, h, hn =>
    obtain ⟨rfl, hb⟩ := List.cons_prefix_cons.1 h
    right
    cases j with
    | zero => exact ⟨rfl, hb, fun he => hn (by rw [show b = a from he])⟩
    | succ j =>
      refine ⟨rfl, List.cons_prefix_cons.2 ⟨rfl, hb⟩, fun he => hn ?_⟩
      have : j :: b = j :: a := he
      rw [(List.cons.inj this).2]

/-- The limit node at the address `A` of the common tree. -/
def treeLim (Φ : FanSpace T Z) (p : Bool × ℝ × (Bool → Z)) (A : List ℕ) : S12.PrimaryNode :=
  nodeLim Φ (Encodable.encode A) p.2.1 (dirOf Φ p.1 (p.2.2 (sideOf A).1) (sideOf A).2) (p.2.2 (sideOf A).1) (sideOf A).2

section all
variable {Φ : FanSpace T Z} {p p' : Bool × ℝ × (Bool → Z)} {A : List ℕ}

theorem all_above (h : aboveAll Φ (sideOf A).1 (sideOf A).2 p = aboveAll Φ (sideOf A).1 (sideOf A).2 p') :
    p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 (!(sideOf A).1) = p'.2.2 (!(sideOf A).1) ∧
    above Φ (sideOf A).2 (sideOf A).2.length (p.2.2 (sideOf A).1) = above Φ (sideOf A).2 (sideOf A).2.length (p'.2.2 (sideOf A).1) := by
  have h1 := congrArg Prod.fst h
  exact ⟨congrArg (fun q => q.1.1) h1, congrArg (fun q => q.1.2) h1, congrArg Prod.snd h1, congrArg Prod.snd h⟩

theorem strict_length {b a : List ℕ} (h : b <+: a) (hn : b ≠ a) : b.length < a.length :=
  lt_of_le_of_ne h.length_le fun e => hn (h.eq_of_length e)

theorem nodes_above (h : aboveAll Φ (sideOf A).1 (sideOf A).2 p = aboveAll Φ (sideOf A).1 (sideOf A).2 p') :
    ∀ c, c <+: (sideOf A).2 → c ≠ (sideOf A).2 → Φ.node (p.2.2 (sideOf A).1) c = Φ.node (p'.2.2 (sideOf A).1) c :=
  fun _ hc hn => above_node (all_above h).2.2.2 hc (strict_length hc hn)

/-- **The ancestors.** -/
theorem ancestors_above (h : aboveAll Φ (sideOf A).1 (sideOf A).2 p = aboveAll Φ (sideOf A).1 (sideOf A).2 p') {B : List ℕ}
    (hB : B <+: A) (hn : B ≠ A) : treeLim Φ p B = treeLim Φ p' B := by
  obtain ⟨h1, h2, h3, h4⟩ := all_above h
  unfold treeLim
  rcases ancestor_cases hB hn with e | ⟨e, e1, e2⟩
  · rw [e, h1, h2, h3]
  · rw [e, h1, h2]
    refine nodeLim_congr (fun c hc => above_node h4 (hc.trans e1) (hc.length_le.trans_lt (strict_length e1 e2))) ?_ ?_ _ _ _
    · exact above_mark h4 fun e3 => e2 (Prod.ext_iff.1 e3).1
    · exact fun c i => above_mark h4 fun e3 => absurd (Prod.ext_iff.1 e3).2 (by simp)

/-- **The caller itself, before its own source is read.** -/
theorem frame_above (h : aboveAll Φ (sideOf A).1 (sideOf A).2 p = aboveAll Φ (sideOf A).1 (sideOf A).2 p') :
    p.2.1 * Φ.size (p.2.2 (sideOf A).1) (sideOf A).2 = p'.2.1 * Φ.size (p'.2.2 (sideOf A).1) (sideOf A).2 ∧
    Φ.positive (p.2.2 (sideOf A).1) (sideOf A).2 = Φ.positive (p'.2.2 (sideOf A).1) (sideOf A).2 ∧
    (Φ.Fresh (p.2.2 (sideOf A).1) (sideOf A).2 ↔ Φ.Fresh (p'.2.2 (sideOf A).1) (sideOf A).2) := by
  obtain ⟨h1, h2, h3, -⟩ := same_frame (β := true) (nodes_above h)
  exact ⟨by rw [(all_above h).2.1, h2], h3, fresh_congr h1⟩

end all

/-- Positive cells are births. -/
theorem positive_fresh {Φ : FanSpace T Z} (h0 : Φ.start = none) {z : Z} {a : List ℕ} (h : Φ.positive z a = true) : Φ.Fresh z a := by
  rcases List.eq_nil_or_concat a with rfl | ⟨b, i, rfl⟩
  · exact ⟨by simp [FanSpace.rim, rimFrom, h0, startRim, Rim.whole], fun _ => h0⟩
  · refine ⟨?_, fun h1 => by simp at h1⟩
    have key : ∀ (b c : List ℕ) (R : Rim), rimFrom (Φ.path z) c R (b ++ [i]) =
        (rimFrom (Φ.path z) c R b).child (Φ.path z (c ++ b)) i (c ++ b ++ [i]) := by
      intro b
      induction b with
      | nil => intro c R; simp [rimFrom]
      | cons j b ih => intro c R; simp only [List.cons_append, rimFrom]; rw [ih]; simp
    unfold FanSpace.positive at h
    simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat,
      decide_eq_true_eq] at h
    obtain ⟨j, hj, hp⟩ := h
    unfold FanSpace.rim
    rw [List.concat_eq_append, key, List.nil_append]
    unfold Rim.child
    rw [hj]
    simp only [hp, ite_true]
    rfl

theorem root_fresh {Φ : FanSpace T Z} (h0 : Φ.start = none) (z : Z) : Φ.Fresh z [] :=
  ⟨by simp [FanSpace.rim, rimFrom, h0, startRim, Rim.whole], fun _ => h0⟩

end CriticalFK.P661
