import CriticalFK.P1997Kids
import CriticalFK.P1997Ranks

/-! P1997: the entries of two callers which are the same from the stops on (`SameEnd`) have the same names. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996

theorem rekey_named (n : ℕ) (x : Unit ⊕ S12.PrimaryNode) : named (P1163.rekey n x) = P1163.rekey n (named x) := by cases x <;> rfl
theorem rekey_source (n : ℕ) (x : Unit ⊕ S12.PrimaryNode) : nodeSource (P1163.rekey n x) = nodeSource x := by cases x <;> rfl
theorem rekey_relabel (n : ℕ) (σ : ℕ → Option ℕ) (x : Unit ⊕ S12.PrimaryNode) : (P1163.rekey n x).map id (relabelNode σ) = P1163.rekey n (x.map id (relabelNode σ)) := by cases x <;> rfl

theorem seat_lt {p : S12.PrimaryNode} {s : ℝ≥0} {j : ℕ} : seat p s j < 1 ↔ (remains p s j).isSome := by
  unfold seat
  cases h : remains p s j with
  | none => simp
  | some z =>
    have h1 := (remains_iff.1 h).2 s le_rfl
    simp only [Option.isSome_some, iff_true]
    rw [div_lt_one (by linarith [h1.1, h1.2])]
    linarith [h1.2]

theorem seat_left (p : S12.PrimaryNode) (s : ℝ≥0) : transmitted (ordered (seat p s)).1 = left p s := by
  rw [transmitted_eq]
  unfold left
  congr 1; funext j
  rw [Bool.eq_iff_iff, ← seat_lt]
  simp [ordered, onRim]

theorem zero_cons {T : S12.PrimaryInput} {r : ℕ} {e : S12.Address} : Zero T (r :: e) ↔ nodeSource (T []) = 0 ∧ ∀ i ≤ e.length, nodeSource (T (r :: e.take i)) = 0 := by
  unfold Zero
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _), fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero => exact h1
    | succ i => simpa using h2 i (by simpa using hi)

theorem relabel_all {σ : ℕ → Option ℕ} (h : ∀ k, σ k = some k) (x : Unit ⊕ S12.PrimaryNode) : x.map id (relabelNode σ) = x := by
  cases x with
  | inl _ => rfl
  | inr w =>
    have h1 : relabel σ w.2.2.2.2.2.2.2.1 = w.2.2.2.2.2.2.2.1 := funext fun k => by unfold relabel; rw [h]; rfl
    have h2 : relabelPairs σ w.2.2.2.2.2.2.2.2 = w.2.2.2.2.2.2.2.2 := funext fun k => by
      unfold relabelPairs; rw [h, h]; dsimp only; rw [Nat.pair_unpair]
    rw [Sum.map_inr]
    unfold relabelNode
    rw [h1, h2]

theorem left_all {p : S12.PrimaryNode} (h : ∀ j, (remains p 0 j).isSome) (k : ℕ) : left p 0 k = some k := by
  refine nth_iff.2 ⟨h k, ?_⟩
  rw [Nat.count_iff_forall.2 fun n _ => h n]

theorem tree_cons (a : S12.Address) (r : ℕ) (e : S12.Address) (T : S12.PrimaryInput) : treeBelow a T (r :: e) = P1163.rekey (Encodable.encode (r :: e)) (treeBelow (kid a r) T e) := by
  unfold treeBelow
  rw [below_cons]
  cases T (below' a (r :: e)) <;> rfl

section
variable {v v' : SurfaceInput} (hv : Tidy v) (hv' : Tidy v') {l l' : Spot} (E : SameEnd .marks v l.1 l.2.1 v' l'.1 l'.2.1)

/-- The numbers of side and time under which partners leave. -/
def SameBirth (v : SurfaceInput) (l : Spot) (v' : SurfaceInput) (l' : Spot) (d d' : S12.Address) : Prop :=
  ∃ i i' k u, d = kid l.1 i ∧ d' = kid l'.1 i' ∧ 0 < u ∧ BornAt v l.1 i k (l.2.1 + u) ∧ BornAt v' l'.1 i' k (l'.2.1 + u)

include E in
theorem after_paired : Paired v (kidsAfter v l) v' (kidsAfter v' l') (SameBirth v l v' l') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := E
  constructor
  · rintro _ ⟨i, k, τ, rfl, h1, h2⟩
    obtain ⟨u, rfl⟩ := exists_add_of_le h2.le
    have hu : 0 < u := pos_of_lt_add_right h2
    obtain ⟨i', g1, g2⟩ := (h u k hu).1 i h1
    exact ⟨_, ⟨i', k, _, rfl, g1, lt_add_of_pos_right _ hu⟩, g2, i, i', k, u, rfl, rfl, hu, h1, g1⟩
  · rintro _ ⟨i, k, τ, rfl, h1, h2⟩
    obtain ⟨u, rfl⟩ := exists_add_of_le h2.le
    have hu : 0 < u := pos_of_lt_add_right h2
    obtain ⟨i', g1, g2⟩ := (h u k hu).2 i h1
    exact ⟨_, ⟨i', k, _, rfl, g1, lt_add_of_pos_right _ hu⟩, g2, i', i, k, u, rfl, rfl, hu, g1, h1⟩

include hv' in
theorem apart_after : ∀ d ∈ kidsAfter v' l', ∀ d' ∈ kidsAfter v' l', ∀ p p', nodeAt v' d = some p → nodeAt v' d' = some p' → perimOf p = perimOf p' → d = d' := by
  rintro _ ⟨i, _, _, rfl, _, _⟩ _ ⟨i', _, _, rfl, _, _⟩ p p' h1 h2 h3
  exact hv'.apart _ _ _ _ _ _ h1 h2 h3

include hv hv' E in
/-- Names below the children of rank r. -/
theorem after_names {p p' : S12.PrimaryNode} (hp : nodeAt v l.1 = some p) (hp' : nodeAt v' l'.1 = some p') {d d' : S12.Address} {r : ℕ} (h1 : HasRank v (kidsAfter v l) d r)
    (h2 : HasRank v' (kidsAfter v' l') d' r) (e : S12.Address) :
    (Zero (treeBelow d v.1) e ↔ Zero (treeBelow d' v'.1) e) ∧
    (¬ Zero (treeBelow d v.1) e → named (treeBelow d v.1 e) = named (treeBelow d' v'.1 e)) ∧
    (Zero (treeBelow d v.1) e → (named (treeBelow d v.1 e)).map id (relabelNode (left p l.2.1)) = (named (treeBelow d' v'.1 e)).map id (relabelNode (left p' l'.2.1))) := by
  obtain ⟨g1, i, i', k, u, rfl, rfl, hu, g2, g3⟩ := (after_paired E).rank (apart_after hv') h1 h2
  obtain ⟨q, q', f1, f2, -, -, -, -, f3, f4, -⟩ := E
  rw [hp] at f1; cases f1
  rw [hp'] at f2; cases f2
  exact kid_names hv hv' hp hp' f3 f4 hu g2 g3 g1 e

include hv hv' E in
/-- **A caller stopped inside of its route, or at the start if it continues a list.** -/
theorem old_same {p p' : S12.PrimaryNode} (hp : nodeAt v l.1 = some p) (hp' : nodeAt v' l'.1 = some p') (hlife : (l.2.1 : ℝ≥0∞) < lifeOf p) {T T' : S12.PrimaryInput}
    (h0 : named (T []) = .inr (Encodable.encode ([] : S12.Address),false,false,0,0,0,stepWordPath 0 [],ordered (seat p l.2.1)))
    (h0' : named (T' []) = .inr (Encodable.encode ([] : S12.Address),false,false,0,0,0,stepWordPath 0 [],ordered (seat p' l'.2.1)))
    (h1 : ∀ r, ∃ d, HasRank v (kidsAfter v l) d r ∧ ∀ e, named (T (r :: e)) = named (P1163.rekey (Encodable.encode (r :: e)) (treeBelow d v.1 e)))
    (h1' : ∀ r, ∃ d, HasRank v' (kidsAfter v' l') d r ∧ ∀ e, named (T' (r :: e)) = named (P1163.rekey (Encodable.encode (r :: e)) (treeBelow d v'.1 e))) :
    normalMode (false,signOf p,ordered (seat p l.2.1)) = normalMode (false,signOf p',ordered (seat p' l'.2.1)) ∧
      ∀ e, named (normalTree (false,signOf p,ordered (seat p l.2.1)) T e) = named (normalTree (false,signOf p',ordered (seat p' l'.2.1)) T' e) := by
  obtain ⟨q, q', f1, f2, f3, -, -, -, f4, f5, -⟩ := id E
  rw [hp] at f1; cases f1
  rw [hp'] at f2; cases f2
  have side (k : Fin 2) : sideOf p k l.2.1 = sideOf p' k l'.2.1 := by simpa using f4 k 0 (by simpa using hlife)
  have hs (k : ℕ) : (left p l.2.1 k).map (seat p l.2.1) = (left p' l'.2.1 k).map (seat p' l'.2.1) := by
    have h2 := left_some f5 k
    cases h : left p l.2.1 k with
    | none =>
      rw [h] at h2
      cases h' : left p' l'.2.1 k with
      | none => rfl
      | some _ => rw [h'] at h2; cases h2
    | some j =>
      obtain ⟨j', z, g1, g2, g3⟩ := left_place f5 h
      rw [g1, Option.map_some, Option.map_some]
      unfold seat
      rw [g2, g3, side 0, side 1]
  obtain ⟨p1, p2⟩ := pull_eq hs
  have hroot {y} {T : S12.PrimaryInput} (h : named (T []) = .inr (Encodable.encode ([] : S12.Address),false,false,0,0,0,stepWordPath 0 [],y)) : nodeSource (T []) = 0 := by
    rw [← source_named, h]; rfl
  constructor
  · unfold normalMode
    simp only [Bool.false_eq_true, ite_false]
    rw [seat_left, seat_left, p1, p2, f3]
  · intro e
    rw [normal_named, normal_named]
    dsimp only
    rw [seat_left, seat_left]
    cases e with
    | nil =>
      have z {T : S12.PrimaryInput} (h : nodeSource (T []) = 0) : Zero T [] := fun i hi => by rw [List.take_nil]; exact h
      rw [ite_eq_left ⟨rfl, z (hroot h0)⟩, ite_eq_left ⟨rfl, z (hroot h0')⟩, h0, h0', Sum.map_inr, Sum.map_inr]
      unfold relabelNode
      dsimp only
      rw [p1, p2]
    | cons r e =>
      obtain ⟨d, g1, g2⟩ := h1 r
      obtain ⟨d', g1', g2'⟩ := h1' r
      have z {T T₀ : S12.PrimaryInput} (h : nodeSource (T []) = 0) (g : ∀ e, named (T (r :: e)) = named (P1163.rekey (Encodable.encode (r :: e)) (T₀ e))) : Zero T (r :: e) ↔ Zero T₀ e := by
        rw [zero_cons, and_iff_right h]
        refine forall₂_congr fun i _ => ?_
        rw [← source_named, g, source_named, rekey_source]
      obtain ⟨n1, n2, n3⟩ := after_names hv hv' E hp hp' g1 g1' e
      rw [z (hroot h0) g2, z (hroot h0') g2', g2, g2', rekey_named, rekey_named]
      by_cases hz : Zero (treeBelow d v.1) e
      · rw [ite_eq_left ⟨rfl, hz⟩, ite_eq_left ⟨rfl, n1.1 hz⟩, rekey_relabel, rekey_relabel, n3 hz]
      · rw [ite_eq_right fun h => hz h.2, ite_eq_right fun h => hz (n1.2 h.2), n2 hz]

include hv hv' E in
/-- **A fresh caller stopped at the start.** -/
theorem fresh_same {p p' : S12.PrimaryNode} (hp : nodeAt v l.1 = some p) (hp' : nodeAt v' l'.1 = some p') (hlife : (l.2.1 : ℝ≥0∞) < lifeOf p) (h : l.2.1 = 0) (h' : l'.2.1 = 0) (hs : sourceOf p ≠ 0) (hs' : sourceOf p' ≠ 0) (e : S12.Address) :
    named (treeBelow l.1 v.1 e) = named (treeBelow l'.1 v'.1 e) := by
  obtain ⟨q, q', f1, f2, f3, -, f0, -, f4, f5, -⟩ := id E
  rw [hp] at f1; cases f1
  rw [hp'] at f2; cases f2
  have a1 := left_all (hv.own _ _ hp hs)
  have a2 := left_all (hv'.own _ _ hp' hs')
  cases e with
  | cons r e =>
    have g1 : HasRank v (kidsAfter v l) (kid l.1 r) r := by
      have := hv.ranked _ _ hp r 0
      unfold kidsAfter at this ⊢; rw [h]; exact this
    have g1' : HasRank v' (kidsAfter v' l') (kid l'.1 r) r := by
      have := hv'.ranked _ _ hp' r 0
      unfold kidsAfter at this ⊢; rw [h']; exact this
    obtain ⟨n1, n2, n3⟩ := after_names hv hv' E hp hp' g1 g1' e
    rw [tree_cons, tree_cons, rekey_named, rekey_named]
    by_cases hz : Zero (treeBelow (kid l.1 r) v.1) e
    · have h3 := n3 hz
      rw [h, h', relabel_all a1, relabel_all a2] at h3
      rw [h3]
    · rw [n2 hz]
  | nil =>
    have side (k : Fin 2) : sideOf p k 0 = sideOf p' k 0 := by have := f4 k 0 (by simpa using hlife); rwa [h, h', add_zero] at this
    have hsrc : sourceOf p = sourceOf p' := f0 h
    have hlab (j : ℕ) : labelOf p j = labelOf p' j := by
      obtain ⟨j', z, g1, g2, g3⟩ := left_place f5 (show left p l.2.1 j = some j by rw [h]; exact a1 j)
      rw [h', a2 j] at g1; cases g1
      have o {p : S12.PrimaryNode} (h0 : ∀ j, 0 ≤ labelOf p j) (h : offset p j = some z) : 0 ≤ labelOf p j ∧ labelOf p j < 1 ∧ z = Int.fract (labelOf p j - sourceOf p) * perimOf p - sideOf p 0 0 := by
        refine ⟨h0 j, offset_label h, ?_⟩
        unfold offset at h
        unfold labelOf
        cases e : p.2.2.2.2.2.2.2.1 j with
        | inl _ => rw [e] at h; cases h
        | inr y =>
          rw [e] at h
          dsimp only at h
          split_ifs at h with h1
          exact (Option.some.inj h).symm
      obtain ⟨u1, u2, u3⟩ := o (fun j => ((hv.form _ _ hp).2 j).1) (remains_iff.1 g2).1
      obtain ⟨w1, w2, w3⟩ := o (fun j => ((hv'.form _ _ hp').2 j).1) (remains_iff.1 g3).1
      have hP : perimOf p = perimOf p' := by unfold perimOf; rw [side 0, side 1]
      have hpos : 0 < perimOf p := by
        have := (remains_iff.1 g2).2 0 zero_le
        unfold perimOf; linarith [this.1, this.2]
      have h5 : Int.fract (labelOf p j - sourceOf p) = Int.fract (labelOf p' j - sourceOf p') := by
        rw [u3, hP, side 0] at w3
        rw [hP] at hpos
        exact mul_right_cancel₀ hpos.ne' (by linarith)
      obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h5
      rw [hsrc] at hn
      have h6 : (n : ℝ) < 1 := by linarith
      have h7 : (-1 : ℝ) < n := by linarith
      have h8 : n = 0 := by
        have : n < 1 := by exact_mod_cast h6
        have : -1 < n := by exact_mod_cast h7
        omega
      rw [h8] at hn
      push_cast at hn; linarith
    rw [tree_some (w := p) (by rw [below_nil]; exact hp), tree_some (w := p') (by rw [below_nil]; exact hp')]
    have l1 : p.2.2.2.2.2.2.2 = p'.2.2.2.2.2.2.2 := by rw [(hv.form _ _ hp).1, (hv'.form _ _ hp').1, funext hlab]
    unfold named
    rw [Sum.map_inr, Sum.map_inr]
    unfold nodeNames
    dsimp only
    rw [l1, show p.2.1 = p'.2.1 from (congrArg Prod.fst f3 : (signOf p).1 = (signOf p').1), show p.2.2.1 = p'.2.2.1 from (congrArg Prod.snd f3 : (signOf p).2 = (signOf p').2), show p.2.2.2.1 = p'.2.2.2.1 from hsrc]

include hv hv' E in
/-- **Names of the entries of terminals.** -/
theorem stopped_same (hl : IsRest v l) {m m' : EntryMode} {T T' : S12.PrimaryInput} (h : Stopped v l m T) (h' : Stopped v' l' m' T') :
    normalMode m = normalMode m' ∧ ∀ e, named (normalTree m T e) = named (normalTree m' T' e) := by
  obtain ⟨p₀, e0, hlife⟩ := hl
  obtain ⟨p, hp, h⟩ := h
  rw [← show p = p₀ from Option.some.inj (hp.symm.trans e0)] at hlife
  obtain ⟨p', hp', h'⟩ := h'
  obtain ⟨q, q', f1, f2, f3, f6, f0, -⟩ := id E
  rw [hp] at f1; cases f1
  rw [hp'] at f2; cases f2
  have hiff : (l.2.1 = 0 ∧ sourceOf p ≠ 0) ↔ (l'.2.1 = 0 ∧ sourceOf p' ≠ 0) := by
    constructor
    · rintro ⟨g1, g2⟩; exact ⟨f6.1 g1, f0 g1 ▸ g2⟩
    · rintro ⟨g1, g2⟩; exact ⟨f6.2 g1, (f0 (f6.2 g1)).symm ▸ g2⟩
  rcases h with ⟨h1, h2, rfl, h4⟩ | ⟨h1, rfl, h3, h4⟩ <;> rcases h' with ⟨g1, g2, rfl, g4⟩ | ⟨g1, rfl, g3, g4⟩
  · refine ⟨by rw [f3], fun e => ?_⟩
    rw [normal_named, normal_named, ite_eq_right fun h => absurd h.1 (by simp), ite_eq_right fun h => absurd h.1 (by simp), h4, g4]
    exact fresh_same hv hv' E hp hp' hlife h1 g1 h2 g2 e
  · exact absurd (hiff.1 ⟨h1, h2⟩) g1
  · exact absurd (hiff.2 ⟨g1, g2⟩) h1
  · exact old_same hv hv' E hp hp' hlife h3 g3 h4 g4
end

end CriticalFK.P1997
