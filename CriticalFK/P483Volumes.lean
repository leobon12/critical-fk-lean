import CriticalFK.S48DefsFinite
import CriticalFK.P84Labels

/-! P483: the volumes of the pieces of an exploration add up to at most the volume of the disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F14 S08

instance finite_darts {k : ℕ} (D : S03.Disk k) : Finite (S03.DiskDart D) := by
  cases D with
  | inl u => exact inferInstanceAs (Finite (Fin 0))
  | inr T => exact inferInstanceAs (Finite (ST1.Dart T.1))

/-- Two disjoint copies of disks inside a disk. -/
lemma volume_add_le {C E D : Filling} (f : S03.DiskDart C.2 → S03.DiskDart D.2) (g : S03.DiskDart E.2 → S03.DiskDart D.2)
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ a b, f a ≠ g b)
    (cf : ∀ a, S03.diskCrossed C.2 a → S03.diskCrossed D.2 (f a))
    (cg : ∀ a, S03.diskCrossed E.2 a → S03.diskCrossed D.2 (g a)) :
    S03.diskVolume C.2 + S03.diskVolume E.2 ≤ S03.diskVolume D.2 := by
  have h1 := P84.crossed_card C.2
  have h2 := P84.crossed_card E.2
  have h3 := P84.crossed_card D.2
  let F : {d // S03.diskCrossed C.2 d} ⊕ {d // S03.diskCrossed E.2 d} → {d // S03.diskCrossed D.2 d} :=
    Sum.elim (fun a => ⟨f a.1, cf _ a.2⟩) fun a => ⟨g a.1, cg _ a.2⟩
  have hF : Function.Injective F := by
    rintro (a | a) (b | b) h
    · exact congrArg _ (Subtype.ext (hf (congrArg Subtype.val h)))
    · exact absurd (congrArg Subtype.val h) (hd _ _)
    · exact absurd (congrArg Subtype.val h).symm (hd _ _)
    · exact congrArg _ (Subtype.ext (hg (congrArg Subtype.val h)))
  have h4 := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sum] at h4
  omega

theorem attach_volume {D : Filling} {a : Step} {C E : S48.Piece D} (h : S48.Attach D a C E) :
    S03.diskVolume C.filling.2 + S03.diskVolume E.filling.2 ≤ S03.diskVolume D.2 := by
  have key : ∀ {α : Type} (e : α ≃ S03.DiskDart D.2) (E₀ : Filling)
      (r : S03.DiskDart E.filling.2 ≃ S03.DiskDart E₀.2) (u : S03.DiskDart C.filling.2 → α)
      (v : S03.DiskDart E₀.2 → α) (crossed : α → Prop), Function.Injective u → Function.Injective v →
      (∀ a b, u a ≠ v b) → (∀ a, crossed a ↔ S03.diskCrossed D.2 (e a)) →
      (∀ a, S03.diskCrossed C.filling.2 a → crossed (u a)) → (∀ a, S03.diskCrossed E₀.2 a → crossed (v a)) →
      (∀ a, S03.diskCrossed E.filling.2 a ↔ S03.diskCrossed E₀.2 (r a)) →
      S03.diskVolume C.filling.2 + S03.diskVolume E.filling.2 ≤ S03.diskVolume D.2 := by
    intro α e E₀ r u v crossed hu hv huv hc cu cv hr
    exact volume_add_le (fun a => e (u a)) (fun a => e (v (r a))) (e.injective.comp hu)
      (e.injective.comp (hv.comp r.injective)) (fun a b h => huv _ _ (e.injective h))
      (fun a h => (hc _).1 (cu _ h)) fun a h => (hc _).1 (cv _ ((hr a).1 h))
  match a, h with
  | .bridge .left j, h =>
    obtain ⟨-, E₀, r, e, hr, -, hj, -, -⟩ := h
    exact key e E₀ r (fun a => .inl (.inl a)) (fun a => .inl (.inr a)) _ (fun a b h => by simpa using h)
      (fun a b h => by simpa using h) (fun a b => by simp) hj.2.2.1 (fun a h => h) (fun a h => h) hr.2.2.2.1
  | .bridge .right j, h =>
    obtain ⟨-, E₀, r, e, hr, -, hj, -, -⟩ := h
    exact key e E₀ r (fun a => .inl (.inr a)) (fun a => .inl (.inl a)) _ (fun a b h => by simpa using h)
      (fun a b h => by simpa using h) (fun a b => by simp) hj.2.2.1 (fun a h => h) (fun a h => h) hr.2.2.2.1
  | .face s runs, h =>
    obtain ⟨-, -, E₀, r, e, hr, -, hj, -, -⟩ := h
    exact key e E₀ r (fun a => .inl (.inl (.inl a))) (fun a => .inl (.inl (.inr a))) _ (fun a b h => by simpa using h)
      (fun a b h => by simpa using h) (fun a b => by simp) hj.2.2.1 (fun a h => h) (fun a h => h) hr.2.2.2.1

theorem run_volume {D : Filling} {T : S48.Piece D} {b : SideLengths} {w : List Step} {l : List (S48.Piece D)}
    (h : S48.Run D T b w l) : (l.map fun p => S03.diskVolume p.filling.2).sum ≤ S03.diskVolume T.filling.2 := by
  induction h with
  | stop E b h => simp
  | step T b c a w l C E hT hc hC h hr ih =>
    rw [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (attach_volume h)

lemma sum_index_le (l : List ℕ) (F : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ i ∈ F, ∀ j ∈ F, m i = m j → i = j) :
    ∑ j ∈ F, (l[m j]?.getD 0) ≤ l.sum := by
  rw [← Finset.sum_image (f := fun i => l[i]?.getD 0) (g := m) (fun i hi j hj h => hm i hi j hj h)]
  have h1 : l.sum = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 := by
    rw [Finset.sum_range, ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (F.image m) (fun i => i < l.length)]
  rw [Finset.sum_eq_zero (s := (F.image m).filter fun i => ¬ i < l.length)
    (fun i hi => by rw [List.getElem?_eq_none (not_lt.1 (Finset.mem_filter.1 hi).2)]; rfl), add_zero]
  exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2

/-- **Finitely many different pieces.** -/
theorem kids_volume {x : S48.FDisk} {b : SideLengths} {w : List Step} {l : List (S48.Piece x.1)}
    (h : S48.Explores x b w l) (F : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ i ∈ F, ∀ j ∈ F, m i = m j → i = j) :
    ∑ j ∈ F, S03.diskVolume (S48.kid x l (m j)).1.2 ≤ S03.diskVolume x.1.2 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    ((sum_index_le (l.map fun p => S03.diskVolume p.filling.2) F m hm).trans (run_volume h.2.2.1))
  rw [List.getElem?_map]
  unfold S48.kid
  cases l[m j]? with
  | none => rfl
  | some p => rfl

/-- The perimeter of a piece which belongs to a step. -/
theorem kid_perimeter {x : S48.FDisk} {b : SideLengths} {w : List Step} {l : List (S48.Piece x.1)}
    (h : S48.Explores x b w l) {i : ℕ} {a : Step} (ha : w[i]? = some a) : (S48.kid x l i).1.1 = a.child := by
  have key : ∀ (T : S48.Piece x.1) (b : SideLengths) (w : List Step) (l : List (S48.Piece x.1)),
      S48.Run x.1 T b w l → ∀ (i : ℕ) (a : Step), w[i]? = some a → ∃ p : S48.Piece x.1, l[i]? = some p ∧ p.filling.1 = a.child := by
    intro T b w l hr
    induction hr with
    | stop E b h => intro i a h; simp at h
    | step T b c a w l C E hT hc hC h hr ih =>
      intro i a' h'
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h' ⊢; subst h'; exact ⟨_, rfl, hC⟩
      | succ i => simp only [List.getElem?_cons_succ] at h' ⊢; exact ih i a' h'
  obtain ⟨p, h1, h2⟩ := key _ _ _ _ h.2.2.1 i a ha
  unfold S48.kid
  rw [h1]; exact h2

end CriticalFK.P483
