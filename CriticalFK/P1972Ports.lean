import CriticalFK.P1972Cells

/-! P1972: the interfaces of corresponding pieces are the same up to the names; signatures and rows do not see the names. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659

section lists
variable (φ : Equiv.Perm ℕ)

theorem mem_names {l : List ℕ} {a : ℕ} : φ a ∈ l.map φ ↔ a ∈ l := List.mem_map_of_injective φ.injective

theorem rename_zip (l : List ℕ) : (l.map φ).zipIdx = rename φ l.zipIdx := by
  rw [List.zipIdx_map]; rfl

theorem rename_filter (l : List (ℕ × ℕ)) (p q : ℕ → Bool) (h : ∀ a, q (φ a) = p a) :
    (rename φ l).filter (fun a => q a.1) = rename φ (l.filter fun a => p a.1) := by
  unfold rename
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun a _ => h a.1

theorem values_rename (a b : List (ℕ × ℕ)) (rev : Bool) : transportValues (rename φ a) (rename φ b) rev = transportValues a b rev := by
  unfold transportValues rename
  rw [List.flatMap_map]
  congr 2
  funext u
  rw [List.filter_map, List.map_map]
  have : (List.filter ((fun b => decide (b.1 = φ u.1)) ∘ fun a : ℕ × ℕ => (φ a.1, a.2)) b) = b.filter fun b => decide (b.1 = u.1) :=
    List.filter_congr fun v _ => by simp
  simp only [this]
  rfl

theorem ports_rename (L : List (List ℕ)) : portSignature (L.map (List.map φ)) = portSignature L := by
  unfold portSignature
  dsimp only
  have h1 : ((L.map (List.map φ)).flatMap fun a => a.head?.toList ++ a.getLast?.toList) =
      (L.flatMap fun a => a.head?.toList ++ a.getLast?.toList).map φ := by
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext a
    rw [List.map_append, List.head?_map, List.getLast?_map, Option.toList_map, Option.toList_map]
  rw [h1, List.dedup_map_of_injective φ.injective, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  dsimp only [Function.comp]
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  dsimp only [Function.comp]
  have h2 : (a.map φ).filter (fun b => decide (b ∈ (L.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup.map φ)) =
      (a.filter fun b => decide (b ∈ (L.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup)).map φ := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun b _ => ?_
    simp only [Function.comp, mem_names]
  rw [h2]
  simp only [mem_names, idxOf_map_perm]
end lists

variable {x y : PalmSample}

theorem frame_labels (φ : ℕ → ℕ) (b : SlotFrame) (s : F14.Side) : sideLabels (frameMap φ b) s = rename φ (sideLabels b s) := by
  unfold sideLabels
  rw [show (frameMap φ b).active :: ((frameMap φ b).sideList s).reverse = (b.active :: (b.sideList s).reverse).map φ by
    cases s <;> simp [frameMap, SlotFrame.sideList], List.zipIdx_map]
  rfl

theorem fresh_sides {W : Across x.2.1 y.2.1} {z : PeelState (Mp x)} {w : PeelState (Mp y)} (h : StR W z w) (old : List ℕ) :
    w.freshSides (old.map W.names) = (z.freshSides old).map (rename W.names) := by
  unfold PeelState.freshSides
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  dsimp only [Function.comp]
  rw [h.rel.2, frame_labels]
  exact rename_filter W.names _ (fun a => decide (a ∉ old)) (fun a => decide (a ∉ old.map W.names)) fun a => by simp only [mem_names]

theorem RingR.interface {W : Across x.2.1 y.2.1} {r : RingPanel (Mp x)} {r' : RingPanel (Mp y)} (h : RingR W r r') (lo hi : ℕ) (b : Bool) :
    r'.interface lo hi b = rename W.names (r.interface lo hi b) := by
  obtain ⟨n, o, f, g, l, s⟩ := r
  obtain ⟨n', o', f', g', l', s'⟩ := r'
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  subst h1
  obtain rfl : f' = f := funext fun i => h3 i i rfl
  obtain rfl : s' = s := funext fun i => h4 i i rfl
  obtain rfl : l' = fun i => (l i).map W.names := funext fun i => h5 i i rfl
  unfold RingPanel.interface
  dsimp only
  rw [← rename_zip, List.map_filterMap]

theorem RingR.root {W : Across x.2.1 y.2.1} {r : RingPanel (Mp x)} {r' : RingPanel (Mp y)} (h : RingR W r r') (lo hi : ℕ) :
    (∃ i : Fin r'.length, i.val = 0 ∧ lo ≤ r'.baseIndex i ∧ r'.baseIndex i < hi) ↔
      ∃ i : Fin r.length, i.val = 0 ∧ lo ≤ r.baseIndex i ∧ r.baseIndex i < hi := by
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨⟨i.val, by rw [← h.len]; exact i.2⟩, h1, ?_⟩
    rwa [← h.base _ i rfl]
  · rintro ⟨i, h1, h2⟩
    refine ⟨⟨i.val, by rw [h.len]; exact i.2⟩, h1, ?_⟩
    rwa [h.base i _ rfl]

variable (T : Twin x y)
include T

/-- Interfaces which a piece creates. -/
theorem Twin.outputs {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p')
    (hb : ∀ s u, p.request = .central s u → p.outerStart ≤ p.outerStop ∧ p.outerStop ≤ palmBlue x) :
    p'.outputs = p.outputs.map (rename T.W.names) := by
  have ring : (∀ t u, p.request ≠ .central t u) → ∀ {b b'}, Option.Rel (StR T.W) b b' →
      (match b' with
        | some w => [(p'.panel.interface p'.outerStart p'.outerStop true).filter (fun a => a.1 ∈ w.disk.boundary),
            p'.panel.interface p'.outerStart p'.outerStop false]
        | none => []) = List.map (rename T.W.names) (match b with
        | some w => [(p.panel.interface p.outerStart p.outerStop true).filter (fun a => a.1 ∈ w.disk.boundary),
            p.panel.interface p.outerStart p.outerStop false]
        | none => []) := by
    intro hc b b' hbb
    have hp := T.panel h hc
    cases hbb with
    | none => rfl
    | @some z w h9 =>
      dsimp only
      rw [hp.interface, hp.interface, h.start, h.stop, h9.rel.1.boundary T.W.number]
      simp only [List.map_cons, List.map_nil]
      rw [rename_filter T.W.names _ (fun a => decide (a ∈ z.disk.boundary)) (fun a => decide (a ∈ z.disk.boundary.map T.W.names))
        fun a => by simp only [mem_names]]
  have h5 := h.before
  have h6 := h.after
  have h7 := h.request
  have h8 := h.start
  have h9 := h.stop
  unfold MosaicPiece.outputs
  rw [h7]
  cases hr : p.request with
  | sweep a s u =>
    dsimp only
    generalize p.before = b1 at h5 ⊢
    generalize p'.before = b1' at h5 ⊢
    generalize p.after = b2 at h6 ⊢
    generalize p'.after = b2' at h6 ⊢
    cases h5 with
    | none => rfl
    | some h5 =>
      cases h6 with
      | none => rfl
      | some h6 =>
        dsimp only
        rw [h5.rel.1.boundary T.W.number, fresh_sides h6]
  | face a κ => exact ring (by rw [hr]; intro _ _ h; cases h) h6
  | chunk a κ s u => exact ring (by rw [hr]; intro _ _ h; cases h) h6
  | central s u =>
    have hp : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr]
    have hp' : p'.panel = centralPanel y := by unfold MosaicPiece.panel; rw [h7, hr]
    obtain ⟨b1, b2⟩ := hb s u hr
    dsimp only
    rw [hp, hp', h8, h9, T.inter _ _ _ b1 b2, T.inter _ _ _ b1 b2]
    rfl
  | _ => rfl

theorem Twin.fresh (a : S12.Address) : ((mosaicCaller y a).map (·.fresh)).getD false = ((mosaicCaller x a).map (·.fresh)).getD false := by
  have h := T.code a
  generalize mosaicCaller x a = o at h ⊢
  generalize mosaicCaller y a = o' at h ⊢
  cases h with
  | none => rfl
  | some h => exact h.rel.fresh

theorem Twin.holds {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') : p'.holdsRoot ↔ p.holdsRoot := by
  have h7 := h.request
  unfold MosaicPiece.holdsRoot
  rw [h7]
  cases hr : p.request with
  | chunk a κ s u =>
    dsimp only
    rw [h.start, h.stop]
    exact (T.panel h (by rw [hr]; intro _ _ h; cases h)).root _ _
  | _ => exact Iff.rfl

/-- Interfaces which a piece consumes. -/
theorem Twin.inputs {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') :
    p'.inputs = p.inputs.map (rename T.W.names) := by
  have hd := T.holds h
  have h5 := h.before
  have h6 := h.after
  have h7 := h.request
  have h8 : Option.Rel (EvR T.W) p.events.head? p'.events.head? := by
    have := forall₂_get h.events 0
    rwa [← List.head?_eq_getElem?, ← List.head?_eq_getElem?] at this
  have h9 := h.last
  have h10 := T.fresh p.request.address
  unfold MosaicPiece.inputs
  rw [h7]
  generalize p.before = b1 at h5 ⊢
  generalize p'.before = b1' at h5 ⊢
  generalize p.after = b2 at h6 ⊢
  generalize p'.after = b2' at h6 ⊢
  generalize p.events.head? = b3 at h8 ⊢
  generalize p'.events.head? = b3' at h8 ⊢
  have jump : ∀ {z w e f}, StR T.W z w → EvR T.W e f → w.freshSides (f.after.disk.boundary ++ f.child.boundary) =
      (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map (rename T.W.names) := by
    intro z w e f h1 h2
    rw [h2.after.rel.1.boundary T.W.number, h2.child.boundary T.W.number, ← List.map_append, fresh_sides h1]
  cases hr : p.request with
  | sweep a s u =>
    cases h5 with
    | none => rfl
    | some h5 =>
      cases h6 with
      | none => rfl
      | some h6 =>
        dsimp only
        rw [h6.rel.1.boundary T.W.number, fresh_sides h5]
  | bridge a κ =>
    cases h5 with
    | none => rfl
    | some h5 =>
      cases h8 with
      | none => rfl
      | some h8 =>
        dsimp only
        rw [jump h5 h8, List.map_map, List.map_map]
        refine List.map_congr_left fun l _ => ?_
        simp [rename]
  | face a κ =>
    cases h5 with
    | none => rfl
    | some h5 =>
      cases h8 with
      | none => rfl
      | some h8 =>
        dsimp only
        rw [jump h5 h8]
        by_cases hq : p.holdsRoot
        · rw [ite_eq_left hq, ite_eq_left (hd.2 hq)]
        · rw [ite_eq_right hq, ite_eq_right (hd.not.2 hq)]; rfl
  | chunk a κ s u =>
    cases h5 with
    | none => rfl
    | some h5 =>
      cases h8 with
      | none => rfl
      | some h8 =>
        dsimp only
        rw [jump h5 h8]
        by_cases hq : p.holdsRoot
        · rw [ite_eq_left hq, ite_eq_left (hd.2 hq)]
        · rw [ite_eq_right hq, ite_eq_right (hd.not.2 hq)]; rfl
  | terminal a s =>
    cases h6 with
    | none => rfl
    | @some z w h6 =>
      rw [hr] at h10
      dsimp only
      rw [h9, h10, h6.rel.1.boundary T.W.number, h6.rel.2, frame_labels, rename_zip]
      split_ifs
      · rfl
      · rw [show (frameMap T.W.names z.frame).active :: (frameMap T.W.names z.frame).left.reverse ++ [(frameMap T.W.names z.frame).target] =
          (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).map T.W.names by simp [frameMap], rename_zip]
        rfl
  | _ => rfl

end CriticalFK.P1972
