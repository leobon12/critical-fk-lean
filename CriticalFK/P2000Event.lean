import CriticalFK.P2000Corner
import CriticalFK.P659CallerTrace
import CriticalFK.P874Split
import CriticalFK.P1742Corner
import CriticalFK.P1351

/-! P2000: one peeling step. `Faithful`: two corners of a disk which meet in the sphere are the same vertex of the disk. The pieces of a step
inherit this. The point of a child without boundary is a corner of the disk before the step and no corner of the survivor. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open I01 S03 S08 S48 P490 P656 P659

section one
variable {n : ℕ+} {M : ST1.Decorated n}

/-- Darts of the disk with the same corner in the sphere are at the same vertex of the disk. -/
def Faithful (D : EmbeddedDisk M) : Prop := ∀ (β : Type) (f : DiskDart D.filling.2 → β), Turn D.filling f →
  ∀ a c, sideOrigin M (D.dart a) = sideOrigin M (D.dart c) → f a = f c

theorem pull {z : PeelState M} {α γ : Type} {flip next : α → α} {crossed : α → Prop} {root : α} {e : α ≃ DiskDart z.disk.filling.2}
    (he : ActiveModel z flip next crossed root e) {g : α → γ} (hg : ∀ x, g (next (flip x)) = g x) :
    Turn z.disk.filling (fun d => g (e.symm d)) := fun d => by
  obtain ⟨y, rfl⟩ := e.surjective d
  have : diskNext z.disk.filling.2 (diskFlip z.disk.filling.2 (e y)) = e (next (flip y)) := by rw [he.2.1, he.1]
  simp only [this, Equiv.symm_apply_apply, hg]

theorem Faithful.model {z : PeelState M} (h : Faithful z.disk) {α γ : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart z.disk.filling.2} (he : ActiveModel z flip next crossed root e) {g : α → γ} (hg : ∀ x, g (next (flip x)) = g x) {x y : α}
    (hxy : sideOrigin M (z.disk.dart (e x)) = sideOrigin M (z.disk.dart (e y))) : g x = g y := by
  simpa using h γ _ (pull he hg) _ _ hxy

theorem Faithful.piece {z : PeelState M} (h : Faithful z.disk) {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart z.disk.filling.2} (he : ActiveModel z flip next crossed root e) {C : EmbeddedDisk M} {ι : DiskDart C.filling.2 → α}
    (hC : ∀ a, C.dart a = z.disk.dart (e (ι a)))
    (hg : ∀ (β : Type) (f : DiskDart C.filling.2 → β), Turn C.filling f → ∃ g : α → Option β, (∀ x, g (next (flip x)) = g x) ∧ ∀ a, g (ι a) = some (f a)) :
    Faithful C := by
  intro β f hf a c hac
  obtain ⟨g, h1, h2⟩ := hg β f hf
  rw [hC, hC] at hac
  have := h.model he h1 hac
  rw [h2, h2] at this
  exact Option.some.inj this
end one

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}

/-- The word of a ring at a state with source and target. -/
theorem face_word (ha : IsPeelEvent x z a) {s runs} (hs : a.step = .face s runs) :
    RW a.child.filling.2 a.after.disk.filling.2 (runWord s runs) := by
  obtain ⟨hz, -, -, -, hm⟩ := ha
  cases hi : a.instruction with
  | bridge => rw [hs, hi] at hm; exact hm.elim
  | face s' d r c =>
    rw [hs, hi] at hm
    obtain ⟨-, -, ⟨hk, hsum, hper, -⟩, -⟩ := hm
    refine run_RW _ _ s hk hsum.symm ?_
    rw [valid_perimeter hz] at hper
    dsimp [SlotFrame.lengths, SideLengths.perimeter] at hper
    omega

/-- What a step is. In a bridge the root dart is `.inr false`. -/
theorem event_cases (ha : IsPeelEvent x z a) :
    (∃ j, a.step = .bridge .left j ∧ EmbeddedBridge z a.child a.after.disk) ∨
    (∃ j, a.step = .bridge .right j ∧ EmbeddedBridge z a.after.disk a.child) ∨
    ∃ s runs, a.step = .face s runs ∧ EmbeddedFace x z s runs a.child a.after.disk := by
  obtain ⟨-, -, -, -, hm⟩ := ha
  cases hs : a.step with
  | bridge s j =>
    cases hi : a.instruction with
    | face => rw [hs, hi] at hm; exact hm.elim
    | bridge s' j' r =>
      rw [hs, hi] at hm
      obtain ⟨-, -, -, hm, -⟩ := hm
      cases s
      · exact .inl ⟨j, rfl, by simpa using hm⟩
      · exact .inr (.inl ⟨j, rfl, by simpa using hm⟩)
  | face s runs =>
    cases hi : a.instruction with
    | bridge => rw [hs, hi] at hm; exact hm.elim
    | face s' d r c => rw [hs, hi] at hm; exact .inr (.inr ⟨s, runs, rfl, hm.2.2.1⟩)

theorem event_faithful (h : Faithful z.disk) (ha : IsPeelEvent x z a) : Faithful a.child ∧ Faithful a.after.disk := by
  have bridge : ∀ {D E : EmbeddedDisk (ST1.representative x.1.1)}, EmbeddedBridge z D E → Faithful D ∧ Faithful E := by
    rintro D E ⟨e, he, hD, hE, -⟩
    refine ⟨h.piece he hD fun β f hf => ?_, h.piece he hE fun β f hf => ?_⟩
    · obtain ⟨g, h1, h2, -⟩ := left_extend (B := E.filling.2) f hf; exact ⟨g, h1, h2⟩
    · obtain ⟨g, h1, h2, -⟩ := right_extend (A := D.filling.2) f hf; exact ⟨g, h1, h2⟩
  rcases event_cases ha with ⟨j, -, hb⟩ | ⟨j, -, hb⟩ | ⟨s, runs, hs, -, -, -, e, he, hD, hE, -⟩
  · exact bridge hb
  · exact (bridge hb).symm
  · have H := face_word ha hs
    refine ⟨h.piece he hD fun β f hf => ?_, h.piece he hE fun β f hf => ?_⟩
    · obtain ⟨g, h1, h2, -⟩ := inner_extend H f hf; exact ⟨g, h1, h2⟩
    · obtain ⟨g, h1, h2, -⟩ := outer_extend H f hf; exact ⟨g, h1, h2⟩

/-- Around a child without boundary all bases of the ring lie outside, and its darts all begin at one corner. -/
theorem ring_point {p q : ℕ} {D : Disk p} {E : Disk q} {w : List Bool} (H : RW D E w) (h0 : p = 0) :
    (∀ i : Fin w.length, w[i] = true) ∧ ∀ {β : Type} (g : FaceDart D E w.length → β), (∀ x, g (faceNext D E w (faceFlip D E x)) = g x) →
      ∀ i, g (.inr (i,false)) = g (.inr (⟨0,H.pos⟩,false)) := by
  have hw : ∀ i : Fin w.length, w[i] = true := by
    intro i
    by_contra hi
    have := ct_lt (b := false) (i := i) (by simpa using hi)
    rw [H.inner] at this; omega
  refine ⟨hw, fun g hg i => ?_⟩
  have step : ∀ i, g (.inr (i,false)) = g (.inr (cyclicPrev i,false)) := by
    intro i
    rw [← hg (.inr (i,false))]
    change g (faceNext D E w (.inr (cyclicPrev i,true))) = _
    rw [next_ring, hw, ite_eq_left rfl]; rfl
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [step, ← ih (by omega)]
    congr 3
    apply Fin.ext
    rcases prev_cases (⟨m+1,hm⟩ : Fin w.length) with h | ⟨h, -⟩
    · simpa using h
    · simp at h

/-- In a face step the point child is the inner end of any link. -/
theorem face_point (hz : Located z.disk) (ha : IsPeelEvent x z a) {s runs} (hs : a.step = .face s runs)
    (h0 : a.child.filling.1 = 0) {e : FaceDart a.child.filling.2 a.after.disk.filling.2 (runWord s runs).length ≃ DiskDart z.disk.filling.2}
    (he : FacePanelIdentification x z s runs a.child a.after.disk e) :
    a.child.point = sideOrigin _ (z.disk.dart (e (.inr (⟨0,(face_word ha hs).pos⟩,false)))) := by
  have H := face_word ha hs
  have hE := (event_located hz ha).2
  have hm := ha
  obtain ⟨hv, -, -, -, hm⟩ := hm
  rcases event_cases ha with ⟨j, h, -⟩ | ⟨j, h, -⟩ | ⟨s', runs', h, -, -, -, e₀, h1, -, -, hD, hEb, i, t, ht, -, hp⟩
  · rw [hs] at h; cases h
  · rw [hs] at h; cases h
  rw [hs] at h; cases h
  obtain ⟨T, r, hT⟩ := valid_rooted hv
  have hring := P1351.ring_unique rfl rfl _ (hT.join hv.1 h1) (hT.join hv.1 he.1) (i, (runWord s runs)[i])
  have hring := r.symm.injective hring
  rw [hring] at ht
  obtain ⟨hw, hc⟩ := ring_point H h0
  have turn {β : Type} (f : TutteSide (ST1.representative x.1.1) → β) (hf : Turn z.disk.filling (fun a => f (z.disk.dart a))) (y) :
      f (z.disk.dart (e (faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (faceFlip _ _ y)))) = f (z.disk.dart (e y)) := by
    rw [he.1.2.1, he.1.1]; exact hf (e y)
  rw [hp h0, ← hc (fun y => sideOrigin _ (z.disk.dart (e y))) (turn _ hz.vertex) i]
  rw [hw] at ht
  -- colour of the link
  have hcol : P70.sideColor _ (z.disk.dart (e (.inr (i,true)))) = z.disk.blue := by
    have hq : 0 < a.after.disk.filling.1 := (H.ct_pos H.pos).trans_le H.outer
    obtain ⟨b, hb⟩ := bd_exists a.after.disk.filling.2 hq (ct (runWord s runs) true (i.val+1) - 1)
    rw [link_inv' (fun y => P70.sideColor _ (z.disk.dart (e y))) H (turn _ hz.color) i hb]
    change P70.sideColor _ (z.disk.dart (e _)) = _
    rw [← he.2.2, ← hEb]
    exact hE.rim b ⟨_, hb⟩
  rw [ht] at hcol
  have hns : ¬ Slot z.disk.filling.2 (e (.inr (i,true))) := fun h => h.uncrossed ((he.1.2.2.1 _).1 trivial)
  have hn : z.disk.dart (e (.inr (i,false))) = tutteNext _ (.inl t) := by
    rw [← ht, ← hz.next _ hns, ← he.1.2.1, next_ring, hw, ite_eq_left rfl]; rfl
  rw [hn, origin_end, flip_origin]
  have : t.2 = a.child.blue := by
    rw [hD, ← hcol]; cases h : t.2 <;> simp [P70.sideColor, h]
  rw [this]
  cases a.child.blue <;> rfl

/-- The point of a child is a corner of the disk before the step, and no corner of the survivor. -/
theorem point_apart (h : Faithful z.disk) (hz : Located z.disk) (ha : IsPeelEvent x z a) (h0 : a.child.filling.1 = 0) :
    (∃ d, a.child.point = sideOrigin _ (z.disk.dart d)) ∧ ∀ b, sideOrigin _ (a.after.disk.dart b) ≠ a.child.point := by
  rcases event_cases ha with ⟨j, -, e, he, -, hE, -, -, hp, -⟩ | ⟨j, -, e, he, hE, -, -, -, -, hp⟩ | ⟨s, runs, hs, -, -, -, e, he, hD, hE, -⟩
  · refine ⟨⟨_, hp h0⟩, fun b hb => ?_⟩
    rw [hp h0, hE] at hb
    obtain ⟨g, h1, h2, -, h3⟩ := right_extend (A := a.child.filling.2) (B := a.after.disk.filling.2) (fun _ => ()) (fun _ => rfl)
    have := h.model he h1 hb
    rw [h2, h3] at this; cases this
  · refine ⟨⟨_, hp h0⟩, fun b hb => ?_⟩
    rw [hp h0, hE] at hb
    obtain ⟨g, h1, h2, -, h3⟩ := left_extend (A := a.after.disk.filling.2) (B := a.child.filling.2) (fun _ => ()) (fun _ => rfl)
    have := h.model he h1 hb
    rw [h2, h3] at this; cases this
  · have hp := face_point hz ha hs h0 ⟨he, hD, hE⟩
    refine ⟨⟨_, hp⟩, fun b hb => ?_⟩
    rw [hp, hE] at hb
    obtain ⟨g, h1, h2, -, h3⟩ := outer_extend (face_word ha hs) (fun _ => ()) (fun _ => rfl)
    have := h.model he h1 hb
    rw [h2, h3] at this; cases this

end CriticalFK.P2000
