import CriticalFK.P872Disk
import CriticalFK.P84AreaError
import CriticalFK.P491RingPerimeters

/-! P872: piece 2, one peeling step takes the disk apart completely. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P872
open I01 S03 ST1

variable {n : ℕ+} {M : Decorated n}

theorem triangle_pair {a b : Flag n} (h : triangleOf M a = triangleOf M b) :
    b = a ∨ b = seam M a := by
  have h1 : ∀ a b, Relation.EqvGen (fun t u : Flag n => seam M t = u) a b →
      b = a ∨ b = seam M a := by
    intro a b h
    induction h with
    | rel a b h => exact Or.inr h.symm
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (P70.seam_involutive M a).symm
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (P70.seam_involutive M a)
  exact h1 a b (Quotient.exact h)

theorem triangle_seam (t : Flag n) : triangleOf M (seam M t) = triangleOf M t :=
  (Quotient.sound (Relation.EqvGen.rel t (seam M t) rfl)).symm

theorem triangle_flag (q : TutteTriangle M) : triangleOf M (triangleFlag M q) = q := by
  unfold triangleFlag
  split_ifs
  · exact Quotient.out_eq q
  · rw [triangle_seam]; exact Quotient.out_eq q

theorem seam_edge (t : Flag n) : (seam M t).1.1 = t.1.1 := by
  unfold seam
  split_ifs <;> simp [across, edgeFlip]

/-- Side number `i` of a flag. -/
def side (M : Decorated n) (i : Fin 3) (t : Flag n) : Set (FlagSphere M.1.val) :=
  flagInclusion M.1.val t '' {p | barycentric p i = 0}

theorem side_across (i : Fin 3) (t : Flag n) : side M i (across M.1.val i t) = side M i t := by
  ext y
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · exact (P84.inclusion_side M t i p hp).symm
  · exact P84.inclusion_side M t i p hp

/-- The trace of a base from any flag of its triangle. -/
theorem base_trace {q : TutteTriangle M} {t : Flag n} (h : triangleOf M t = q) :
    tutteSideTrace M (.inr q) = side M (if t.1.1 ∈ M.2 then 2 else 0) t ∪
      side M (if t.1.1 ∈ M.2 then 2 else 0) (seam M t) := by
  change side M (if (triangleFlag M q).1.1 ∈ M.2 then 2 else 0) (triangleFlag M q) ∪
    side M (if (triangleFlag M q).1.1 ∈ M.2 then 2 else 0) (seam M (triangleFlag M q)) = _
  rcases triangle_pair (h.trans (triangle_flag q).symm) with e | e
  · rw [e]
  · rw [e, seam_edge, P70.seam_involutive M t, union_comm]

/-- A base has one trace, read from either of its two triangles. -/
theorem base_flip (q : TutteTriangle M) :
    tutteSideTrace M (tutteFlip M (.inr q)) = tutteSideTrace M (.inr q) := by
  set t := triangleFlag M q with ht
  change tutteSideTrace M (.inr (triangleOf M (across M.1.val (if t.1.1 ∈ M.2 then 2 else 0) t))) = _
  rw [base_trace rfl, base_trace (triangle_flag q), ← ht]
  by_cases hb : t.1.1 ∈ M.2
  · have h1 : (across M.1.val 2 t).1.1 = t.1.1 := by simp [across]
    have h2 : seam M (across M.1.val 2 t) = across M.1.val 2 (seam M t) := by
      simp only [seam, h1, hb, if_true]
      simp [across]
    simp only [hb, if_true, h1, h2, side_across]
  · have h1 : (across M.1.val 0 t).1.1 = t.1.1 := by simp [across, edgeFlip]
    have h2 : seam M (across M.1.val 0 t) = across M.1.val 0 (seam M t) := by
      simp only [seam, h1, hb, if_false]
      simp [across]
    simp only [hb, if_false, h1, h2, side_across]

theorem trace_flags {q : TutteTriangle M} {y : FlagSphere M.1.val}
    (hy : y ∈ tutteSideTrace M (.inr q)) :
    ∃ t, triangleOf M t = q ∧ y ∈ range (flagInclusion M.1.val t) := by
  rw [base_trace (triangle_flag q)] at hy
  rcases hy with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact ⟨_, triangle_flag q, p, rfl⟩
  · exact ⟨_, (triangle_seam _).trans (triangle_flag q), p, rfl⟩

theorem disk_pos {D : EmbeddedDisk M} (a : DiskDart D.filling.2) : D.filling.1 ≠ 0 := by
  intro h
  obtain ⟨⟨p, D⟩, d, c, b⟩ := D
  rcases D with u | T
  · exact Fin.elim0 a
  · have := T.2.2.1; simp at h; omega

/-- The active edge, from any dart which carries the active number. -/
theorem active_trace {z : PeelState M} {a : DiskDart z.disk.filling.2}
    (h : sideNumber (z.disk.dart a) = z.frame.active) :
    tutteSideTrace M (z.disk.dart a) ⊆ activeEdgeTrace z :=
  fun _ hy => mem_iUnion₂.mpr ⟨a, h, hy⟩

/-- A point of a disk with darts lies on a crossed interior triangle or on the edge of a dart. -/
theorem cell_cases {D : EmbeddedDisk M} (hD : Exact D) (a : DiskDart D.filling.2)
    {y : FlagSphere M.1.val} (hy : y ∈ D.cell) :
    (∃ b u t, D.dart b = .inl u ∧ diskCrossed D.filling.2 b ∧
      triangleOf M t = triangleOf M u ∧ y ∈ range (flagInclusion M.1.val t)) ∨
    ∃ b, y ∈ tutteSideTrace M (D.dart b) := by
  rcases hy with (hy | hy) | ⟨h0, -⟩
  · obtain ⟨t, ⟨b, -, u, hu, htu⟩, hy⟩ := mem_iUnion₂.mp hy
    exact Or.inl ⟨b, u, t, hu, (hD.2.1 b).2 ⟨u, hu⟩, htu.symm, hy⟩
  · exact Or.inr (mem_iUnion.mp hy)
  · exact absurd h0 (disk_pos a)

theorem mem_flags {D : EmbeddedDisk M} {b : DiskDart D.filling.2} {u t : Flag n}
    (hu : D.dart b = .inl u) (hc : diskCrossed D.filling.2 b)
    (ht : triangleOf M t = triangleOf M u) : range (flagInclusion M.1.val t) ⊆ D.cell :=
  fun _ hy => Or.inl (Or.inl (mem_iUnion₂.mpr ⟨t, ⟨b, fun i _ => crossed_off hc i, u, hu, ht.symm⟩, hy⟩))

theorem mem_edge {D : EmbeddedDisk M} (b : DiskDart D.filling.2) :
    tutteSideTrace M (D.dart b) ⊆ D.cell :=
  fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨b, hy⟩))

theorem uncrossed {D : EmbeddedDisk M} (hD : Exact D) {b : DiskDart D.filling.2}
    (h : ¬ diskCrossed D.filling.2 b) : ∃ q, D.dart b = .inr q := by
  cases hb : D.dart b with
  | inl t => exact absurd ((hD.2.1 b).2 ⟨t, hb⟩) h
  | inr q => exact ⟨q, rfl⟩

theorem cover_bridge {z : PeelState M} {D E : EmbeddedDisk M} (hz : Exact z.disk)
    (h : EmbeddedBridge z D E) : z.disk.cell ⊆ D.cell ∪ activeEdgeTrace z ∪ E.cell := by
  obtain ⟨e, ⟨hf, -, hc, hr⟩, hD, hE, -⟩ := h
  intro y hy
  rcases cell_cases hz (e (.inr false)) hy with ⟨b, u, t, hu, hb, htu, hy⟩ | ⟨b, hy⟩
  · obtain ⟨b, rfl⟩ := e.surjective b
    have hb' := (hc b).mpr hb
    rcases b with (d | d) | d
    · exact Or.inl (Or.inl (mem_flags (hD d ▸ hu) hb' htu hy))
    · exact Or.inr (mem_flags (hE d ▸ hu) hb' htu hy)
    · exact hb'.elim
  · obtain ⟨b, rfl⟩ := e.surjective b
    rcases b with (d | d) | d
    · exact Or.inl (Or.inl (mem_edge d (hD d ▸ hy)))
    · exact Or.inr (mem_edge d (hE d ▸ hy))
    · refine Or.inl (Or.inr (active_trace hr ?_))
      cases d
      · exact hy
      · obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inr false)) fun h => (hc _).mpr h
        have h1 : z.disk.dart (e (.inr true)) = tutteFlip M (z.disk.dart (e (.inr false))) := by
          rw [← hz.1, ← hf]; rfl
        rwa [h1, hq, base_flip, ← hq] at hy

theorem first_true {w : List Bool} (h : 0 < w.count true) :
    ∃ i : Fin w.length, w[i] = true ∧ ((w.take i.val).filter (fun b => b == w[i])).length = 0 := by
  have hx : ∃ i, ∃ hi : i < w.length, w[i] = true := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp h)
    exact ⟨i, hi, he⟩
  obtain ⟨hi, he⟩ := Nat.find_spec hx
  refine ⟨⟨Nat.find hx, hi⟩, he, ?_⟩
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hj' : j < Nat.find hx := hj.trans_le (List.length_take_le _ _)
  have := Nat.find_min hx (m := j) hj'
  simp only [List.getElem_take]
  intro hh
  exact this ⟨by omega, by simpa [he] using hh⟩

theorem cover_face {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {s : F14.Side} {runs : List ℕ} {a : PeelEvent (representative x.1.1)}
    (hz : Exact z.disk) (hs : a.step = .face s runs)
    (h : EmbeddedFace x z s runs a.child a.after.disk) :
    (facePanel x z a).outer = runs.length ∧ z.disk.cell ⊆
      a.child.cell ∪ (facePanel x z a).slice 0 runs.length ∪ a.after.disk.cell := by
  obtain ⟨hpos, -, -, e₀, h1, h2, h3, -⟩ := h
  have hx : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e := ⟨e₀, h1, h2, h3⟩
  have hcount := (P491.runWord_count s runs).1
  have hpanel : facePanel x z a = ⟨(runWord s runs).length, runs.length,
      (fun i => if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
        else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)),
      (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i,(runWord s runs)[i]))))),
      (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).map
        (fun b => sideNumber (z.disk.dart (hx.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel
    rw [hs]
    simp only [dif_pos hx]
  obtain ⟨⟨hf, hn, hc, hr⟩, hD, hE⟩ := hx.choose_spec
  set e := hx.choose with he
  rw [hpanel]
  refine ⟨rfl, ?_⟩
  -- the whole triangle at a letter lies in the slice
  have slice : ∀ (i : Fin (runWord s runs).length) (b : Bool) (u t : Flag (ST4.size k)),
      z.disk.dart (e (.inr (i, b))) = .inl u →
      triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u →
      range (flagInclusion (representative x.1.1).1.val t) ⊆
        (RingPanel.mk (M := representative x.1.1) (runWord s runs).length runs.length
          (fun i => if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
            else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1))
          (fun i => crossedFlag (z.disk.dart (e (.inr (i,(runWord s runs)[i])))))
          (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).map
            (fun b => sideNumber (z.disk.dart (e b))))
          (fun i => (runWord s runs)[i])).slice 0 runs.length := by
    intro i b u t hu ht y hy
    obtain ⟨v, hv⟩ := (hz.2.1 (e (.inr (i, (runWord s runs)[i])))).1 ((hc _).mp trivial)
    have huv : triangleOf (representative x.1.1) u = triangleOf (representative x.1.1) v := by
      by_cases hb : b = (runWord s runs)[i]
      · subst hb; rw [show u = v from Sum.inl.inj (hu.symm.trans hv)]
      · have hb' : b = !(runWord s runs)[i] := by
          cases b <;> cases hh : (runWord s runs)[i] <;> simp_all
        have h1 := hz.2.2 (e (.inr (i, (runWord s runs)[i]))) ((hc _).mp trivial)
        rw [← hn] at h1
        simp only [faceNext, if_true] at h1
        rw [← hb', hu, hv] at h1
        simp only [tutteNext] at h1
        split_ifs at h1
        rw [Sum.inl.inj h1, triangle_seam]
    refine mem_iUnion₂.mpr ⟨t, ⟨i, Nat.zero_le _, ?_, v, ?_, ht.trans huv⟩, hy⟩
    · have := (List.take_sublist (i.val+1) (runWord s runs)).count_le true
      rw [hcount] at this
      dsimp only
      split_ifs <;> omega
    · simp only [hv, crossedFlag]
  intro y hy
  rcases cell_cases hz (e (.inl (.inr false))) hy with ⟨b, u, t, hu, hb, htu, hy⟩ | ⟨b, hy⟩
  · obtain ⟨b, rfl⟩ := e.surjective b
    have hb' := (hc b).mpr hb
    rcases b with ((d | d) | d) | ⟨i, d⟩
    · exact Or.inl (Or.inl (mem_flags (hD d ▸ hu) hb' htu hy))
    · exact Or.inr (mem_flags (hE d ▸ hu) hb' htu hy)
    · exact hb'.elim
    · exact Or.inl (Or.inr (slice i d u t hu htu hy))
  · obtain ⟨b, rfl⟩ := e.surjective b
    rcases b with ((d | d) | d) | ⟨i, d⟩
    · exact Or.inl (Or.inl (mem_edge d (hD d ▸ hy)))
    · exact Or.inr (mem_edge d (hE d ▸ hy))
    · left; right
      -- the active edge is a side of the first ring triangle
      have hy : y ∈ tutteSideTrace (representative x.1.1)
          (z.disk.dart (e (.inl (.inr true)))) := by
        cases d
        · obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inl (.inr true))) fun h => (hc _).mpr h
          have h1 : z.disk.dart (e (.inl (.inr false))) = tutteFlip (representative x.1.1)
              (z.disk.dart (e (.inl (.inr true)))) := by
            rw [← hz.1, ← hf]; rfl
          rwa [h1, hq, base_flip, ← hq] at hy
        · exact hy
      obtain ⟨i, hi, h0⟩ := first_true (w := runWord s runs) (by omega)
      obtain ⟨u, hu⟩ := (hz.2.1 (e (.inr (i, false)))).1 ((hc _).mp trivial)
      have h1 := hz.2.2 (e (.inr (i, false))) ((hc _).mp trivial)
      have h2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs)
          (.inr (i, false)) = .inl (.inr true) := by
        have : ¬ false = (runWord s runs)[i] := by rw [hi]; simp
        simp only [faceNext, if_neg this, faceBase]
        rw [if_pos hi, if_pos h0]
        rfl
      rw [← hn, h2, hu] at h1
      obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inl (.inr true))) fun h => (hc _).mpr h
      rw [hq] at h1 hy
      simp only [tutteNext] at h1
      split_ifs at h1
      obtain ⟨t, ht, hy⟩ := trace_flags hy
      exact slice i false u t hu (ht.trans (Sum.inr.inj h1)) hy
    · left; right
      obtain ⟨u, hu⟩ := (hz.2.1 (e (.inr (i, d)))).1 ((hc _).mp trivial)
      rw [hu] at hy
      obtain ⟨p, -, rfl⟩ := hy
      exact slice i d u u hu rfl ⟨p, rfl⟩

/-- One step of the peeling, whatever it is, takes the disk apart completely. -/
theorem event_cover {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {e : PeelEvent (representative x.1.1)} (hx : Exact z.disk) (h : IsPeelEvent x z e) :
    match e.step with
    | .bridge _ _ => z.disk.cell ⊆ e.child.cell ∪ activeEdgeTrace z ∪ e.after.disk.cell
    | .face _ runs => (facePanel x z e).outer = runs.length ∧
        z.disk.cell ⊆ e.child.cell ∪ (facePanel x z e).slice 0 runs.length ∪
          e.after.disk.cell := by
  obtain ⟨-, -, -, -, h⟩ := h
  cases hs : e.step with
  | bridge s j =>
    cases hi : e.instruction with
    | bridge s' j' q =>
      rw [hs, hi] at h
      obtain ⟨-, -, -, h, -⟩ := h
      dsimp only
      split_ifs at h
      · exact cover_bridge hx h
      · refine (cover_bridge hx h).trans ?_
        rintro y ((hy | hy) | hy)
        · exact Or.inr hy
        · exact Or.inl (Or.inr hy)
        · exact Or.inl (Or.inl hy)
    | face => rw [hs, hi] at h; exact h.elim
  | face s runs =>
    cases hi : e.instruction with
    | bridge => rw [hs, hi] at h; exact h.elim
    | face s' d r c =>
      rw [hs, hi] at h
      exact cover_face hx hs h.2.2.1

end CriticalFK.P872
