import CriticalFK.P1374Touch

/-! P1824: a corner of a disk of positive perimeter is the origin of one of its darts, and a step leaves every such corner in the
child or in the survivor (exact, for each peel event whose child has positive perimeter). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1824
open I01 S03 S08 S48 P490 P872 ST1 P1374

/-- A corner of the map or of its dual. -/
def Corner {n : ℕ+} (M : Decorated n) (y : FlagSphere M.1.val) : Prop :=
  ∃ (t : ST1.Flag n) (b : Bool), y = flagInclusion M.1.val t (triangleCorner (if b then 2 else 0))

section origin
variable {n : ℕ+} {M : Decorated n}

theorem corner_same {t t' : ST1.Flag n} {p p' : Triangle} (h : flagInclusion M.1.val t p = flagInclusion M.1.val t' p') : p' = p :=
  (P489.fiber (fun _ => ()) (fun _ _ _ => rfl) h).1

theorem trace_origin (x : TutteSide M) {y} (hy : y ∈ tutteSideTrace M x) (hc : Corner M y) :
    y = sideOrigin M x ∨ y = sideOrigin M (tutteFlip M x) := by
  obtain ⟨t, b, rfl⟩ := hc
  rcases x with u | q
  · obtain ⟨p, -, hp⟩ := hy
    obtain rfl := corner_same hp
    rw [← hp]
    by_cases hb : b = u.2
    · left; rw [hb]; rfl
    · right
      rw [P490.flip_origin]
      have : b = !u.2 := by cases b <;> cases h : u.2 <;> simp_all
      rw [this]
  · have h1 : sideOrigin M (tutteFlip M (.inr q)) = flagInclusion M.1.val (triangleFlag M q)
        (triangleCorner (if (triangleFlag M q).2 then 2 else 0)) := by rw [← P490.origin_end]; rfl
    have h2 : sideOrigin M (.inr q) = flagInclusion M.1.val (seam M (triangleFlag M q))
        (triangleCorner (if (triangleFlag M q).2 then 2 else 0)) := rfl
    have key : ∀ p : Triangle, barycentric p (if (triangleFlag M q).1.1 ∈ M.2 then 2 else 0) = 0 →
        triangleCorner (if b then 2 else 0) = p → b = (triangleFlag M q).2 := by
      rintro p hp rfl
      have ht := (P490.first_iff M _).mp (P70.triangleFlag_first M q)
      by_cases ho : (triangleFlag M q).1.1 ∈ M.2
      · rw [ht.mpr ho]
        cases b
        · rfl
        · simp [ho, barycentric, triangleCorner] at hp
      · have hb : (triangleFlag M q).2 = true := by
          cases h : (triangleFlag M q).2
          · exact absurd (ht.mp h) ho
          · rfl
        rw [hb]
        cases b
        · simp [ho, barycentric, triangleCorner] at hp
        · rfl
    rcases hy with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
    · right; rw [h1, ← key p hp (corner_same he), ← he, corner_same he]
    · left; rw [h2, ← key p hp (corner_same he), ← he, corner_same he]

/-- **A corner of a disk is the origin of one of its darts.** -/
theorem origin_of {D : EmbeddedDisk M} (hD : Exact D) (h0 : 0 < D.filling.1) {y} (hy : y ∈ D.cell) (hc : Corner M y) :
    ∃ a, sideOrigin M (D.dart a) = y := by
  have key : ∀ a, y ∈ tutteSideTrace M (D.dart a) → ∃ a, sideOrigin M (D.dart a) = y := fun a h => by
    rcases trace_origin _ h hc with h | h
    · exact ⟨a, h.symm⟩
    · exact ⟨diskFlip D.filling.2 a, by rw [hD.1, h]⟩
  rcases hy with (hy | hy) | hy
  · obtain ⟨t, ht, p, hp⟩ := mem_iUnion₂.1 hy
    obtain ⟨a, ha⟩ := (hD.good.flags_iff t).1 ht
    refine key a ?_
    obtain ⟨t', b, rfl⟩ := hc
    rw [ha]
    refine ⟨p, ?_, hp⟩
    rw [← corner_same hp]
    cases b <;> simp [barycentric, triangleCorner]
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    exact key a ha
  · exact absurd hy.1 h0.ne'

end origin

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}

theorem bridge_vertex {A B : EmbeddedDisk (representative x.1.1)} (hF : Fair z.disk) (h : EmbeddedBridge z A B)
    (d : DiskDart z.disk.filling.2) : sideOrigin _ (z.disk.dart d) ∈ A.cell ∪ B.cell := by
  obtain ⟨e, he, hA, hB, -, -, pA, pB⟩ := h
  obtain ⟨b, rfl⟩ := e.surjective d
  rcases b with (d | d) | _ | _
  · rw [← hA]; exact Or.inl (P1284.origin_mem_cell A d)
  · rw [← hB]; exact Or.inr (P1284.origin_mem_cell B d)
  · right
    rcases Nat.eq_zero_or_pos B.filling.1 with h0 | h0
    · rw [← pB h0]; exact Or.inr ⟨h0, rfl⟩
    · obtain ⟨d, hd⟩ := bd_exists B.filling.2 h0 0
      have h1 := model_turn he hF.turn (.inr false)
      have h2 : bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 (.inr false)) = .inl (.inr d) := next_true hd
      simp only [h2, ← hB d] at h1
      rw [← h1]; exact P1284.origin_mem_cell B d
  · left
    rcases Nat.eq_zero_or_pos A.filling.1 with h0 | h0
    · rw [← pA h0]; exact Or.inr ⟨h0, rfl⟩
    · obtain ⟨d, hd⟩ := bd_exists A.filling.2 h0 0
      have h1 := model_turn he hF.turn (.inr true)
      have h2 : bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 (.inr true)) = .inl (.inl d) := next_false hd
      simp only [h2, ← hA d] at h1
      rw [← h1]; exact P1284.origin_mem_cell A d

/-- **Every corner before a step lies in the child or in the survivor.** -/
theorem corner_split (hz : Exact z.disk) (hF : Fair z.disk) (ha : IsPeelEvent x z a) (hp : 0 < a.child.filling.1) {y}
    (hy : y ∈ z.disk.cell) (hc : Corner _ y) : y ∈ a.child.cell ∪ a.after.disk.cell := by
  obtain ⟨d, rfl⟩ := origin_of hz (P874.valid_pos ha.1) hy hc
  have hE := ha
  obtain ⟨hv, hv', -, -, hm⟩ := ha
  cases hs : a.step with
  | bridge s j =>
    cases hi : a.instruction with
    | face => rw [hs, hi] at hm; exact hm.elim
    | bridge s' j' q =>
      rw [hs, hi] at hm
      obtain ⟨-, -, -, hm, -⟩ := hm
      split_ifs at hm
      · exact bridge_vertex hF hm d
      · exact union_comm _ _ ▸ bridge_vertex hF hm d
  | face s runs =>
    cases hi : a.instruction with
    | bridge => rw [hs, hi] at hm; exact hm.elim
    | face s' d' r c =>
      rw [hs, hi] at hm
      obtain ⟨-, -, ⟨hpos, hsum, hq, e, he, hA, hB, -⟩, -⟩ := hm
      have h2 : 2 ≤ z.disk.filling.1 := by
        rw [P656.valid_perimeter hv]; simp [SideLengths.perimeter]
      have hle : runs.length ≤ a.after.disk.filling.1 := by omega
      have H : RW a.child.filling.2 a.after.disk.filling.2 (I01.runWord s runs) := run_RW _ _ s hpos hsum.symm hle
      have ht := model_turn he hF.turn
      obtain ⟨b, rfl⟩ := e.surjective d
      have inE : ∀ d, sideOrigin _ (z.disk.dart (e (.inl (.inl (.inr d))))) ∈ a.after.disk.cell := fun d => by
        rw [← hB]; exact P1284.origin_mem_cell _ d
      rcases b with ((d | d) | b) | ⟨i, _ | _⟩
      · rw [← hA]; exact Or.inl (P1284.origin_mem_cell _ d)
      · exact Or.inr (inE d)
      · right
        cases b with
        | false =>
          obtain ⟨d, hd⟩ := bd_exists a.after.disk.filling.2 (by omega) 0
          rw [← root_inv (fun b => sideOrigin _ (z.disk.dart (e b))) H ht hd]
          exact inE d
        | true =>
          obtain ⟨d, -, hd⟩ := H.next_root
          have := ht (.inl (.inr true))
          change sideOrigin _ (z.disk.dart (e (faceNext _ _ _ (.inl (.inr false))))) = _ at this
          rw [hd] at this
          rw [← this]; exact inE d
      · left
        obtain ⟨j, hj, -⟩ := ct_surj (w := I01.runWord s runs) (b := false) (c := 0) (by rw [run_false]; omega)
        exact ring_vertex ⟨he, hA, hB⟩ hp hF.turn hj i
      · right
        obtain ⟨d, hd⟩ := bd_exists a.after.disk.filling.2 (by omega) (ct (I01.runWord s runs) true (i.val + 1) - 1)
        rw [link_inv' (fun b => sideOrigin _ (z.disk.dart (e b))) H ht i hd]
        exact inE d

end CriticalFK.P1824
#print axioms CriticalFK.P1824.corner_split
