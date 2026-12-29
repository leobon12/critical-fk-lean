import CriticalFK.P1480Word
import CriticalFK.P659Directions
import CriticalFK.P913Disjoint
import CriticalFK.P1272

/-! P1480: the side of a face step is the direction bit of its child, in every exact disk; the child of a face step is not one
of the two roots; the rim of a fresh node is whole. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1480
open I01 S03 ST1 P913

section one
variable {k : ℕ} {x : FiniteSample k}

/-- The physical coin of a face step is read at the outer flag of its child. -/
theorem face_side {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)} (hz : P872.Exact z.disk)
    (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs) (hp : 0 < a.child.filling.1) :
    s = if physicalDirection x a.child.outerFlag then .right else .left := by
  obtain ⟨-, -, -, e, ⟨hf, hn, hc, -⟩, hD, -, -, -, i, u, hu, hsu, -⟩ := P1172.event_face ha hs
  obtain ⟨m, h1, hfb, -⟩ := slot_letter ha hs hp hp
  -- one loop
  have hkeys := P659.ring_sideLoop (M := representative x.1.1) (fun y => z.disk.dart (e (.inr y))) (fun i => (runWord s runs)[i])
    (fun i b => (hz.2.1 _).1 ((hc (.inr (i, b))).1 trivial))
    (fun i => by rw [← hz.1, ← hf]; rfl)
    (fun i => by
      rw [← hz.2.2 _ ((hc (.inr (i, (runWord s runs)[i]))).1 trivial), ← hn]
      have : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := ite_eq_left rfl
      rw [this])
  -- the triangle at the slot 0
  have hsl := P656.slotDart_spec a.child hp 0
  set d := P656.slotDart a.child hp 0
  have hub : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl d)))) := by
    rw [← hc]; exact P490.Slot.uncrossed ⟨_, hsl⟩
  obtain ⟨q, hq⟩ := P872.uncrossed hz hub
  have ho : a.child.outerFlag = triangleFlag _ q := by
    unfold EmbeddedDisk.outerFlag
    rw [hsl]; dsimp only; rw [hD, hq]
  have hc2 := (hc (.inr (m, true))).1 trivial
  obtain ⟨v, hv⟩ := (hz.2.1 _).1 hc2
  have n2 := hz.2.2 _ hc2
  have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (m, true)) = .inl (.inl (.inl d)) := by
    refine (ite_eq_right ?_).trans (by rw [hfb]; rfl)
    rw [h1]; simp
  rw [← hn, m2, hv, hq] at n2
  have hvq : triangleOf (representative x.1.1) v = q := by
    simp only [tutteNext] at n2
    split_ifs at n2
    exact (Sum.inr.inj n2).symm
  have hloop : physicalLoopKey (representative x.1.1) (triangleFlag _ q) = physicalLoopKey (representative x.1.1) v := by
    apply physicalLoopKey_eq
    rcases P872.triangle_pair (hvq.trans (P872.triangle_flag q).symm) with h | h
    · rw [h]
    · rw [h]; exact P70.seam_component _ v
  have hk := hkeys i ((runWord s runs)[i]) m true
  rw [hu, hv] at hk
  change physicalLoopKey _ u = physicalLoopKey _ v at hk
  rw [ho]
  unfold physicalDirection at hsu ⊢
  rw [hloop, ← hk]
  exact hsu

/-- A face step takes a dart off which is not in its child. -/
theorem face_extra (fuel : ℕ) (z : PeelState (representative x.1.1)) {a} (h : a ∈ peelTrace x fuel z) {s runs}
    (hs : a.step = .face s runs) : ∃ d ∈ rg z.disk, d ∉ rg a.child := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at h
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some b =>
      have hb := P656.nextPeel_some hn
      simp only [peelTrace, hn, List.mem_cons] at h
      rcases h with rfl | h
      · obtain ⟨-, -, -, e, -, hD, -⟩ := P1172.event_face hb hs
        refine ⟨_, ⟨e (.inl (.inr false)), rfl⟩, ?_⟩
        rintro ⟨d, hd⟩
        rw [hD] at hd
        simpa using e.injective (hb.1.1 hd)
      · obtain ⟨d, h1, h2⟩ := ih b.after h
        exact ⟨d, (event_split hb).2.1 h1, h2⟩
end one

theorem cut_apart {n : ℕ+} {m : MarkedLoop n} {pair} (h : embeddedCut m = some pair) : Disjoint (rg pair.1) (rg pair.2) := by
  unfold embeddedCut at h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hex
  cases Option.some.inj h
  refine disjoint_left.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  simpa using hex.choose.symm.injective hb

/-- The child of a face step is not a root. -/
theorem not_root {x : PalmSample} {A B : S12.Address} {c e} (hc : finiteCaller x A = some c) (he : e ∈ callerTrace x.2.1 c)
    {s runs} (hs : e.step = .face s runs) (hp : 0 < e.child.filling.1)
    (hB : finiteCaller x B = some (detachedCaller x.2.1 c e)) : B ≠ [] ∧ B ≠ [0] := by
  obtain ⟨d, h1, h2⟩ : ∃ d ∈ rg c.disk, d ∉ rg e.child := by
    unfold callerTrace at he
    cases ht : c.target x.2.1 with
    | none => simp [ht] at he
    | some t => rw [ht] at he; exact face_extra _ _ he hs
  have h3 : rg e.child ⊆ rg c.disk := by
    have := (children_split c).2 (detachedCaller x.2.1 c e) (by
      rw [callerChildren, List.mem_mergeSort, List.mem_append]
      exact Or.inl (List.mem_map_of_mem he))
    rwa [P505.detachedCaller_disk] at this
  obtain ⟨y, hy⟩ : (rg e.child).Nonempty := ⟨_, P656.slotDart e.child hp 0, rfl⟩
  unfold finiteCaller at hc hB
  obtain ⟨pair, hq, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨pair', hq', hB⟩ := Option.bind_eq_some_iff.mp hB
  cases Option.some.inj (hq.symm.trans hq')
  have hd := cut_apart hq
  have h4 : rg c.disk ⊆ rg pair.1 ∨ rg c.disk ⊆ rg pair.2 := by
    rcases A with _ | ⟨_ | i, a⟩
    · cases Option.some.inj hc; exact Or.inl subset_rfl
    · exact Or.inr (descend_subset (c := freshCaller x.2.1 pair.2 true) a hc)
    · exact Or.inl (descend_subset (c := freshCaller x.2.1 pair.1 true) (i :: a) hc)
  constructor
  · rintro rfl
    have h5 : e.child = pair.1 := by
      rw [← P505.detachedCaller_disk x.2.1 c e, ← Option.some.inj hB]; rfl
    rw [h5] at h2 h3 hy
    rcases h4 with h4 | h4
    · exact h2 (h4 h1)
    · exact disjoint_left.1 hd hy (h4 (h3 hy))
  · rintro rfl
    have h5 : e.child = pair.2 := by
      rw [← P505.detachedCaller_disk x.2.1 c e, ← Option.some.inj hB]; rfl
    rw [h5] at h2 h3 hy
    rcases h4 with h4 | h4
    · exact disjoint_left.1 hd (h4 (h3 hy)) hy
    · exact h2 (h4 h1)

theorem fresh_rim {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : S48.TreeSpace Ω} {Φ : S48.FanSpace T Z}
    (h0 : Φ.start = none) {z : Z} {a : List ℕ} (h : Φ.Fresh z a) : Φ.rim z a = S48.Rim.whole a := by
  induction a using List.reverseRecOn with
  | nil => change S48.startRim Φ.start = _; rw [h0]; rfl
  | append_singleton a i _ =>
    have h1 := h.1
    rw [P660.rim_snoc] at h1 ⊢
    rcases P1272.child_or (Φ.rim z a) (Φ.path z a) i (a ++ [i]) with h2 | ⟨h2, -⟩
    · exact h2
    · have h3 := P1272.birth_len Φ z a a.length le_rfl
      rw [List.take_length, ← h2, h1] at h3
      simp at h3

end CriticalFK.P1480
#print axioms CriticalFK.P1480.face_side
#print axioms CriticalFK.P1480.not_root
#print axioms CriticalFK.P1480.fresh_rim
