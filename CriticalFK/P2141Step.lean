import CriticalFK.P2046Scene

/-! P2141: what one step does to a side of the disk before it: the side stays, or it lies in the disk which is cut off, or the step glues it to
another edge of the rim, or it lies on the ring (then there is a next inner base). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2141
open I01 P2046

theorem mem_sides {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {s : S03.TutteSide M} : s ∈ D.sides ↔ ∃ a, D.dart a = s := by
  constructor
  · intro h
    obtain ⟨a, -, h⟩ := List.mem_map.1 h
    exact ⟨a, h⟩
  · rintro ⟨a, rfl⟩
    exact side_mem D a

/-- The next inner letter of a word. -/
theorem nearest (w : List Bool) (h : false ∈ w) (i : Fin w.length) : ∃ i' : Fin w.length, w[i'] = false ∧
    ∀ l : Fin w.length, (i ≤ l ∧ l < i') ∨ (i' < l ∧ l ≤ i) → w[l] = true := by
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem h
  obtain ⟨i', h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun l : Fin w.length => w[l] = false)
    (fun l => (l.val - i.val) + (i.val - l.val)) ⟨⟨k, hk⟩, by simpa using hk'⟩
  refine ⟨i', by simpa using h1, fun l hl => ?_⟩
  by_contra h3
  have h4 := h2 l (by simpa using h3)
  simp only [Fin.le_def, Fin.lt_def] at hl
  omega

theorem inner_letter (s : F14.Side) {runs : List ℕ} (h : 0 < runs.sum) : false ∈ runWord s runs := by
  obtain ⟨r, hr, h0⟩ : ∃ r ∈ runs, 0 < r := by
    by_contra hc
    push Not at hc
    exact h.ne' (List.sum_eq_zero fun r hr => Nat.le_zero.1 (hc r hr))
  refine List.mem_flatten.2 ⟨true :: List.replicate r false, List.mem_map.2 ⟨r, ?_, rfl⟩, List.mem_cons_of_mem _ (List.mem_replicate.2 ⟨h0.ne', rfl⟩)⟩
  split_ifs
  · exact hr
  · exact List.mem_reverse.2 hr

variable {k : ℕ} {x : FiniteSample k}

theorem bridge_side {z : PeelState (ST1.representative x.1.1)} {D E : EmbeddedDisk (ST1.representative x.1.1)} (hz : P872.Exact z.disk)
    (h : EmbeddedBridge z D E) {s} (hs : s ∈ z.disk.sides) : s ∈ D.sides ∨ s ∈ E.sides ∨ crossedFlag s = none := by
  obtain ⟨e, ⟨-, -, hc, -⟩, hD, hE, -⟩ := h
  obtain ⟨a, rfl⟩ := mem_sides.1 hs
  obtain ⟨b, rfl⟩ := e.surjective a
  rcases b with (b | b) | b
  · exact .inl (mem_sides.2 ⟨b, hD b⟩)
  · exact .inr (.inl (mem_sides.2 ⟨b, hE b⟩))
  · obtain ⟨q, hq⟩ := P872.uncrossed hz (b := e (.inr b)) (by rw [← hc]; exact id)
    exact .inr (.inr (by rw [hq]; rfl))

/-- **One step.** -/
theorem step_side {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} (hz : P872.Exact z.disk)
    (h : IsPeelEvent x z e) (hp : 0 < e.child.filling.1) {s} (hs : s ∈ z.disk.sides) :
    s ∈ e.after.disk.sides ∨ s ∈ e.child.sides ∨ Glued x z e s ∨ ∃ s', Mate x z e s s' := by
  by_cases h1 : s ∈ e.after.disk.sides
  · exact .inl h1
  by_cases h2 : s ∈ e.child.sides
  · exact .inr (.inl h2)
  refine .inr (.inr ?_)
  by_cases h3 : crossedFlag s = none
  · exact .inl ⟨h2, h1, h3, hs⟩
  refine .inr ?_
  cases hst : e.step with
  | bridge s₀ j =>
    exfalso
    have hm := h.2.2.2.2
    rw [hst] at hm
    cases hi : e.instruction with
    | face => rw [hi] at hm; exact hm.elim
    | bridge s' j' paired =>
      rw [hi] at hm
      obtain ⟨-, -, -, hB, -⟩ := hm
      split_ifs at hB
      · rcases bridge_side hz hB hs with h | h | h
        exacts [h2 h, h1 h, h3 h]
      · rcases bridge_side hz hB hs with h | h | h
        exacts [h1 h, h2 h, h3 h]
  | face side runs =>
    obtain ⟨-, hsum, -, e₀, hA, hD, hE, -⟩ := P1172.event_face h hst
    have hex : ∃ e', FacePanelIdentification x z side runs e.child e.after.disk e' := ⟨e₀, hA, hD, hE⟩
    obtain ⟨step, ins, C, Z⟩ := e
    dsimp only at hst h1 h2 hp hsum hex
    subst hst
    have hpan : facePanel x z ⟨.face side runs, ins, C, Z⟩ = ⟨(runWord side runs).length, runs.length,
        (fun i => let j := ((runWord side runs).take (i.val+1)).count true - 1
          if side = .left then j else runs.length-1-j),
        (fun i => crossedFlag (z.disk.dart (hex.choose (.inr (i,(runWord side runs)[i]))))),
        (fun i => (faceBase C.filling.2 Z.disk.filling.2 (runWord side runs) i).map
          (fun b => sideNumber (z.disk.dart (hex.choose b)))),
        (fun i => (runWord side runs)[i])⟩ := by
      unfold facePanel; exact dite_eq_left hex
    obtain ⟨⟨-, hn, hc, -⟩, hD, hE⟩ := hex.choose_spec
    set E := hex.choose
    obtain ⟨a, rfl⟩ := mem_sides.1 hs
    obtain ⟨b, rfl⟩ := E.surjective a
    rcases b with ((b | b) | b) | ⟨i, b⟩
    · exact absurd (mem_sides.2 ⟨b, hD b⟩) h2
    · exact absurd (mem_sides.2 ⟨b, hE b⟩) h1
    · obtain ⟨q, hq⟩ := P872.uncrossed hz (b := E (.inl (.inr b))) (by rw [← hc]; exact id)
      exact absurd (by rw [hq]; rfl) h3
    -- both darts of a ring triangle
    have hcr : ∀ b, ∃ t, z.disk.dart (E (.inr (i,b))) = .inl t := fun b => (hz.2.1 _).1 ((hc _).1 trivial)
    obtain ⟨t, ht⟩ := hcr b
    obtain ⟨u, hu⟩ := hcr (runWord side runs)[i]
    have htu : S03.triangleOf (ST1.representative x.1.1) t = S03.triangleOf (ST1.representative x.1.1) u := by
      by_cases hb : b = (runWord side runs)[i]
      · rw [hb] at ht
        rw [Sum.inl.inj (ht.symm.trans hu)]
      · have hb' : b = !(runWord side runs)[i] := by revert hb; cases b <;> cases (runWord side runs)[i] <;> simp
        have h4 := hz.2.2 _ ((hc (.inr (i,(runWord side runs)[i]))).1 trivial)
        have h5 : faceNext C.filling.2 Z.disk.filling.2 (runWord side runs) (.inr (i, (runWord side runs)[i])) = .inr (i, !(runWord side runs)[i]) :=
          ite_eq_left rfl
        rw [← hn, h5, ← hb', ht, hu] at h4
        rcases P84.next_cases (ST1.representative x.1.1) u with ⟨h6, -⟩ | ⟨h6, -⟩
        · rw [h6] at h4
          rw [Sum.inl.inj h4]; exact P872.triangle_seam _
        · rw [h6] at h4; cases h4
    obtain ⟨i', hi', hbet⟩ := nearest (runWord side runs) (inner_letter side (by omega)) i
    obtain ⟨d, hd⟩ := P160.boundary_exists hp C.filling.2 ((C.filling.1 - (((runWord side runs).take i'.val).filter
      (fun b => b == (runWord side runs)[i'])).length) % C.filling.1)
    have hbase : faceBase C.filling.2 Z.disk.filling.2 (runWord side runs) i' = some (.inl (.inl (.inl d))) := by
      unfold faceBase
      dsimp only
      rw [ite_eq_right (by rw [hi']; simp), hd]
      rfl
    refine ⟨C.dart d, ?_⟩
    unfold Mate
    rw [hpan]
    refine ⟨side_mem C d, i, i', t, u, ht, ?_, htu, hi', ?_, hbet⟩
    · dsimp only; rw [hu]; rfl
    · dsimp only; rw [hbase, Option.map_some, ← hD]

end CriticalFK.P2141
#print axioms CriticalFK.P2141.step_side
