import CriticalFK.P2141Step
import CriticalFK.P1374Touch
import CriticalFK.P1732Geo

/-! P2142: a side of the ring of a step is near the rim side of the child which the table gives it (`Mate`); a side which the step glues lies on the
active edge (`Glued`); every other side which the step takes off lies in the child or in what the step exposes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2142
open I01 S03 S08 S48 P490 P872 ST1 P2046

variable {k : ℕ} {x : FiniteSample k}

/-- The side lies in the triangle T. -/
theorem side_tri {n : ℕ+} (M : ST1.Decorated n) {s : TutteSide M} {v : ST1.Flag n}
    (h : s = .inr (triangleOf M v) ∨ ∃ t, s = .inl t ∧ triangleOf M t = triangleOf M v) {y} (hy : y ∈ tutteSideTrace M s) :
    ∃ t p, triangleOf M t = triangleOf M v ∧ y = flagInclusion M.1.val t p := by
  rcases h with rfl | ⟨t, rfl, ht⟩
  · rcases hy with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact ⟨_, r, triangle_flag _, rfl⟩
    · exact ⟨_, r, (triangle_seam _).trans (triangle_flag _), rfl⟩
  · obtain ⟨r, -, rfl⟩ := hy
    exact ⟨t, r, ht, rfl⟩

theorem tri_near {n : ℕ+} (M : ST1.Decorated n) {f : FlagSphere M.1.val → ST3.Sphere} {η : ℝ}
    (hf : ∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η) {t u : ST1.Flag n} {p q} (h : triangleOf M t = triangleOf M u) :
    dist (f (flagInclusion _ t p)) (f (flagInclusion _ u q)) < 3 * η := by
  obtain ⟨r, r', hr⟩ := P660.touch_of_triangle M h
  have g1 := hf t p r
  have g2 := hf u r' q
  rw [← hr] at g2
  have := dist_triangle (f (flagInclusion _ t p)) (f (flagInclusion _ t r)) (f (flagInclusion _ u q))
  have := dist_nonneg.trans_lt g1
  linarith

/-- Two sides of one triangle. -/
theorem sides_near {n : ℕ+} (M : ST1.Decorated n) {f : FlagSphere M.1.val → ST3.Sphere} {η : ℝ}
    (hf : ∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η) {s s' : TutteSide M} {v : ST1.Flag n}
    (h : s = .inr (triangleOf M v) ∨ ∃ t, s = .inl t ∧ triangleOf M t = triangleOf M v)
    (h' : s' = .inr (triangleOf M v) ∨ ∃ t, s' = .inl t ∧ triangleOf M t = triangleOf M v) {y y'} (hy : y ∈ tutteSideTrace M s)
    (hy' : y' ∈ tutteSideTrace M s') : dist (f y) (f y') < 3 * η := by
  obtain ⟨t, p, h1, rfl⟩ := side_tri M h hy
  obtain ⟨t', p', h2, rfl⟩ := side_tri M h' hy'
  exact tri_near M hf (h1.trans h2.symm)

variable {z : PeelState (representative x.1.1)} {e : PeelEvent (representative x.1.1)}

theorem mate_near (hz : Exact z.disk) (ht : Turn z.disk.filling (fun a => sideOrigin _ (z.disk.dart a)))
    {f : FlagSphere (representative x.1.1).1.val → ST3.Sphere} {η : ℝ}
    (hf : ∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η) {s s'} (h : Mate x z e s s') {y y'}
    (hy : y ∈ tutteSideTrace _ s) (hy' : y' ∈ tutteSideTrace _ s') : dist (f y) (f y') < 6 * η := by
  obtain ⟨-, i, i', t, u, rfl, hu, htu, hi', hl, hrun⟩ := h
  cases hst : e.step with
  | bridge s₀ j =>
    exfalso
    have : (facePanel x z e).length = 0 := by unfold facePanel; rw [hst]; rfl
    have hi := i.isLt
    omega
  | face side runs =>
    by_cases hex : ∃ E, FacePanelIdentification x z side runs e.child e.after.disk E
    swap
    · exfalso
      have : (facePanel x z e).length = 0 := by
        have h0 : facePanel x z e = emptyPanel _ := by unfold facePanel; rw [hst]; exact dite_eq_right hex
        rw [h0]; rfl
      have hi := i.isLt
      omega
    obtain ⟨step, ins, C, Z⟩ := e
    dsimp only at hst hex
    subst hst
    have hpan : facePanel x z ⟨.face side runs, ins, C, Z⟩ = ⟨(I01.runWord side runs).length, runs.length,
        (fun i => let j := ((I01.runWord side runs).take (i.val+1)).count true - 1
          if side = .left then j else runs.length-1-j),
        (fun i => crossedFlag (z.disk.dart (hex.choose (.inr (i,(I01.runWord side runs)[i]))))),
        (fun i => (I01.faceBase C.filling.2 Z.disk.filling.2 (I01.runWord side runs) i).map
          (fun b => sideNumber (z.disk.dart (hex.choose b)))),
        (fun i => (I01.runWord side runs)[i])⟩ := by
      unfold facePanel; exact dite_eq_left hex
    have hsp := hex.choose_spec
    obtain ⟨E, hEd⟩ : ∃ E, E = hex.choose := ⟨_, rfl⟩
    rw [← hEd] at hpan hsp
    obtain ⟨⟨h1, h2, h3, h4⟩, hD, hE⟩ := hsp
    revert i i' hu hi' hl hrun
    rw [hpan]
    dsimp only
    intro i i' hu hi' hl hrun
    have hA : ActiveModel z (faceFlip C.filling.2 Z.disk.filling.2) (I01.faceNext C.filling.2 Z.disk.filling.2 (I01.runWord side runs))
        (faceCrossed C.filling.2 Z.disk.filling.2) (.inl (.inr false)) E := ⟨h1, h2, h3, h4⟩
    have hv := P1374.model_turn hA ht
    let V : Fin (I01.runWord side runs).length → _ := fun i => sideOrigin (representative x.1.1) (z.disk.dart (E (.inr (i,false))))
    have hprev : ∀ i : Fin (I01.runWord side runs).length, cyclicPrev (cyclicNext i) = i := by
      intro i
      have := i.isLt
      apply Fin.ext
      simp only [cyclicPrev, cyclicNext]
      rcases Nat.lt_or_ge (i.val + 1) (I01.runWord side runs).length with h | h
      · rw [Nat.mod_eq_of_lt h, show i.val + 1 + (I01.runWord side runs).length - 1 = i.val + (I01.runWord side runs).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt this]
      · have e1 : i.val + 1 = (I01.runWord side runs).length := by omega
        rw [e1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    have step : ∀ i : Fin (I01.runWord side runs).length, V (cyclicNext i) =
        sideOrigin _ (z.disk.dart (E (I01.faceNext C.filling.2 Z.disk.filling.2 (I01.runWord side runs) (.inr (i, true))))) := by
      intro i
      have := hv (.inr (cyclicNext i, false))
      simp only [faceFlip, hprev] at this
      exact this.symm
    have outer : ∀ i : Fin (I01.runWord side runs).length, (I01.runWord side runs)[i] = true → V (cyclicNext i) = V i := fun i hi => by
      rw [step i, next_ring, ite_eq_left hi.symm]; rfl
    -- the darts of one letter lie in one triangle
    have dart : ∀ i b, ∃ v, z.disk.dart (E (.inr (i,b))) = .inl v := fun i b => (hz.2.1 _).1 ((h3 (.inr (i,b))).1 trivial)
    have turn : ∀ i b, z.disk.dart (E (I01.faceNext C.filling.2 Z.disk.filling.2 (I01.runWord side runs) (.inr (i,b)))) =
        tutteNext _ (z.disk.dart (E (.inr (i,b)))) := fun i b => by
      rw [h2]; exact hz.2.2 _ ((h3 (.inr (i,b))).1 trivial)
    have next_tri : ∀ {v : ST1.Flag (ST4.size k)} {q}, q = tutteNext (representative x.1.1) (.inl v) →
        q = .inr (triangleOf (representative x.1.1) v) ∨ ∃ t, q = .inl t ∧ triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) v := fun {v q} hq => by
      rcases P84.next_cases (representative x.1.1) v with ⟨g, -⟩ | ⟨g, -⟩
      · exact .inr ⟨_, hq.trans g, triangle_seam _⟩
      · exact .inl (hq.trans g)
    have one : ∀ i, ∃ v, z.disk.dart (E (.inr (i,(I01.runWord side runs)[i]))) = .inl v ∧ ∀ b, z.disk.dart (E (.inr (i,b))) = .inr (triangleOf (representative x.1.1) v) ∨
        ∃ t, z.disk.dart (E (.inr (i,b))) = .inl t ∧ triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) v := fun i => by
      obtain ⟨v, hv⟩ := dart i (I01.runWord side runs)[i]
      refine ⟨v, hv, fun b => ?_⟩
      by_cases hb : b = (I01.runWord side runs)[i]
      · rw [hb]; exact .inr ⟨v, hv, rfl⟩
      · have hb' : b = !(I01.runWord side runs)[i] := by revert hb; cases b <;> cases (I01.runWord side runs)[i] <;> simp
        refine next_tri ?_
        rw [← hv, ← turn, next_ring, ite_eq_left rfl, hb']
    -- the base of the inner letter
    obtain ⟨b, hb, hbs⟩ := Option.map_eq_some_iff.1 hl
    have hs' : s' = z.disk.dart (E b) := (P656.sideNumber_injective hbs).symm
    have hinner : z.disk.dart (E (I01.faceNext C.filling.2 Z.disk.filling.2 (I01.runWord side runs) (.inr (i',true)))) = s' := by
      rw [next_ring, ite_eq_right (by rw [hi']; simp), hb, hs']; rfl
    obtain ⟨u', hu', all'⟩ := one i'
    have hstri : s' = .inr (triangleOf (representative x.1.1) u') ∨ ∃ t, s' = .inl t ∧ triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u' := by
      rcases all' true with g | ⟨t', g, g'⟩
      · obtain ⟨v, hv⟩ := dart i' true
        rw [hv] at g; cases g
      · rw [← g']
        exact next_tri (by rw [← hinner, turn, g])
    obtain ⟨u₀, hu₀, all⟩ := one i
    have huu : u₀ = u := by
      rw [hu₀] at hu; exact Option.some.inj hu
    subst huu
    have d1 : dist (f y) (f (V i)) < 3 * η := sides_near _ hf (.inr ⟨t, rfl, htu⟩) (all false) hy (P506.sideOrigin_mem_trace _ _)
    rcases Nat.lt_or_ge i'.val i.val with hlt | hge
    · -- letters after the inner one
      have hchain : ∀ m : ℕ, ∀ hm : i'.val + 1 + m ≤ i.val, V ⟨i'.val + 1 + m, by omega⟩ = V (cyclicNext i') := by
        intro m
        induction m with
        | zero =>
          intro hm
          congr 1
          apply Fin.ext
          simp only [cyclicNext, Nat.add_zero]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        | succ m ih =>
          intro hm
          rw [← ih (by omega), ← outer ⟨i'.val + 1 + m, by omega⟩ (hrun ⟨i'.val + 1 + m, by omega⟩ (.inr ⟨by simp only [Fin.lt_def]; omega, by simp only [Fin.le_def]; omega⟩))]
          congr 1
          apply Fin.ext
          simp only [cyclicNext]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hV : V i = sideOrigin _ s' := by
        have := hchain (i.val - i'.val - 1) (by omega)
        rw [step i', hinner] at this
        rw [← this]; congr 1; apply Fin.ext; dsimp only; omega
      have d2 : dist (f (V i)) (f y') < 3 * η := by
        rw [hV]; exact sides_near _ hf hstri hstri (P506.sideOrigin_mem_trace _ _) hy'
      linarith [dist_triangle (f y) (f (V i)) (f y')]
    · have hchain : ∀ m : ℕ, ∀ hm : i.val + m ≤ i'.val, V ⟨i.val + m, by omega⟩ = V i := by
        intro m
        induction m with
        | zero => intro hm; rfl
        | succ m ih =>
          intro hm
          rw [← ih (by omega), ← outer ⟨i.val + m, by omega⟩ (hrun ⟨i.val + m, by omega⟩ (.inl ⟨by simp only [Fin.le_def]; omega, by simp only [Fin.lt_def]; omega⟩))]
          congr 1
          apply Fin.ext
          simp only [cyclicNext]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hV : V i = V i' := by
        rw [← hchain (i'.val - i.val) (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
      have d2 : dist (f (V i)) (f y') < 3 * η := by
        rw [hV]; exact sides_near _ hf (all' false) hstri (P506.sideOrigin_mem_trace _ _) hy'
      linarith [dist_triangle (f y) (f (V i)) (f y')]

/-- A side which the step glues lies on the active edge. -/
theorem glued_sub (hz : Exact z.disk) (h : IsPeelEvent x z e) {s} (hg : Glued x z e s) : tutteSideTrace _ s ⊆ activeEdgeTrace z := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  obtain ⟨a, rfl⟩ := P2141.mem_sides.1 h4
  -- both halves of the root edge
  have two : ∀ {α : Type} {flip next : α → α} {crossed : α → Prop} {r r' : α} {E : α ≃ DiskDart z.disk.filling.2}, ActiveModel z flip next crossed r E →
      flip r = r' → ¬ crossed r → tutteSideTrace _ (z.disk.dart (E r)) ⊆ activeEdgeTrace z ∧ tutteSideTrace _ (z.disk.dart (E r')) ⊆ activeEdgeTrace z := by
    intro α flip next crossed r r' E hA hr hc
    have h0 := active_trace hA.2.2.2
    refine ⟨h0, ?_⟩
    obtain ⟨q, hq⟩ := uncrossed hz (b := E r) fun h => hc ((hA.2.2.1 _).2 h)
    rw [← hr, hA.1, hz.1, hq, base_flip, ← hq]; exact h0
  cases hst : e.step with
  | bridge s₀ j =>
    have hm := h.2.2.2.2
    rw [hst] at hm
    cases hi : e.instruction with
    | face => rw [hi] at hm; exact hm.elim
    | bridge s' j' paired =>
      rw [hi] at hm
      obtain ⟨-, -, -, hB, -⟩ := hm
      have key : ∀ {A B : EmbeddedDisk (representative x.1.1)}, EmbeddedBridge z A B → z.disk.dart a ∉ A.sides → z.disk.dart a ∉ B.sides →
          tutteSideTrace _ (z.disk.dart a) ⊆ activeEdgeTrace z := by
        rintro A B ⟨E, hA, hD, hE, -⟩ g1 g2
        obtain ⟨b, rfl⟩ := E.surjective a
        rcases b with (b | b) | b
        · exact absurd (P2141.mem_sides.2 ⟨b, hD b⟩) g1
        · exact absurd (P2141.mem_sides.2 ⟨b, hE b⟩) g2
        · obtain ⟨t1, t2⟩ := two (r' := .inr true) hA rfl id
          cases b
          exacts [t1, t2]
      split_ifs at hB
      · exact key hB h1 h2
      · exact key hB h2 h1
  | face side runs =>
    obtain ⟨-, -, -, E, hA, hD, hE, -⟩ := P1172.event_face h hst
    obtain ⟨b, rfl⟩ := E.surjective a
    rcases b with ((b | b) | b) | b
    · exact absurd (P2141.mem_sides.2 ⟨b, hD b⟩) h1
    · exact absurd (P2141.mem_sides.2 ⟨b, hE b⟩) h2
    · obtain ⟨t1, t2⟩ := two (r' := .inl (.inr true)) hA rfl id
      cases b
      exacts [t1, t2]
    · obtain ⟨t, ht⟩ := (hz.2.1 (E (.inr b))).1 ((hA.2.2.1 _).1 trivial)
      rw [ht] at h3; cases h3

theorem side_cell {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {s} (h : s ∈ D.sides) : tutteSideTrace M s ⊆ D.cell := by
  obtain ⟨a, rfl⟩ := P2141.mem_sides.1 h
  exact fun y hy => mem_edge a hy

/-- A side which is gone after the step. -/
theorem gone_sub (hz : Exact z.disk) (h : IsPeelEvent x z e) {s} (hs : s ∈ z.disk.sides) (hs' : s ∉ e.after.disk.sides) :
    tutteSideTrace _ s ⊆ e.child.cell ∪ exposedOperation x z e := by
  by_cases h1 : s ∈ e.child.sides
  · exact (side_cell h1).trans subset_union_left
  by_cases h2 : crossedFlag s = none
  · exact ((glued_sub hz h ⟨h1, hs', h2, hs⟩).trans P1312.active_exposed).trans subset_union_right
  refine Subset.trans ?_ subset_union_right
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
      · rcases P2141.bridge_side hz hB hs with h | h | h
        exacts [h1 h, hs' h, h2 h]
      · rcases P2141.bridge_side hz hB hs with h | h | h
        exacts [hs' h, h1 h, h2 h]
  | face side runs =>
    have hpos : 0 < runs.length := (P1172.event_face h hst).1
    obtain ⟨E, ⟨hA, hD, hE⟩, ho, hm⟩ := P1351.panel_face hst h
    obtain ⟨a, rfl⟩ := P2141.mem_sides.1 hs
    obtain ⟨b, rfl⟩ := E.surjective a
    rcases b with ((b | b) | b) | ⟨i, b⟩
    · exact absurd (P2141.mem_sides.2 ⟨b, hD b⟩) h1
    · exact absurd (P2141.mem_sides.2 ⟨b, hE b⟩) hs'
    · obtain ⟨q, hq⟩ := uncrossed hz (b := E (.inl (.inr b))) (by rw [← hA.2.2.1]; exact id)
      exact absurd (by rw [hq]; rfl) h2
    have dart : ∀ b, ∃ v, z.disk.dart (E (.inr (i,b))) = .inl v := fun b => (hz.2.1 _).1 ((hA.2.2.1 (.inr (i,b))).1 trivial)
    obtain ⟨t, ht⟩ := dart b
    obtain ⟨u, hu⟩ := dart (I01.runWord side runs)[i]
    have htu : triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u := by
      by_cases hb : b = (I01.runWord side runs)[i]
      · rw [hb] at ht
        rw [Sum.inl.inj (ht.symm.trans hu)]
      · have hb' : b = !(I01.runWord side runs)[i] := by revert hb; cases b <;> cases (I01.runWord side runs)[i] <;> simp
        have h4 := hz.2.2 _ ((hA.2.2.1 (.inr (i,(I01.runWord side runs)[i]))).1 trivial)
        rw [← hA.2.1, next_ring, ite_eq_left rfl, ← hb', ht, hu] at h4
        rcases P84.next_cases (representative x.1.1) u with ⟨h6, -⟩ | ⟨h6, -⟩
        · rw [h6] at h4
          rw [Sum.inl.inj h4]; exact triangle_seam _
        · rw [h6] at h4; cases h4
    intro y hy
    rw [ht] at hy
    obtain ⟨r, -, rfl⟩ := hy
    simp only [exposedOperation, hst]
    exact .inl (mem_iUnion₂.2 ⟨t, (hm _ _ t).2 ⟨i, Nat.zero_le _, by rw [ho]; exact P1732.base_lt hpos i, u, hu, htu⟩, r, rfl⟩)

end CriticalFK.P2142
#print axioms CriticalFK.P2142.mate_near
#print axioms CriticalFK.P2142.gone_sub
