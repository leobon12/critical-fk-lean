import CriticalFK.P1374Fair
import CriticalFK.P1352
import CriticalFK.P1284Transfer
import CriticalFK.P1312Trace
import CriticalFK.P1175Metric

/-! P1374: what a step exposes lies in the disk before the step and near its child. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1374
open I01 S03 S08 S48 P490 P872 ST1

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}

theorem exposed_sub (hz : Exact z.disk) (ha : IsPeelEvent x z a) : exposedOperation x z a ⊆ z.disk.cell := by
  have h1 : activeEdgeTrace z ⊆ z.disk.cell := by
    intro y hy
    obtain ⟨b, -, hy⟩ := mem_iUnion₂.1 hy
    exact mem_edge b hy
  cases hs : a.step with
  | bridge s j => simpa only [exposedOperation, hs] using h1
  | face s runs =>
    simp only [exposedOperation, hs]
    refine union_subset ?_ h1
    intro y hy
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨e, he, -, hm⟩ := P1351.panel_face hs ha
    obtain ⟨i, -, -, u, hu, htu⟩ := (hm _ _ t).1 ht
    exact mem_flags hu ((hz.2.1 _).2 ⟨u, hu⟩) htu hy

/-- The child and the survivor lie in the disk. -/
theorem event_cells (hz : Exact z.disk) (ha : IsPeelEvent x z a) :
    a.child.cell ⊆ z.disk.cell ∧ a.after.disk.cell ⊆ z.disk.cell := by
  obtain ⟨⟨f, hf, hf'⟩, g, hg, hg'⟩ := P659.event_sub ha
  refine ⟨P1284.cell_of_sub f hf hf' fun h0 => ?_, P1284.cell_of_sub g hg hg' fun h0 => ?_⟩
  · exact exposed_sub hz ha (P1352.Gap3_of _ _ _ _ hz ha h0 (Or.inr ⟨h0, rfl⟩))
  · have := P656.valid_perimeter ha.2.1
    rw [h0] at this
    simp [SideLengths.perimeter] at this

theorem active_mem {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart z.disk.filling.2} (hv : z.Valid) (h : ActiveModel z flip next crossed root e) {y}
    (hy : y ∈ activeEdgeTrace z) : y ∈ tutteSideTrace _ (z.disk.dart (e root)) := by
  obtain ⟨b, hb, hy⟩ := mem_iUnion₂.1 hy
  rw [← h.2.2.2] at hb
  rwa [hv.1 (P656.sideNumber_injective hb)] at hy

theorem model_turn {α β : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart z.disk.filling.2} (h : ActiveModel z flip next crossed root e)
    {s : DiskDart z.disk.filling.2 → β} (hs : Turn z.disk.filling s) (b : α) :
    s (e (next (flip b))) = s (e b) := by
  rw [h.2.1, h.1]; exact hs _

/-- In a ring the vertex between two letters on the side of the child lies on the child. -/
theorem ring_vertex {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (representative x.1.1)} {e}
    (h : FacePanelIdentification x z s runs D E e) (hp : 0 < D.filling.1) (ht : Turn z.disk.filling (fun a => sideOrigin _ (z.disk.dart a)))
    {j : Fin (I01.runWord s runs).length} (hj : (I01.runWord s runs)[j] = false) (i : Fin (I01.runWord s runs).length) :
    sideOrigin _ (z.disk.dart (e (.inr (i, false)))) ∈ D.cell := by
  obtain ⟨h1, hD, -⟩ := h
  have hv := model_turn h1 ht
  have hN : 0 < (I01.runWord s runs).length := j.pos
  have hprev : ∀ i : Fin (I01.runWord s runs).length, cyclicPrev (cyclicNext i) = i := by
    intro i
    have := i.isLt
    apply Fin.ext
    simp only [cyclicPrev, cyclicNext]
    rcases Nat.lt_or_ge (i.val + 1) (I01.runWord s runs).length with h | h
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + (I01.runWord s runs).length - 1 = i.val + (I01.runWord s runs).length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt this]
    · have e1 : i.val + 1 = (I01.runWord s runs).length := by omega
      rw [e1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have step : ∀ i : Fin (I01.runWord s runs).length, sideOrigin _ (z.disk.dart (e (.inr (cyclicNext i, false)))) =
      sideOrigin _ (z.disk.dart (e (faceNext D.filling.2 E.filling.2 (I01.runWord s runs) (.inr (i, true))))) := by
    intro i
    have := hv (.inr (cyclicNext i, false))
    simp only [faceFlip, hprev] at this
    exact this.symm
  have hnext : ∀ i : Fin (I01.runWord s runs).length, (I01.runWord s runs)[i] = false ∨
      sideOrigin _ (z.disk.dart (e (.inr (i, false)))) ∈ D.cell →
      sideOrigin _ (z.disk.dart (e (.inr (cyclicNext i, false)))) ∈ D.cell := by
    intro i hi
    rw [step i, next_ring]
    cases hw : (I01.runWord s runs)[i] with
    | true =>
      rw [ite_eq_left rfl]
      rcases hi with hi | hi
      · rw [hw] at hi; cases hi
      · exact hi
    | false =>
      rw [ite_eq_right (by simp)]
      cases hb : faceBase D.filling.2 E.filling.2 (I01.runWord s runs) i with
      | none =>
        exfalso
        rw [ring_base_false hw] at hb
        obtain ⟨d, hd⟩ := bd_exists D.filling.2 hp ((D.filling.1 - ct (I01.runWord s runs) false i.val) % D.filling.1)
        rw [hd] at hb; cases hb
      | some b =>
        rcases base_cases i b hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, d, hd, rfl⟩
        · rw [hw] at h; cases h
        · rw [hw] at h; cases h
        · simp only [Option.getD_some]
          rw [← hD d]
          exact P1284.origin_mem_cell D d
  have all : ∀ m : ℕ, sideOrigin _ (z.disk.dart (e (.inr (⟨(j.val + 1 + m) % (I01.runWord s runs).length, Nat.mod_lt _ hN⟩, false)))) ∈ D.cell := by
    intro m
    induction m with
    | zero => exact hnext j (Or.inl hj)
    | succ m ih =>
      have := hnext _ (Or.inr ih)
      have e1 : cyclicNext (⟨(j.val + 1 + m) % (I01.runWord s runs).length, Nat.mod_lt _ hN⟩ : Fin (I01.runWord s runs).length) =
          ⟨(j.val + 1 + (m + 1)) % (I01.runWord s runs).length, Nat.mod_lt _ hN⟩ := by
        apply Fin.ext
        simp only [cyclicNext, Nat.mod_add_mod]
        rfl
      rwa [e1] at this
  have := all (i.val + ((I01.runWord s runs).length - 1 - j.val))
  have hi := i.isLt
  have hjl := j.isLt
  have e2 : (j.val + 1 + (i.val + ((I01.runWord s runs).length - 1 - j.val))) % (I01.runWord s runs).length = i.val := by
    rw [show j.val + 1 + (i.val + ((I01.runWord s runs).length - 1 - j.val)) = i.val + (I01.runWord s runs).length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simpa only [e2] using this

/-- **What a step exposes is near its child.** The factor counts flags. -/
theorem exposed_near (hz : Exact z.disk) (hF : Fair z.disk) (ha : IsPeelEvent x z a) (hp : 0 < a.child.filling.1)
    {f : FlagSphere (representative x.1.1).1.val → ST3.Sphere} {η : ℝ}
    (hf : ∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η)
    {y} (hy : y ∈ exposedOperation x z a) : ∃ p ∈ a.child.cell, dist (f y) (f p) < 3 * η := by
  have near : ∀ {t u p q}, triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u →
      dist (f (flagInclusion _ t p)) (f (flagInclusion _ u q)) < 3 * η := by
    intro t u p q h
    obtain ⟨r, r', hr⟩ := P660.touch_of_triangle (representative x.1.1) h
    have g1 := hf t p r
    have g2 := hf u r' q
    rw [← hr] at g2
    have := dist_triangle (f (flagInclusion _ t p)) (f (flagInclusion _ t r)) (f (flagInclusion _ u q))
    have := dist_nonneg.trans_lt g1
    linarith
  have hE := ha
  obtain ⟨hv, -, -, -, hm⟩ := ha
  cases hs : a.step with
  | bridge s j =>
    cases hi : a.instruction with
    | face => rw [hs, hi] at hm; exact hm.elim
    | bridge s' j' q =>
      rw [hs, hi] at hm
      obtain ⟨-, -, -, hm, -⟩ := hm
      simp only [exposedOperation, hs] at hy
      -- the two ends of the active edge
      have trace : ∀ {A B : EmbeddedDisk (representative x.1.1)}, EmbeddedBridge z A B →
          (0 < A.filling.1 → ∃ p ∈ A.cell, dist (f y) (f p) < 3 * η) ∧
          (0 < B.filling.1 → ∃ p ∈ B.cell, dist (f y) (f p) < 3 * η) := by
        rintro A B ⟨e, he, hA, hB, -⟩
        have hy' := active_mem hv he hy
        obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inr false)) fun h => (he.2.2.1 _).mpr h
        have ht : z.disk.dart (e (.inr true)) = tutteFlip _ (z.disk.dart (e (.inr false))) := by
          rw [← hz.1, ← he.1]; rfl
        have hsame : tutteSideTrace _ (z.disk.dart (e (.inr true))) = tutteSideTrace _ (z.disk.dart (e (.inr false))) := by
          rw [ht, hq, base_flip]
        have close : ∀ p ∈ tutteSideTrace _ (z.disk.dart (e (.inr false))), dist (f y) (f p) < 3 * η := by
          intro p hp
          obtain ⟨v, hv'⟩ := P660.exists_attached (representative x.1.1) (z.disk.dart (e (.inr false)))
          obtain ⟨u, q1, rfl, r, r', hr⟩ := P660.trace_touch _ hv' hy'
          obtain ⟨u', q2, rfl, s, s', hs⟩ := P660.trace_touch _ hv' hp
          have g1 := hf u q1 r
          have g2 := hf v r' s'
          have g3 := hf u' s q2
          rw [← hr, ← hs] at g2
          have := dist_triangle4 (f (flagInclusion _ u q1)) (f (flagInclusion _ u r)) (f (flagInclusion _ u' s))
            (f (flagInclusion _ u' q2))
          linarith
        constructor
        · intro h0
          obtain ⟨d, hd⟩ := bd_exists A.filling.2 h0 0
          have h1 := model_turn he hF.turn (.inr true)
          have h2 : bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 (.inr true)) = .inl (.inl d) :=
            next_false hd
          simp only [h2, ← hA d] at h1
          refine ⟨_, P1284.origin_mem_cell A d, close _ ?_⟩
          rw [h1, ← hsame]
          exact P506.sideOrigin_mem_trace _ _
        · intro h0
          obtain ⟨d, hd⟩ := bd_exists B.filling.2 h0 0
          have h1 := model_turn he hF.turn (.inr false)
          have h2 : bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 (.inr false)) = .inl (.inr d) :=
            next_true hd
          simp only [h2, ← hB d] at h1
          refine ⟨_, P1284.origin_mem_cell B d, close _ ?_⟩
          rw [h1]
          exact P506.sideOrigin_mem_trace _ _
      split_ifs at hm
      · exact (trace hm).1 hp
      · exact (trace hm).2 hp
  | face s runs =>
    have hE' := hE
    cases hi : a.instruction with
    | bridge => rw [hs, hi] at hm; exact hm.elim
    | face s' d r c =>
      rw [hs, hi] at hm
      obtain ⟨-, -, ⟨hpos, hsum, -⟩, -⟩ := hm
      obtain ⟨e, he, -, hm'⟩ := P1351.panel_face hs hE
      obtain ⟨j, hj⟩ : ∃ j : Fin (I01.runWord s runs).length, (I01.runWord s runs)[j] = false := by
        obtain ⟨j, hj, -⟩ := ct_surj (w := I01.runWord s runs) (b := false) (c := 0) (by rw [run_false]; omega)
        exact ⟨j, hj⟩
      have ring : ∀ (i : Fin (I01.runWord s runs).length) (u t : Flag (ST4.size k)),
          z.disk.dart (e (.inr (i, (I01.runWord s runs)[i]))) = .inl u →
          triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u →
          y ∈ range (flagInclusion (representative x.1.1).1.val t) → ∃ p ∈ a.child.cell, dist (f y) (f p) < 3 * η := by
        rintro i u t hu ht ⟨p, rfl⟩
        refine ⟨_, ring_vertex he hp hF.turn hj i, ?_⟩
        obtain ⟨u', hu', ht'⟩ : ∃ u', z.disk.dart (e (.inr (i, false))) = .inl u' ∧
            triangleOf (representative x.1.1) u = triangleOf (representative x.1.1) u' := by
          cases hw : (I01.runWord s runs)[i] with
          | false => rw [hw] at hu; exact ⟨u, hu, rfl⟩
          | true =>
            rw [hw] at hu
            have h1 := hz.2.2 (e (.inr (i, true))) ((he.1.2.2.1 _).1 trivial)
            rw [← he.1.2.1, next_ring, ite_eq_left hw.symm, hu] at h1
            simp only [tutteNext] at h1
            obtain ⟨v, hv⟩ := (hz.2.1 (e (.inr (i, false)))).1 ((he.1.2.2.1 _).1 trivial)
            refine ⟨v, hv, ?_⟩
            rw [Bool.not_true, hv] at h1
            split_ifs at h1
            rw [Sum.inl.inj h1, triangle_seam]
        rw [hu']
        exact near (ht.trans ht')
      simp only [exposedOperation, hs] at hy
      rcases hy with hy | hy
      · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
        obtain ⟨i, -, -, u, hu, htu⟩ := (hm' _ _ t).1 ht
        exact ring i u t hu htu hy
      · have hy' := active_mem hv he.1 hy
        obtain ⟨w, hw⟩ := P1312.word_first (s := s) hpos
        have hl : 0 < (I01.runWord s runs).length := j.pos
        obtain ⟨u, hu, hall⟩ := P1312.letter_base hz he (P1312.first_base (D := a.child.filling.2) (E := a.after.disk.filling.2) ⟨w, hw⟩ (i := ⟨0, hl⟩) rfl)
        obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inl (.inr true))) fun h => (he.1.2.2.1 _).mpr h
        have h1 : z.disk.dart (e (.inl (.inr false))) = tutteFlip _ (z.disk.dart (e (.inl (.inr true)))) := by
          rw [← hz.1, ← he.1.1]; rfl
        rw [h1, hq, base_flip, ← hq] at hy'
        obtain ⟨t, ht, hy⟩ := hall y hy'
        exact ring _ u t hu ht hy

end CriticalFK.P1374
#print axioms CriticalFK.P1374.exposed_near
#print axioms CriticalFK.P1374.event_cells
