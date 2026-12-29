import CriticalFK.P1730Strand
import CriticalFK.P1730Count
import CriticalFK.P1702Pieces

/-! P1730: the loop around the child of a face step is the ring of this step, run through in the order of the ring word. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1730
open I01 S03 ST1 P1480

section one
variable {k : ℕ} {x : FiniteSample k}

/-- The strip of a face step, read through the panel; the loop at the outer flag of the child runs through it. -/
theorem face_strip {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)} (hz : P872.Exact z.disk)
    (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs) (hp : 0 < a.child.filling.1) :
    ∃ φ, P1311.Strand (representative x.1.1) (runWord s runs).length (fun i => (runWord s runs)[i]) φ ∧
      (∀ i t, triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) (φ i) → ∀ p,
        flagInclusion (representative x.1.1).1.val t p ∈
          (facePanel x z a).slice (P1351.baseAt s runs i) (P1351.baseAt s runs i + 1)) ∧
      ∃ m, (interfaceGraph (representative x.1.1).1.val (representative x.1.1).2).connectedComponentMk a.child.outerFlag =
        (interfaceGraph (representative x.1.1).1.val (representative x.1.1).2).connectedComponentMk (φ m) := by
  obtain ⟨-, -, -, e, he, hD, -⟩ := P1172.event_face ha hs
  obtain ⟨hf, hn, hc, h4⟩ := id he
  obtain ⟨m, h1, hfb, -⟩ := slot_letter ha hs hp hp
  obtain ⟨φ, hφ, hφ'⟩ := P1311.strand_of (M := representative x.1.1) (w := fun i : Fin (runWord s runs).length => (runWord s runs)[i])
    (f := fun y => z.disk.dart (e (.inr y))) (fun a b h => Sum.inr_injective (e.injective (ha.1.1 h)))
    (fun i b => (hz.2.1 _).1 ((hc (.inr (i, b))).1 trivial))
    (fun i => by rw [← hz.1, ← hf]; rfl)
    (fun i => by
      rw [← hz.2.2 _ ((hc (.inr (i, (runWord s runs)[i]))).1 trivial), ← hn]
      have : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := ite_eq_left rfl
      rw [this])
  refine ⟨φ, hφ, fun i t ht p => ?_, m, ?_⟩
  · obtain ⟨e', he', -, hm⟩ := P1351.panel_face hs ha
    obtain ⟨T, r, hT⟩ := P656.valid_rooted ha.1
    have hring := P1351.ring_unique rfl rfl _ (hT.join ha.1.1 he'.1) (hT.join ha.1.1 he) (i, (runWord s runs)[i])
    simp only [Equiv.trans_apply] at hring
    have hee : e' (.inr (i, (runWord s runs)[i])) = e (.inr (i, (runWord s runs)[i])) := r.symm.injective hring
    obtain ⟨u, hu⟩ := (hz.2.1 _).1 ((hc (.inr (i, (runWord s runs)[i]))).1 trivial)
    refine mem_iUnion₂.2 ⟨t, (hm _ _ t).2 ⟨i, le_rfl, Nat.lt_succ_self _, u, by rw [hee]; exact hu, ht.trans ?_⟩, p, rfl⟩
    -- the two flags of a letter lie in one triangle
    cases hw : (runWord s runs)[i]
    · rw [hw] at hu
      have n2 := hz.2.2 _ ((hc (.inr (i, false))).1 trivial)
      have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, false)) = .inr (i, true) := by
        refine (ite_eq_left hw.symm).trans ?_; rfl
      rw [← hn, m2, hu, hφ' i] at n2
      rcases P84.next_cases (representative x.1.1) u with ⟨h5, -⟩ | ⟨h5, -⟩
      · rw [h5] at n2; rw [Sum.inl.inj n2, P70.triangleOf_seam]
      · rw [h5] at n2; cases n2
    · rw [hw] at hu
      rw [Sum.inl.inj ((hφ' i).symm.trans hu)]
  · have hsl := P656.slotDart_spec a.child hp 0
    set d := P656.slotDart a.child hp 0
    have hub : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl d)))) := by
      rw [← hc]; exact P490.Slot.uncrossed ⟨_, hsl⟩
    obtain ⟨q, hq⟩ := P872.uncrossed hz hub
    have ho : a.child.outerFlag = triangleFlag _ q := by
      unfold EmbeddedDisk.outerFlag
      rw [hsl]; dsimp only; rw [hD, hq]
    have n2 := hz.2.2 _ ((hc (.inr (m, true))).1 trivial)
    have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (m, true)) = .inl (.inl (.inl d)) := by
      refine (ite_eq_right ?_).trans (by rw [hfb]; rfl)
      rw [h1]; simp
    rw [← hn, m2, hφ' m, hq] at n2
    have hvq : triangleOf (representative x.1.1) (φ m) = q := by
      simp only [tutteNext] at n2
      split_ifs at n2
      exact (Sum.inr.inj n2).symm
    rw [ho]
    rcases P872.triangle_pair (hvq.trans (P872.triangle_flag q).symm) with h | h
    · rw [h]
    · rw [h]; exact P70.seam_component _ _

theorem strand_comp {n : ℕ+} {M : Decorated n} {m : ℕ} {w : Fin m → Bool} {φ : Fin m → ST1.Flag n} (h : P1311.Strand M m w φ) (hm : 0 < m)
    (i : Fin m) : (interfaceGraph M.1.val M.2).connectedComponentMk (φ i) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩) := by
  have key : ∀ k (hk : k < m), (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨k, hk⟩) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h3 : φ ⟨k + 1, hk⟩ = P1311.turn M (φ ⟨k, by omega⟩) := by
        rw [← h.step]; congr 1; ext; exact (Nat.mod_eq_of_lt hk).symm
      rw [h3, P1311.turn, comp_seam, ← ih (by omega)]
      exact P70.link_component M _
  exact key i.val i.isLt
end one

theorem split_time {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (i : Fin m) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ t = ((i.val : ℝ) + s) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases ht.2.lt_or_eq with h | rfl
  · have h0 : 0 ≤ t * m := mul_nonneg ht.1 hm'.le
    have h1 : ⌊t * m⌋₊ < m := (Nat.floor_lt h0).2 (by nlinarith)
    refine ⟨⟨_, h1⟩, t * m - ⌊t * m⌋₊, ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (t * m)]⟩, ?_⟩
    dsimp only; field_simp; ring
  · refine ⟨⟨m - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    dsimp only
    rw [Nat.cast_sub hm]; push_cast; field_simp; ring

/-- **The loop around the child of a face step at every time.** -/
theorem face_loop {y : PalmSample} {A B : S12.Address} {R : RingPanel (representative y.2.1.1.1)} {left : Bool} (hF : FaceAt y A B R left)
    {E : ℝ} (hbal : ∀ e ∈ requestTrace y A, ∀ side runs, e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
      |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| ≤ E) (H : P1656.Place y) :
    ∃ η : ST3.ParametrizedLoop, ST3.loopOf η = ST3.loopOf (P1656.loopH y H (P1702.around y B)) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ o < R.outer, |(o : ℝ) / R.outer - turnTo left (1 - t)| ≤ (2 * E + 3) / R.outer ∧ η (t : ST3.LoopCircle) ∈ H '' R.slice o (o + 1) := by
  obtain ⟨l, z, e, runs, h1, h2, h3, h4, rfl, h6, h7⟩ := hF
  obtain ⟨hev, hz⟩ := P872.request_step h1 h2
  obtain ⟨φ, hφ, hsl, m, hm⟩ := face_strip hz hev h3 h7
  have hpos : 0 < (runWord (if left then .left else .right) runs).length := Nat.zero_lt_of_lt m.isLt
  obtain ⟨η, a1, a2⟩ := run_exists hφ hpos H
  have har : P1702.around y B = (interfaceGraph (representative y.2.1.1.1).1.val (representative y.2.1.1.1).2).connectedComponentMk (φ ⟨0, hpos⟩) := by
    rw [← strand_comp hφ hpos m, ← hm]
    unfold P1702.around
    rw [h4]; rfl
  refine ⟨η, by rw [har]; exact a1, fun t ht => ?_⟩
  obtain ⟨i, s, hs, rfl⟩ := split_time hpos ht
  obtain ⟨b1, b2⟩ := letter_place left runs (E := E) (fun lo hi => hbal e (List.mem_of_getElem? h2) _ runs h3 lo hi) i
  obtain ⟨t, p, c1, c2⟩ := a2 i s hs
  rw [h6]
  refine ⟨_, b1, ?_, ?_⟩
  · have hK : (0 : ℝ) < runs.length := by exact_mod_cast (Nat.zero_le _).trans_lt b1
    have hKL : (runs.length : ℝ) ≤ (runWord (if left then .left else .right) runs).length := by
      rw [P1117.runWord_blocks, blocks_length]
      refine Nat.cast_le.2 ?_
      cases left <;> simp
    generalize (((runWord (if left then .left else .right) runs).length : ℕ) : ℝ) = L at b2 hKL ⊢
    have hL0 : (0 : ℝ) < L := hK.trans_le hKL
    have c3 : |turnTo left (1 - (i.val : ℝ) / L) - turnTo left (1 - ((i.val : ℝ) + s) / L)| ≤ 1 / runs.length := by
      have : s / L ≤ 1 / runs.length := div_le_div₀ zero_le_one hs.2 hK hKL
      have h0 : 0 ≤ s / L := div_nonneg hs.1 hL0.le
      have h8 : ((i.val : ℝ) + s) / L = i.val / L + s / L := add_div _ _ _
      rw [h8, abs_le]
      cases left <;> simp only [turnTo, ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> linarith
    have e2 : (2 * E + 3) / (runs.length : ℝ) = (2 * E + 2) / runs.length + 1 / runs.length := by rw [← add_div]; congr 1; ring
    rw [e2]
    exact (abs_sub_le _ _ _).trans (add_le_add b2 c3)
  · rw [c2]
    exact mem_image_of_mem _ (hsl i t c1 p)

end CriticalFK.P1730
#print axioms CriticalFK.P1730.face_loop
