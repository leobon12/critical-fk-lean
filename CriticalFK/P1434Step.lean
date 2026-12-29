import CriticalFK.P1434Ring
import CriticalFK.P1285
import CriticalFK.P1286Turns
import CriticalFK.P506Plan

/-! P1434: one ring step of an embedded segment exposes one interface of the original map. The tip
is in a closed flag of it, and none of its flags is left in the survivor. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1434
open I01 S03 P490 P1285 P1286

variable {n : ℕ+} {M : ST1.Decorated n}

theorem pos_length {q : ℕ} {w : List Bool} (H : RW1 q w) : 0 < w.length := H.pos

/-- The interface of a ring step. -/
theorem ring_step {m : ℕ} {side : F14.Side} {runs : List ℕ} {a b : F14.DiskCode}
    {T U : EmbeddedDisk M} (gT : P506.DiskGeometry T)
    (hU : retainedEmbedding (.ring m side runs a b) T = some U) :
    ∃ t₀ : ST1.Flag n, T.tip ∈ range (ST1.flagInclusion M.1.val t₀) ∧
      (∀ u, (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u =
          (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀ →
        .inl u ∈ range T.dart ∧ .inl u ∉ range U.dart) ∧
      ((bluePerimeter M ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀) = runs.length ∧
        redPerimeter M ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀) = runs.sum) ∨
      (bluePerimeter M ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀) = runs.sum ∧
        redPerimeter M ((ST1.interfaceGraph M.1.val M.2).connectedComponentMk t₀) = runs.length)) := by
  obtain ⟨⟨A, B⟩, hs⟩ : ∃ q, embeddedSplit (.ring m side runs a b) T = some q := by
    cases hs : embeddedSplit (.ring m side runs a b) T with
    | none => simp [retainedEmbedding, hs] at hU
    | some q => exact ⟨q, rfl⟩
  have hU' : B = U := by simpa [retainedEmbedding, hs] using hU
  subst hU'
  obtain ⟨-, -, -, -, -, -, E, hre, hk, -, hqp, e, ⟨hflip, hnext, hcross, hroot⟩, -, hdE, -⟩ :=
    P506.embeddedSplit_certificate hs
  have hflip (x) : e (faceFlip A.filling.2 E.filling.2 x) = diskFlip T.filling.2 (e x) := hflip x
  have hnext (x) : e (faceNext A.filling.2 E.filling.2 (runWord side runs) x) =
      diskNext T.filling.2 (e x) := hnext x
  have hcross (x) : faceCrossed A.filling.2 E.filling.2 x ↔ diskCrossed T.filling.2 (e x) := hcross x
  have hTp : 0 < T.filling.1 := pos_of_dart (e (.inl (.inr false)))
  obtain ⟨r, hr⟩ := bd_exists T.filling.2 hTp 0
  have her : e (.inl (.inr false)) = r := by
    apply gT.injective
    apply P656.sideNumber_injective
    rw [← root_active T hTp hr]; exact hroot
  have htip : T.tip = sideOrigin _ (T.dart r) := P506.tip_eq_origin T hr
  have H : RW1 E.filling.1 (runWord side runs) := run_RW1 side hk (by omega)
  -- the flags of the links
  have hc : ∀ y, diskCrossed T.filling.2 (e (.inr y)) := fun y => (hcross _).1 trivial
  choose t ht using fun y => (gT.crossed _).1 (hc y)
  have hn : ∀ y, T.dart (e (faceNext A.filling.2 E.filling.2 (runWord side runs) (.inr y))) =
      tutteNext M (.inl (t y)) := by
    intro y
    rw [hnext, gT.next, ht]
    intro i _ hi
    exact (show Slot T.filling.2 _ from ⟨i, hi⟩).uncrossed (hc y)
  have R : RingFlags M (runWord side runs) t := by
    have key : ∀ i, tutteNext M (.inl (t (i, (runWord side runs)[i]))) =
        .inl (t (i, !(runWord side runs)[i])) := by
      intro i
      rw [← hn, next_ring, ite_eq_left rfl, ht]
    have hb : ∀ i, (t (i, (runWord side runs)[i])).2 =
        decide ((t (i, (runWord side runs)[i])).1.1 ∉ M.2) := by
      intro i
      by_contra h
      have h1 := key i
      simp only [tutteNext, if_neg h] at h1
      cases h1
    refine ⟨H.pos, ?_, ?_, ?_, hb⟩
    · intro x y h
      have h1 : T.dart (e (.inr x)) = T.dart (e (.inr y)) := by rw [ht, ht, h]
      exact Sum.inr.inj (e.injective (gT.injective h1))
    · intro i
      have h1 : T.dart (e (.inr (cyclicNext i, false))) = tutteFlip M (T.dart (e (.inr (i, true)))) := by
        rw [← gT.flip, ← hflip]; rfl
      rw [ht, ht] at h1
      exact (Sum.inl.inj h1).symm
    · intro i
      have h1 := key i
      simp only [tutteNext, if_pos (hb i)] at h1
      exact Sum.inl.inj h1
  -- the first link starts at the tip
  have h1 : (runWord side runs)[(⟨0, H.pos⟩ : Fin (runWord side runs).length)] = true := H.first
  obtain ⟨i, hi, hi'⟩ := next_base (D := A.filling.2) (E := E.filling.2) (w := runWord side runs)
    (a := .inr true) ⟨⟨0, H.pos⟩, by rw [ring_base_true h1]; exact ite_eq_left (by simp [ct])⟩
  refine ⟨t (i, (runWord side runs)[i]), ?_, ?_, ?_⟩
  · have h2 : sideOrigin M (T.dart (e (faceNext A.filling.2 E.filling.2 (runWord side runs)
        (faceFlip A.filling.2 E.filling.2 (.inl (.inr false)))))) =
        sideOrigin M (T.dart (e (.inl (.inr false)))) := by
      rw [hnext, hflip]; exact gT.turn _
    change sideOrigin M (T.dart (e (faceNext A.filling.2 E.filling.2 (runWord side runs)
        (.inl (.inr true))))) = _ at h2
    rw [hi', ht, her, ← htip] at h2
    rw [← h2]
    exact ⟨_, rfl⟩
  · intro u hu
    obtain ⟨y, rfl⟩ := (R.comp_iff _ u).1 hu
    refine ⟨⟨_, ht y⟩, ?_⟩
    rintro ⟨x, hx⟩
    -- darts of the survivor are darts of the outer disk
    obtain ⟨-, -, -, hre⟩ := hre
    have hBE : ∃ x', B.dart x = E.dart x' := by
      split_ifs at hre with h0
      · subst hre; exact ⟨x, rfl⟩
      · obtain ⟨_, f, -, -, -, -, -, hf⟩ := hre
        exact ⟨f x, hf x⟩
    obtain ⟨x', hx'⟩ := hBE
    rw [hx', hdE, ← ht y] at hx
    have := e.injective (gT.injective hx)
    cases this
  · obtain ⟨c, h2, h3⟩ := R.perimeters (i, (runWord side runs)[i])
    cases c with
    | true => exact Or.inl ⟨h2.trans (run_true side runs), h3.trans (run_false side runs)⟩
    | false => exact Or.inr ⟨h2.trans (run_false side runs), h3.trans (run_true side runs)⟩

/-- The survivor has only darts of its parent. -/
theorem retained_range {c : F14.DiskCode} {T U : EmbeddedDisk M}
    (hU : retainedEmbedding c T = some U) : range U.dart ⊆ range T.dart := by
  obtain ⟨⟨A, B⟩, hs⟩ : ∃ q, embeddedSplit c T = some q := by
    cases hs : embeddedSplit c T with
    | none => simp [retainedEmbedding, hs] at hU
    | some q => exact ⟨q, rfl⟩
  have reroot : ∀ {E E' : EmbeddedDisk M} {i}, EmbeddedReroot E E' i → range E'.dart ⊆ range E.dart := by
    rintro E E' i ⟨-, -, -, h⟩
    split_ifs at h with h0
    · subst h; exact subset_rfl
    · obtain ⟨_, f, -, -, -, -, -, hf⟩ := h
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, (hf x).symm⟩
  obtain ⟨-, -, -, -, h⟩ := P506.embeddedSplit_certificate hs
  cases c with
  | point => exact h.elim
  | bridge a b =>
    have hU' : (if a.perimeter ≤ b.perimeter then B else A) = U := by
      simpa [retainedEmbedding, hs] using hU
    obtain ⟨-, -, A₀, hre, e, -, hA, hB, -⟩ := h
    have h1 : range A.dart ⊆ range T.dart := by
      refine (reroot hre).trans ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (hA x).symm⟩
    have h2 : range B.dart ⊆ range T.dart := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (hB x).symm⟩
    rw [← hU']
    by_cases h0 : a.perimeter ≤ b.perimeter
    · rw [if_pos h0]; exact h2
    · rw [if_neg h0]; exact h1
  | ring m side runs a b =>
    have hU' : B = U := by simpa [retainedEmbedding, hs] using hU
    obtain ⟨-, -, E, hre, -, -, -, e, -, -, hE, -⟩ := h
    rw [← hU']
    refine (reroot hre).trans ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (hE x).symm⟩

end CriticalFK.P1434
