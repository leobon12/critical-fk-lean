import CriticalFK.P487Events
import CriticalFK.P487Readout
import CriticalFK.P187Consistent
import CriticalFK.S48StatementsStep
import CriticalFK.P264

/-! `S48.StepConsistency`: Lemma 5.14 for the vertices of the disks. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P487
open S08 S48 F14 P187 P165

theorem run_legal {x : FDisk} {b : SideLengths} {w : List Step} {l : List (Piece x.1)}
    (h : Run x.1 (wholePiece x.1) b w l) : Legal b (asSequence w) := by
  obtain ⟨N, hN, -⟩ := run_path h (run_start h)
  refine ⟨fun i j hij hi => ?_, fun i c a hc ha => ?_⟩
  · exact List.getElem?_eq_none_iff.2 ((List.getElem?_eq_none_iff.1 hi).trans hij)
  · obtain ⟨-, -, -, h1, -⟩ := hN.step i a ha
    rw [hN.lengths i (alive_le hc)] at hc
    obtain rfl := Option.some.inj hc
    rw [h1]; rfl

theorem alive_take {w : List Step} {N : ℕ} (hN : N ≤ w.length)
    {T : Set (Fin N → RawMove)} (h : pre (asSequence w) N ∈ T) : w.take N ∈ moveSet T := by
  refine ⟨fun i => w[i.1]'(i.2.trans_le hN), ?_, ?_⟩
  · change (fun i : Fin N => forgetStep (w[i.1]'(i.2.trans_le hN))) ∈ T
    convert h using 1
    funext i
    simp only [pre, sequenceMove, asSequence, List.getElem?_eq_getElem (i.2.trans_le hN)]
  · refine List.ext_getElem (by simp [hN]) fun i h1 h2 => by simp

theorem proposes_congr {D : Type} {b : ℕ → SideLengths} {P : ℕ → ℝ}
    {r r' : ℕ → S09.OccurrenceReadout} {β : S07.Branch D} (h : ∀ n, (r n).word = (r' n).word)
    {i : ℕ → ℕ} {o : ℕ → Occurrence} {z : ℂ} (hp : S09.Proposes b P r β i o z) :
    S09.Proposes b P r' β i o z := by
  unfold S09.Proposes S09.ValidOccurrence at hp ⊢
  simpa only [h] using hp

variable {Ω : Type} [MeasurableSpace Ω]

theorem level_consistent {T : TreeSpace Ω} {ω : Ω} {L : LevelData} (hL : Level T ω L)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (hbad : ∀ κ, ∀ᶠ n in atTop, L.x (s n) ∉ bad (L.size (s n)) κ) : Consistent T ω (L.sub s) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hL
  choose r e1 e2 e3 e4 e5 using fun n => exists_readout (h2 n).2.2.1
  choose code hc e3 using e3
  have hal : ∀ {n i}, Alive (L.split n) (r n).word i → ∃ c,
      beforeLengths (L.split n) (asSequence (L.word n)) i = some c := fun {n i} h => by
    rw [← e1 n]; exact Option.isSome_iff_exists.1 h
  have G : Good (fun n => (L.size (s n) : ℝ)) (fun n => L.split (s n)) (fun n => r (s n))
      (T.branch ω) := by
    refine ⟨fun n => ?_, ?_, fun n => e2 _, h4.2.2.1, h4.2.2.2.1, fun n => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (h2 (s n)).1
    · exact tendsto_natCast_atTop_atTop.comp (h1.comp hs.tendsto_atTop)
    · rw [e1]; exact run_legal (h2 (s n)).2.2.1
    · intro t ht ε hε
      have := hs.tendsto_atTop.eventually (h3.1 t ht ε hε)
      simp only [e1]
      exact this
    · intro q A ε hA hε
      filter_upwards [hbad (.inl (q, A, ε))] with n hn a1 a2 a3
      obtain ⟨c, hc'⟩ := hal a1
      obtain ⟨b1, F, b2, b3, b4⟩ := e4 _ _ _ hc'
      exact hn ⟨⟨hA, hε⟩, _, _, _, h2 (s n), b1, F, b2, by rw [← b3]; exact a2, b4 _ a3⟩
    · intro q₁ q₂ A ε hA hε
      filter_upwards [hbad (.inr (.inl (q₁, q₂, A, ε)))] with n hn i a1 a2 E a3 a4
      rw [e1] at a1
      obtain ⟨t, j, b1, -⟩ := a1.2.2.1
      obtain ⟨C', b2, F, b3, C, E', b4, b5⟩ := e5 (s n) i t j b1
      obtain rfl := Option.some.inj (b2.symm.trans a3)
      exact hn ⟨⟨hA, hε⟩, _, _, _, h2 (s n), i, t, j, b1, a1, F, b3, C, E', b4, b5 _ a4⟩
    · intro n i t j a1 a2
      rw [e1] at a2
      obtain ⟨C', b2, -⟩ := e5 (s n) i t j a2
      exact ⟨C', b2⟩
    · intro h c M ε a1 a2 a3 a4
      filter_upwards [hbad (.inr (.inr (h, c, M, ε)))] with n hn a5 a6
      obtain ⟨c', hc'⟩ := hal a5
      obtain ⟨b1, F, b2, -⟩ := e4 _ _ _ hc'
      rw [e1] at a6
      exact hn ⟨⟨a1, a2, a3, a4⟩, _, _, _, h2 (s n), _,
        alive_take b1 a6, List.take_prefix _ _, F, b2⟩
  intro t ht
  have G' := G.comp ht
  refine ⟨fun i j o q a a' z z' g1 g2 g3 => ?_, fun i o a z g1 g2 g3 => ?_⟩
  · refine G'.consistent (i := i) (j := j) (o := o) (q := q)
      (proposes_congr (fun n => (e1 _).symm) g1) (proposes_congr (fun n => (e1 _).symm) g2) ?_
    filter_upwards [g3] with n ⟨c1, c2, c3⟩
    exact ((e3 _ _ _ _ c1).2.trans (congrArg _ c3)).trans (e3 _ _ _ _ c2).2.symm
  · refine G'.terminal (i := i) (o := o) (proposes_congr (fun n => (e1 _).symm) g1) ?_
    intro H hH
    filter_upwards [g2, g3 H hH] with n c1 hn
    obtain ⟨o', a', c2, c3⟩ := hn
    exact ⟨o', (e3 _ _ _ _ c2).1,
      ((e3 _ _ _ _ c2).2.trans (congrArg _ c3)).trans (e3 _ _ _ _ c1).2.symm⟩

theorem stepConsistency_core (h : CriticalFK.S09.U5_14b) : CriticalFK.S48.StepConsistency := by
  intro Ω _ T _ k Q hQ hL
  obtain ⟨hQ, hk, -⟩ := hQ
  have hsize : ∀ᵐ z ∂Q, ∀ n, (z.1 n).1.1 = k n := ae_all_iff.2 fun n => by
    have hm : Measurable fun z : (ℕ → FDisk) × Ω => z.1 n :=
      (measurable_pi_apply n).comp measurable_fst
    have h1 := size_ae (k n)
    rw [← hk n] at h1
    exact ae_of_ae_map hm.aemeasurable h1
  have hlim : Tendsto k atTop atTop := by
    obtain ⟨z, h1, L, h2, h3⟩ := (hsize.and hL).exists
    refine h3.1.congr fun n => ?_
    rw [LevelData.size, h2, h1]
  obtain ⟨s, hs, hbad⟩ := good_subsequence h hk hlim
  refine ⟨s, hs, ?_⟩
  filter_upwards [hsize, hbad] with z h1 h2 L h3 h4
  refine level_consistent h4 hs fun κ => ?_
  filter_upwards [h2 κ] with n hn
  rw [LevelData.size, h3, h1]
  exact hn

/-- **C4**, without hypotheses: `S09.U5_14b` is proved in P264. -/
theorem StepConsistency_of : CriticalFK.S48.StepConsistency :=
  stepConsistency_core (P264.U5_14b_of P73.E3_3_of)

#print axioms StepConsistency_of
end CriticalFK.P487
