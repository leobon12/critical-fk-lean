import CriticalFK.P1350Trace

/-! P1350: the finite correspondence of two partners on a glued sphere (`CriticalFK.P1175.Gap1`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1350
open I01 S03 S08 S48 ST1 P656 P1175 P660

theorem gap_mod {p s i : ℕ} (hs : s < p) (hi : i < p) :
    (s + p - i) % p = if i ≤ s then s - i else s + p - i := by
  split_ifs with h
  · rw [show s + p - i = (s - i) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem frameAt_left (l : List ℕ) {s i : ℕ} (hi : i < l.length) :
    (frameAt l s i).lengths.left = l.length - ((s + l.length - i) % l.length + 1) := by
  simp [frameAt, SlotFrame.lengths, Nat.mod_eq_of_lt hi]

/-- The two lengths of a frame and the source determine the slot of the target. -/
theorem slot_of_lengths {l l' : List ℕ} (hl : l'.length = l.length) {s i j : ℕ} (hs : s < l.length)
    (hi : i < l.length) (hj : j < l.length) (h : (frameAt l s i).lengths = (frameAt l' s j).lengths) : i = j := by
  have h1 := congrArg SideLengths.left h
  rw [frameAt_left l hi, frameAt_left l' (by omega), hl, gap_mod hs hi, gap_mod hs hj] at h1
  split_ifs at h1 <;> omega

theorem goal_slot {k : ℕ} {x : FiniteSample k} {c : FanCaller (representative x.1.1)} (hc : CallerValid c)
    (hp : 0 < c.disk.filling.1) :
    c.disk.boundary.idxOf ((c.target x).getD c.active) < c.disk.boundary.length := by
  apply List.idxOf_lt_length_iff.mpr
  cases ht : c.target x with
  | none => exact hc.active hp
  | some t => exact hc.2.1 t (target_spec ht).1

theorem finite_valid (x : PalmSample) (a : S12.Address) {c} (h : finiteCaller x a = some c) :
    CallerValid (x := x.2.1) c := by
  unfold finiteCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := P505.embeddedCut_injective _ hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact fresh_valid _ h1 true
  · exact descend_valid a (fresh_valid _ h2 true) h
  · exact descend_valid (i :: a) (fresh_valid _ h1 true) h

theorem cap_exact {D : Filling} (F : S48.Frame D) (u : Seeds) (a : List ℕ) {c}
    (h : capFan F.cap u a = some c) : P872.Exact c.disk := by
  refine P872.exact_descend (x := seeded F.cap u) a (c := freshCaller (seeded F.cap u) F.cap.interior true) ?_ h
  obtain ⟨-, hf, hn, hc, -⟩ := F.exact
  refine ⟨fun b => ?_, fun b => ?_, fun b hb => ?_⟩
  · apply F.cap.darts.injective
    rw [hf]
    change F.cap.darts (F.cap.darts.symm _) = ringFlip _ _ (F.cap.darts (F.cap.darts.symm _))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  · refine Iff.trans ?_ (hc (F.cap.interior.dart b)).symm
    change _ ↔ ringCrossed _ _ (F.cap.darts (F.cap.darts.symm _))
    rw [Equiv.apply_symm_apply]; rfl
  · refine (P659.cap_located F.exact).next b ?_
    rintro ⟨i, hi⟩
    exact P872.crossed_off hb _ hi

/-- **`CriticalFK.P1175.Gap1`.** -/
theorem Gap1_of : CriticalFK.P1175.Gap1 := by
  intro η x w E F H hg side a c c' hc' hp hc
  obtain ⟨b, m, e, hcut, hlink, hcap, -, hbes⟩ := hg
  obtain ⟨hpos, hJ⟩ := hcap side
  obtain ⟨J, hJ', hall⟩ := hlink side hpos
  obtain rfl : J = (F side).cap := Option.some.inj (hJ'.symm.trans hJ)
  obtain ⟨c₀, h1, -, hsame, -⟩ := hall a c' hc' hp
  obtain rfl : c₀ = c := Option.some.inj (h1.symm.trans hc)
  obtain ⟨hdisk, hsrc, -, -, hsplit, hsteps, -, -⟩ := hsame
  let R : TutteSide (representative x.2.1.1.1) → TutteSide (representative (F side).cap.sample.1) → Prop :=
    fun s s' => ∃ d, e s = sideDart w.1 side d ∧ (F side).cap.darts s' = .inl (.inl d)
  have hsd : Function.Injective (sideDart w.1 side) := by
    cases side
    · exact Sum.inl_injective.comp Sum.inl_injective
    · exact Sum.inl_injective.comp Sum.inr_injective
  obtain ⟨φ, hφ⟩ := P659.occurrence_permutation (D := codeDisk w.1 side)
    (fun d => e.symm (sideDart w.1 side d)) (fun d => (F side).cap.darts.symm (.inl (.inl d)))
    (e.symm.injective.comp hsd)
    ((F side).cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  have hn : ∀ s s', R s s' → sideNumber s' = φ (sideNumber s) := by
    rintro s s' ⟨d, h2, h3⟩
    rw [← e.symm_apply_eq.mpr h2.symm, ← (F side).cap.darts.symm_apply_eq.mpr h3.symm]
    exact (hφ d).symm
  have hrel : P659.DiskRel R c₀.disk c'.disk := hdisk
  have hper : c₀.disk.filling.1 = c'.disk.filling.1 := congrArg Sigma.fst hrel.choose
  have hp0 : 0 < c₀.disk.filling.1 := hper ▸ hp
  have hv := finite_valid x _ hc
  have hv' : CallerValid (x := seeded (F side).cap (w.2 side)) c' :=
    fan_valid (codeDisk w.1 side) (F side).cap (w.2 side) none a hc'
  have hbd := hrel.boundary hn
  have hlen : c'.disk.boundary.length = c₀.disk.boundary.length := by rw [hbd, List.length_map]
  have hs0 : c₀.sourceIndex < c₀.disk.boundary.length := by
    rw [boundary_length]; exact hv.2.2.resolve_right (by omega)
  have hslot := slot_of_lengths hlen hs0 (goal_slot hv hp0) (hlen ▸ goal_slot hv' hp) (by
    unfold callerSplit at hsplit
    rw [← hsrc] at hsplit
    exact hsplit)
  refine ⟨R, φ, hn, ?_, ⟨hbes.1, ?_⟩, ?_⟩
  · rintro u s' ⟨d, h2, h3⟩
    refine ((F side).exact.2.2.2.1 s').mpr ?_
    rw [h3]
    have h4 := (hcut.2.2.2.2.2.2.1 (.inl u)).mp ⟨u, rfl⟩
    rw [h2] at h4
    cases side <;> exact h4
  · rintro s s' ⟨d, h2, h3⟩
    exact hbes.2 side s s' d h2 h3
  · refine trace_match hn (P872.exact_caller x _ hc) (cap_exact (F side) _ a hc') hp0 ⟨hrel, ?_⟩ hsteps
    change frameAt c'.disk.boundary c'.sourceIndex _ = P659.frameMap φ (frameAt c₀.disk.boundary c₀.sourceIndex _)
    rw [← hslot, ← hsrc, hbd]
    exact P659.frameAt_map (by omega) φ _ _

end CriticalFK.P1350
#print axioms CriticalFK.P1350.Gap1_of
