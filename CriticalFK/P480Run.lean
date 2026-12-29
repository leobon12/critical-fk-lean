import CriticalFK.P480Attach
import CriticalFK.S48StatementsFinite

/-! P480: the exploration on fillings: existence, uniqueness, maximality; `S48.ExplorationExists`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14

inductive FRun : S08.Filling → S08.SideLengths → List Step → List S08.Filling → Prop
  | stop (D : S08.Filling) (b : S08.SideLengths) (h : D.1 = b.perimeter) : FRun D b [] [D]
  | step (D : S08.Filling) (b c : S08.SideLengths) (a : Step) (w : List Step) (l : List S08.Filling)
      (C E : S08.Filling) (hD : D.1 = b.perimeter) (hc : S08.lengthStep b a = some c)
      (h : FAttach D a C E) (hr : FRun E c w l) : FRun D b (a :: w) (C :: l)

theorem frun_of_run {D : S08.Filling} {T : Piece D} {b w l} (h : Run D T b w l) :
    FRun T.filling b w (l.map Piece.filling) := by
  induction h with
  | stop E b h => exact .stop _ _ h
  | step T b c a w l C E hT hc hC h hr ih => exact .step _ b c a w _ C.filling E.filling hT hc ⟨C, E, rfl, rfl, h⟩ ih

theorem run_of_frun {F : S08.Filling} {b w m} (h : FRun F b w m) : ∀ (D : S08.Filling) (T : Piece D),
    T.filling = F → ∃ l, Run D T b w l ∧ l.map Piece.filling = m := by
  induction h with
  | stop F b h => rintro D T rfl; exact ⟨[T], .stop _ _ h, rfl⟩
  | step F b c a w m C E hD hc h hr ih =>
    rintro D T rfl
    have hC := h.child
    obtain ⟨C, E, rfl, rfl, h⟩ := h
    obtain ⟨l, h1, h2⟩ := ih D (T.under E) rfl
    exact ⟨T.under C :: l, .step T b c a w l C E hD hc hC h h1, by rw [List.map_cons, h2]; rfl⟩

/-- The coins of the exploration, from the tape. -/
def coins (τ : Tape) (i : ℕ) : Side := coin (τ [] (i + 1))

def FairW (κ : ℕ → Side) (w : List Step) : Prop := ∀ i a, w[i]? = some a → Fits (κ i) a

theorem fairWord_iff (τ : Tape) (w : List Step) : FairWord τ w ↔ FairW (coins τ) w := by
  constructor
  · intro h i a ha
    exact (fits_iff _ a).mp fun s runs hs => h i s runs (ha.trans (congrArg some hs))
  · intro h i s runs hw
    exact (fits_iff _ _).mpr (h i _ hw) s runs rfl

theorem fairW_cons (κ : ℕ → Side) (a : Step) (w : List Step) :
    FairW κ (a :: w) ↔ Fits (κ 0) a ∧ FairW (fun i => κ (i + 1)) w := by
  constructor
  · intro h
    exact ⟨h 0 a rfl, fun i c hc => h (i + 1) c (by simpa using hc)⟩
  · rintro ⟨h0, h⟩ (_ | i) c hc
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      exact hc ▸ h0
    · exact h i c (by simpa using hc)

/-- No step is admissible at side lengths `c` when the coin shows `s`. -/
def HaltS (s : Side) (c : S08.SideLengths) (D : S08.Filling) : Prop :=
  ∀ a C E, FAttach D a C E → Fits s a → S08.lengthStep c a = none

theorem halts_iff (c : S08.SideLengths) (D : S08.Filling) (u : unitInterval) : Halts c D u ↔ HaltS (coin u) c D := by
  constructor
  · rintro h a _ _ ⟨C, E, rfl, rfl, hA⟩ hs
    exact h a C E hA ((fits_iff u a).mpr hs)
  · intro h a C E hA hs
    exact h a _ _ ⟨C, E, rfl, rfl, hA⟩ ((fits_iff u a).mp hs)

/-- The finished exploration. -/
def Full : (ℕ → Side) → S08.Filling → S08.SideLengths → List Step → List S08.Filling → Prop
  | κ, D, b, [], l => D.1 = b.perimeter ∧ l = [D] ∧ HaltS (κ 0) b D
  | κ, D, b, a :: w, l => ∃ C l' E c, l = C :: l' ∧ D.1 = b.perimeter ∧ S08.lengthStep b a = some c ∧
      Fits (κ 0) a ∧ FAttach D a C E ∧ Full (fun i => κ (i + 1)) E c w l'

theorem Full.run {κ D b w l} (h : Full κ D b w l) : FRun D b w l ∧ FairW κ w := by
  induction w generalizing κ D b l with
  | nil =>
    obtain ⟨h1, rfl, -⟩ := h
    exact ⟨.stop _ _ h1, fun i a ha => by simp at ha⟩
  | cons a w ih =>
    obtain ⟨C, l', E, c, rfl, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨h6, h7⟩ := ih h5
    exact ⟨.step D b c a w l' C E h1 h2 h4 h6, (fairW_cons κ a w).mpr ⟨h3, h7⟩⟩

theorem full_exists (n : ℕ) : ∀ (κ : ℕ → Side) (D : S08.Filling) (b : S08.SideLengths),
    Fintype.card (S03.DiskDart D.2) ≤ n → D.1 = b.perimeter → ∃ w l, Full κ D b w l := by
  induction n with
  | zero =>
    intro κ D b hn hD
    refine ⟨[], [D], hD, rfl, fun a C E h _ => ?_⟩
    have := h.smaller
    omega
  | succ n ih =>
    intro κ D b hn hD
    by_cases hs : HaltS (κ 0) b D
    · exact ⟨[], [D], hD, rfl, hs⟩
    · unfold HaltS at hs
      push Not at hs
      obtain ⟨a, C, E, h1, h2, h3⟩ := hs
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h3
      have := h1.smaller
      obtain ⟨w, l, h4⟩ := ih (fun i => κ (i + 1)) E c (by omega) (h1.survivor hD hc)
      exact ⟨a :: w, C :: l, C, l, E, c, rfl, hD, hc, h2, h1, h4⟩

theorem Full.max {κ D b w l w' l'} (h : Full κ D b w l) (h' : FRun D b w' l') (hf : FairW κ w') :
    w'.length ≤ w.length ∧ (w'.length = w.length → w' = w ∧ l' = l) := by
  induction w generalizing κ D b l w' l' with
  | nil =>
    obtain ⟨h1, rfl, h2⟩ := h
    cases h' with
    | stop => exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
    | step _ _ c a w l C E hD hc hA hr =>
      rw [h2 a C E hA ((fairW_cons κ a w).mp hf).1] at hc
      cases hc
  | cons a w ih =>
    obtain ⟨C, l₀, E, c, rfl, h1, h2, h3, h4, h5⟩ := h
    cases h' with
    | stop => exact ⟨Nat.zero_le _, fun h => by simp at h⟩
    | step _ _ c' a' w' l' C' E' hD hc hA hr =>
      obtain ⟨hf0, hf1⟩ := (fairW_cons κ a' w').mp hf
      obtain ⟨rfl, rfl, rfl⟩ := hA.unique hD h4 hf0 h3 (by simp [hc]) (by simp [h2])
      obtain rfl : c' = c := Option.some.inj (hc.symm.trans h2)
      obtain ⟨h6, h7⟩ := ih h5 hr hf1
      refine ⟨by simpa using h6, fun h8 => ?_⟩
      obtain ⟨rfl, rfl⟩ := h7 (by simpa using h8)
      exact ⟨rfl, rfl⟩

theorem Full.unique {κ D b w l w' l'} (h : Full κ D b w l) (h' : Full κ D b w' l') : w = w' ∧ l = l' := by
  have h1 := h'.max h.run.1 h.run.2
  have h2 := h.max h'.run.1 h'.run.2
  exact h1.2 (le_antisymm h1.1 h2.1)

theorem Full.of_explores {x : FDisk} {b w l} (h : Explores x b w l) :
    2 ≤ x.1.1 ∧ b = splitOf x.1.1 (x.2 [] 0) ∧ Full (coins x.2) x.1 b w (l.map Piece.filling) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_⟩
  have h6 := frun_of_run h3
  have hp : x.1.1 = b.perimeter := by rw [h2, splitOf_perimeter h1]
  obtain ⟨w', l', hF⟩ := full_exists _ (coins x.2) x.1 b le_rfl hp
  obtain ⟨m, h7, -⟩ := run_of_frun hF.run.1 x.1 (wholePiece x.1) rfl
  have h8 := h5 w' m h7 ((fairWord_iff _ _).mpr hF.run.2)
  have h9 := hF.max h6 ((fairWord_iff _ _).mp h4)
  obtain ⟨rfl, h10⟩ := h9.2 (le_antisymm h9.1 h8)
  exact h10 ▸ hF

theorem explores_of_full {x : FDisk} {b w m} (h1 : 2 ≤ x.1.1) (h2 : b = splitOf x.1.1 (x.2 [] 0))
    (h : Full (coins x.2) x.1 b w m) : ∃ l, Explores x b w l ∧ l.map Piece.filling = m := by
  obtain ⟨l, h3, h4⟩ := run_of_frun h.run.1 x.1 (wholePiece x.1) rfl
  exact ⟨l, ⟨h1, h2, h3, (fairWord_iff _ _).mpr h.run.2, fun w' l' hr hf =>
    (h.max (frun_of_run hr) ((fairWord_iff _ _).mp hf)).1⟩, h4⟩

theorem explores_exists (x : FDisk) (h : 2 ≤ x.1.1) : ∃ b w l, Explores x b w l := by
  obtain ⟨w, m, hF⟩ := full_exists _ (coins x.2) x.1 (splitOf x.1.1 (x.2 [] 0)) le_rfl (splitOf_perimeter h _).symm
  obtain ⟨l, hl, -⟩ := explores_of_full h rfl hF
  exact ⟨_, w, l, hl⟩

theorem explores_unique {x : FDisk} {b w l b' w' l'} (h : Explores x b w l) (h' : Explores x b' w' l') :
    b = b' ∧ w = w' ∧ l.map Piece.filling = l'.map Piece.filling := by
  obtain ⟨-, rfl, h1⟩ := Full.of_explores h
  obtain ⟨-, rfl, h2⟩ := Full.of_explores h'
  exact ⟨rfl, h1.unique h2⟩

instance (p : ℕ) : IsProbabilityMeasure (S03.criticalDisk p) :=
  P84.critical_probability P73.U3_gasketWeights_of P73.E3_3_of p

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

/-- The critical disk as a filling. -/
def crit (p : ℕ) : Measure S08.Filling := (S03.criticalDisk p).map (Sigma.mk p : S03.Disk p → S08.Filling)

instance (p : ℕ) : IsProbabilityMeasure (crit p) := ⟨by
  rw [crit, Measure.map_apply (measurable_of_countable _) .univ, preimage_univ]; exact measure_univ⟩

theorem finiteLaw_eq (p : ℕ) : finiteLaw p = (crit p).prod tapeLaw := rfl

instance (p : ℕ) : IsProbabilityMeasure (finiteLaw p) := by rw [finiteLaw_eq]; infer_instance

theorem finiteLaw_per (k : ℕ) : ∀ᵐ x ∂finiteLaw k, x.1.1 = k := by
  have h : ∀ᵐ D ∂((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)), D.1 = k := by
    rw [ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
    exact .of_forall fun _ => rfl
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem ExplorationExists_of : CriticalFK.S48.ExplorationExists := by
  intro k hk
  filter_upwards [finiteLaw_per k] with x hx
  exact ⟨explores_exists x (by omega), fun b w l b' w' l' => explores_unique⟩

end CriticalFK.P480
