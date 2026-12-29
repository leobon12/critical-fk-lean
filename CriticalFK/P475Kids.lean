import CriticalFK.P475Laws

/-! P475: **the disk of a child is similar to critical disks** whose length is the size of the jump with the label of the child. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState)
open S07 (branchPath cutReadout CriticalBranch MatchedJumps CornerRegular CornerPath IsJump sideJump FullMarkedLaw jumpEnumeration jumpSize
  branchJumpPayload branchJumpKernel)

/-- The value of a test at the child with the jump label `k`. -/
def chv (b : CriticalBranch) (k : ℕ) (F : S05.D → ℝ≥0∞) : ℝ≥0∞ := (S11.jumpChild b k).elim 0 fun ch => F ch.disk

theorem chv_eq {b : CriticalBranch} {k : ℕ} {j : ℝ≥0 × S07.Side} (h : jumpEnumeration (branchPath b) k = some j) (F : S05.D → ℝ≥0∞) :
    branchJumpPayload b j F = chv b k F := by
  unfold branchJumpPayload jumpPayload cutAt chv S11.jumpChild S07.cutIndex
  rw [h]
  simp only
  by_cases H : ∃ n c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = S07.toBool j.2
  · rw [dite_eq_left H, dite_eq_left H, Option.bind_some]
    cases b.exploration.offspring (Nat.find H) <;> rfl
  · rw [dite_eq_right H, dite_eq_right H]; rfl

/-- The label `k` is used. -/
def lbl (k : ℕ) : Set CornerPath := {v | (jumpEnumeration v k).isSome}

/-- The jump with the label `k`. -/
def lpick (k : ℕ) (v : CornerPath) : ℝ≥0 × S07.Side := (P142.code (jumpEnumeration v k)).2

theorem meas_lbl (k : ℕ) : MeasurableSet (lbl k) := by
  have h := (P156.measurable_code k).fst (measurableSet_singleton 1)
  convert h using 1
  ext v
  show (jumpEnumeration v k).isSome = true ↔ (P142.code (jumpEnumeration v k)).1 = 1
  unfold P142.code
  cases jumpEnumeration v k <;> simp

theorem meas_lpick (k : ℕ) : Measurable (lpick k) := (P156.measurable_code k).snd

theorem lpick_some {k : ℕ} {v : CornerPath} (h : v ∈ lbl k) : jumpEnumeration v k = some (lpick k v) := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
  unfold lpick P142.code
  rw [hj]; rfl

theorem lpick_jump {k : ℕ} {v : CornerPath} (h : v ∈ lbl k) : IsJump v (lpick k v) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨k, lpick_some h⟩

theorem size_eq {k : ℕ} {v : CornerPath} (h : v ∈ lbl k) : jumpSize v k = |sideJump v (lpick k v).2 (lpick k v).1| := by
  unfold jumpSize; rw [lpick_some h]

theorem size_pos {k : ℕ} {v : CornerPath} (h : v ∈ lbl k) : 0 < jumpSize v k := by
  rw [size_eq h]; exact abs_pos.2 (lpick_jump h).2.2

/-- With matched cuts the child exists exactly if the label is used. -/
theorem child_iff {b : CriticalBranch} (hM : MatchedJumps b) (k : ℕ) : (S11.jumpChild b k).isSome ↔ branchPath b ∈ lbl k := by
  constructor
  · intro h
    obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨n, hi, -⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨j, hj, -⟩ := fit_iff.1 (cutIndex_iff.1 hi).1
    exact Option.isSome_iff_exists.2 ⟨j, hj⟩
  · intro h
    obtain ⟨n, ⟨ch, h1, h2, h3⟩, -⟩ := hM.2 _ (lpick_jump h)
    have H : ∃ n c, b.exploration.offspring n = some c ∧ c.time = (lpick k (branchPath b)).1 ∧ c.side = S07.toBool (lpick k (branchPath b)).2 := ⟨n, ch, h1, h2, h3⟩
    unfold S11.jumpChild S07.cutIndex
    rw [lpick_some h]
    simp only
    rw [dite_eq_left H, Option.bind_some]
    obtain ⟨c, hc, -⟩ := Nat.find_spec H
    rw [hc]; rfl

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {X X' : Ω → CriticalBranch}

omit [IsFiniteMeasure ν] in
/-- The kernel of the child with the label `k`, on events of the path. -/
theorem child_int (hF : FullMarkedLaw ν X) (hX : AEMeasurable (fun ω => branchPath (X ω)) ν) (k : ℕ) {F : S05.D → ℝ≥0∞} (mF : Measurable F)
    (iF : RootInvariant 2 F) (F1 : ∀ d, F d ≤ 1) {B : Set CornerPath} (mB : MeasurableSet B) :
    ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' (B ∩ lbl k), chv (X ω) k F ∂ν =
      ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' (B ∩ lbl k), ∫⁻ d, F d ∂S05.K 2 (jumpSize (branchPath (X ω)) k) ∂ν := by
  have h := hF 1 (fun v _ => lpick k v) (measurable_pi_iff.2 fun _ => meas_lpick k) (fun v => Function.injective_of_subsingleton _) (fun _ => F)
    (fun _ => mF) (fun _ => iF) (fun _ => F1) (B ∩ lbl k) (mB.inter (meas_lbl k)) fun v hv _ => lpick_jump hv.2
  simp only [Finset.univ_unique, Finset.prod_singleton] at h
  have hN : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' (B ∩ lbl k)) ν := hX.nullMeasurableSet_preimage (mB.inter (meas_lbl k))
  refine (lintegral_congr_ae ?_).trans (h.trans (lintegral_congr_ae ?_))
  · exact (ae_restrict_iff'₀ hN).2 (ae_of_all _ fun ω hω => (chv_eq (lpick_some hω.2) F).symm)
  · refine (ae_restrict_iff'₀ hN).2 (ae_of_all _ fun ω hω => ?_)
    exact congrArg (fun x : ℝ => ∫⁻ d, F d ∂S05.K 2 x) (size_eq hω.2).symm

/-- The disk of a cut has the standard form. -/
theorem child_form {p : Cs} {k : ℕ} {ch : PinchDisk S05.D} (h : S11.jumpChild (cutReadout 2 p) k = some ch) : ch.disk.1 = diskState 2 ch.disk.1.1 := by
  obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 p.1 p.2 n).map (pinchChild 2 p.1 p.2) = some ch from hn)
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  rw [← e]; rfl

omit [IsFiniteMeasure ρ] [IsFiniteMeasure ν] in
/-- **The disk of a child.** -/
theorem Nd.step (h : Nd ρ ν X) (hF : FullMarkedLaw ν X) (hX : AEMeasurable (fun ω => branchPath (X ω)) ν) (k : ℕ) {B : Set CornerPath}
    (mB : MeasurableSet B) {F' : Set Ω} (e1 : ∀ᵐ ω ∂ν, ω ∈ F' ↔ (S11.jumpChild (X ω) k).isSome ∧ branchPath (X ω) ∈ B)
    (e2 : ∀ᵐ ω ∂ν, ω ∈ F' → ∀ ch, S11.jumpChild (X ω) k = some ch → (X' ω).parent.disk = ch.disk)
    (mD : AEMeasurable (fun ω => (X' ω).parent.disk) (ν.restrict F')) :
    Sim ((ν.restrict F').map fun ω => jumpSize (branchPath (X ω)) k) ((ν.restrict F').map fun ω => (X' ω).parent.disk) ∧
      ∀ᵐ l ∂(ν.restrict F').map (fun ω => jumpSize (branchPath (X ω)) k), 0 < l := by
  have hS : F' =ᵐ[ν] (fun ω => branchPath (X ω)) ⁻¹' (B ∩ lbl k) := by
    filter_upwards [e1, h.reg] with ω a b
    refine propext ?_
    show ω ∈ F' ↔ _
    rw [a, child_iff b.1]; exact and_comm
  have hN : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' (B ∩ lbl k)) ν := hX.nullMeasurableSet_preimage (mB.inter (meas_lbl k))
  have hR : ν.restrict F' = ν.restrict ((fun ω => branchPath (X ω)) ⁻¹' (B ∩ lbl k)) := Measure.restrict_congr_set hS
  have m0 : AEMeasurable (fun ω => jumpSize (branchPath (X ω)) k) (ν.restrict F') :=
    ((P156.measurable_jumpSize k).comp_aemeasurable hX).mono_measure Measure.restrict_le_self
  obtain ⟨μ, Y, _, -, -, -, hY⟩ := h.out
  -- the child on the event
  have key : ∀ᵐ ω ∂ν.restrict F', ω ∈ F' ∧ ∃ ch, S11.jumpChild (X ω) k = some ch ∧ (X' ω).parent.disk = ch.disk ∧ ch.disk.1 = diskState 2 ch.disk.1.1 ∧
      branchPath (X ω) ∈ lbl k := by
    rw [hR]
    refine (ae_restrict_iff'₀ hN).2 ?_
    filter_upwards [e1, e2, h.reg, hY, hS] with ω a b c d e hω
    have hω' : ω ∈ F' := (show ω ∈ F' ↔ _ from iff_of_eq e).2 hω
    obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.1 (a.1 hω').1
    exact ⟨hω', ch, hc, b hω' ch hc, child_form (by rw [← d]; exact hc), hω.2⟩
  refine ⟨⟨?_, fun F tF => ?_⟩, ?_⟩
  · refine (ae_map_iff mD measurableSet_form).2 (key.mono fun ω hω => ?_)
    obtain ⟨-, ch, -, h2, h3, -⟩ := hω
    show (X' ω).parent.disk.1 = _
    rw [h2]; exact h3
  · have mk0 : Measurable fun l : ℝ => ∫⁻ d, F d ∂S05.K 2 l := (Measure.measurable_lintegral tF.meas).comp meas_K
    rw [lintegral_map' tF.meas.aemeasurable mD, Measure.lintegral_bind meas_K.aemeasurable tF.meas.aemeasurable, lintegral_map' mk0.aemeasurable m0]
    refine (lintegral_congr_ae (g := fun ω => chv (X ω) k F) (key.mono fun ω hω => ?_)).trans ?_
    · obtain ⟨-, ch, h1, h2, -⟩ := hω
      show F (X' ω).parent.disk = chv (X ω) k F
      unfold chv; rw [h1, h2]; rfl
    · rw [hR]
      exact child_int hF hX k tF.meas tF.inv tF.le mB
  · refine (ae_map_iff m0 measurableSet_Ioi).2 (key.mono fun ω hω => ?_)
    obtain ⟨-, ch, -, -, -, h4⟩ := hω
    exact size_pos h4

end CriticalFK.P475
