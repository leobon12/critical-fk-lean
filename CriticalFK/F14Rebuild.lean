import CriticalFK.F14DiskProofs

namespace CriticalFK.F14

/-- Restore one peeled edge, including its marked direction. -/
def glueStep (s : ℕ) : Step → DiskCode → DiskCode → DiskCode
  | .bridge .left _, a, b => .bridge a b
  | .bridge .right _, a, b => .bridge b a
  | .face side runs, a, b => .ring s side runs a b

theorem glue_step_inverse (d : DiskCode) (hn : d ≠ .point) :
    glueStep d.perimeter d.step d.detached d.retained = d := by
  cases d with
  | point => exact (hn rfl).elim
  | bridge a b =>
    simp only [DiskCode.step, DiskCode.detached, DiskCode.retained]
    split_ifs <;> rfl
  | ring p side runs a b => rfl

theorem glue_step_properties (s : ℕ) (hs : 0 < s) (a : Step)
    (ha : a.Valid s) (d e : DiskCode)
    (hd : d.WellFormed) (he : e.WellFormed)
    (hdp : d.perimeter = a.child) (hep : e.perimeter = a.next s) :
    (glueStep s a d e).WellFormed ∧
    (glueStep s a d e).perimeter = s ∧
    (glueStep s a d e).step = a ∧
    (glueStep s a d e).detached = d ∧
    (glueStep s a d e).retained = e := by
  cases a with
  | bridge side j =>
    simp only [Step.child, Step.next] at hdp hep
    cases side with
    | left =>
      have hle : d.perimeter ≤ e.perimeter := by
        simp only [Step.Valid] at ha
        omega
      simp only [glueStep, DiskCode.WellFormed, DiskCode.perimeter,
        DiskCode.step, DiskCode.detached, DiskCode.retained, if_pos hle]
      exact ⟨⟨hd, he⟩, by simp only [Step.Valid] at ha; omega,
        by rw [hdp], trivial, trivial⟩
    | right =>
      have hlt : ¬ e.perimeter ≤ d.perimeter := by
        simp only [Step.Valid] at ha
        have hne : j ≠ s - j - 2 := by
          intro hj
          have := ha.2.2 hj
          cases this
        omega
      simp only [glueStep, DiskCode.WellFormed, DiskCode.perimeter,
        DiskCode.step, DiskCode.detached, DiskCode.retained, if_neg hlt]
      exact ⟨⟨he, hd⟩, by simp only [Step.Valid] at ha; omega,
        by rw [hdp], trivial, trivial⟩
  | face side runs =>
    simp only [Step.child, Step.next] at hdp hep
    refine ⟨⟨hs, ha.1, hdp, ?_, hd, he⟩, rfl, rfl, rfl, rfl⟩
    have := ha.2
    omega

/-- Reconstruct a disk from the ordered list of unexplored disks. -/
def rebuild (s : ℕ) : Word → List DiskCode → Option DiskCode
  | [], [d] => some d
  | a :: w, d :: ds => (rebuild (a.next s) w ds).map (glueStep s a d)
  | _, _ => none

theorem rebuild_segment (p t : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    rebuild d.perimeter (runSegment p t d).word
      (runSegment p t d).fillings = some d := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · simp only [SegmentOutput.prepend, rebuild]
      rw [← retained_perimeter d hd, ih d.retained (retained_wf d hd)]
      simp only [Option.map_some, glue_step_inverse d h.2]
    · rfl

theorem segment_pair_injective (p t : ℕ) (d e : DiskCode)
    (hd : d.WellFormed) (he : e.WellFormed)
    (hper : d.perimeter = e.perimeter)
    (hw : (runSegment p t d).word = (runSegment p t e).word)
    (hf : (runSegment p t d).fillings = (runSegment p t e).fillings) : d = e := by
  have h := rebuild_segment p t d hd
  rw [hper, hw, hf, rebuild_segment p t e he] at h
  exact (Option.some.inj h).symm

/-- Perimeter and validity constraints for an ordered tuple of fillings. -/
def CompatibleFillings (qs : List ℕ) (ds : List DiskCode) : Prop :=
  List.Forall₂ (fun q d => d.WellFormed ∧ d.perimeter = q) qs ds

theorem compatible_segment (p t : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    CompatibleFillings (children d.perimeter (runSegment p t d).word)
      (runSegment p t d).fillings := by
  rw [← run_segment_children p t d hd]
  have hf := run_segment_fillings p t d hd
  generalize (runSegment p t d).fillings = ds at *
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    exact .cons ⟨hf d (by simp), rfl⟩ (ih (fun e he => hf e (by simp [he])))

theorem segment_of_compatible (p t s : ℕ) (hp : 0 < p)
    (w : Word) (hw : IsSegmentFrom p t s w) (ds : List DiskCode)
    (hf : CompatibleFillings (children s w) ds) :
    ∃ d : DiskCode, d.WellFormed ∧ d.perimeter = s ∧
      (runSegment p t d).word = w ∧ (runSegment p t d).fillings = ds := by
  induction t generalizing s w ds with
  | zero =>
    have hw' : w = [] := hw
    subst w
    cases hf with
    | cons hd ht =>
      cases ht
      exact ⟨_, hd.1, hd.2, rfl, rfl⟩
  | succ t ih =>
    cases w with
    | nil =>
      cases hf with
      | cons hd ht =>
        cases ht
        refine ⟨_, hd.1, hd.2, ?_, ?_⟩ <;>
          simp [runSegment, hd.2, show ¬ InBand p s from hw]
    | cons a w =>
      rcases hw with ⟨hb, ha, hw⟩
      cases hf with
      | cons hd ht =>
        rename_i d ds
        obtain ⟨e, he, hep, hew, hef⟩ := ih _ _ hw _ ht
        have hs : 0 < s := by rcases hb with ⟨hb, _⟩; omega
        obtain ⟨hg, hgp, hgs, hgd, hgr⟩ :=
          glue_step_properties s hs a ha _ e hd.1 he hd.2 hep
        have hn : glueStep s a d e ≠ .point := by
          intro h
          rw [h, DiskCode.perimeter] at hgp
          omega
        refine ⟨_, hg, hgp, ?_, ?_⟩ <;>
          simp [runSegment, hgp, hb, hn, SegmentOutput.prepend, hgs, hgd, hgr,
            hew, hef]

def Step.exposure : Step → ℕ
  | .bridge _ _ => 0
  | .face _ runs => runs.length + runs.sum

def wordExposure (w : Word) : ℕ := (w.map Step.exposure).sum

theorem step_exposure (d : DiskCode) : d.step.exposure = d.localVolume := by
  cases d with
  | point => rfl
  | bridge a b => simp [DiskCode.step, DiskCode.localVolume]; split_ifs <;> rfl
  | ring p side runs a b => rfl

theorem segment_exposure (p t : ℕ) (d : DiskCode) :
    (runSegment p t d).exposed = wordExposure (runSegment p t d).word := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    simp only [runSegment]
    split_ifs
    · simp only [SegmentOutput.prepend, wordExposure, List.map_cons, List.sum_cons,
        step_exposure]
      rw [ih]
      rfl
    · rfl

end CriticalFK.F14
