import CriticalFK.P468State
import CriticalFK.S44StatementsNest
import CriticalFK.P281Presc
import CriticalFK.P283Weight
import CriticalFK.P283Shape

/-! P468: the two marked charts give the same rooted critical surface. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S04 P88 P110

theorem marked_moved {d : RootedState × ℂ} (hm : Marks d.1.2 d.2) :
    ∃ g : DiskAut, S41.markedField 2 d = moved 2 g (ofStrip 2 d.1.1.1) ∧
      autMap g (-1) = d.1.2 ∧ autMap g 1 = d.2 := by
  obtain ⟨hp, he⟩ := P281.marked_eq (γ := 2) hm
  obtain ⟨t, ht⟩ := raw_eq (γ := 2) hm d.1.1 0
  let u := Real.log (P281.lamD d) - t
  have hs : toStrip 2 (S41.markedField 2 d) =
      tra 2 u (S05.auxiliaryRawField 2 (((d.1.1, d.1.2), 0), d.2)) := by
    rw [he, ← MoT.S33P1.aff_zero, strip_dil 2 _ hp, ht, tra_tra]
    dsimp [u, P110.mk, P281.mvD]
    rw [sub_add_cancel]
  refine ⟨mAut hm u, ?_, mAut_neg hm u, mAut_one hm u⟩
  have hf := field_eq (γ := 2) hm d.1.1 0 u
  rw [← hs, P104.unit_eq rfl] at hf
  have hu : S05.unitField 2 d.1.1 = chg 2 dWin uncayley (ofStrip 2 d.1.1.1) := by
    unfold S05.unitField ofStrip
    rw [chg_comp 2 S06P9.conf_log conf_uncayley]
    rfl
  rw [hu, S06P9.ofStrip_toStrip] at hf
  have hh := congrArg (chg 2 hWin S04.cayley) hf
  rwa [back_eq, moved_eq] at hh

theorem rooted_marked {f : StripField} (HA : P47.CriticalGood (ofStrip 2 f))
    (HL : CriticalBoundaryFull2 (ofStrip 2 f)) {x y : ℂ} (hm : Marks x y)
    (e : Bool) {F : S05.D → ℝ≥0∞} (hF : S05.RootInvariant 2 F) :
    F (S44.rootedDisk (S41.markedField 2 ((diskState 2 f, x), y)) e) =
      F (diskState 2 f, if e then x else y) := by
  obtain ⟨g, hg, h0, h1⟩ := marked_moved (d := ((diskState 2 f, x), y)) hm
  change S41.markedField 2 ((diskState 2 f, x), y) = moved 2 g (ofStrip 2 f) at hg
  have hx : ‖(if e then -1 else 1 : ℂ)‖ ≤ 1 := by cases e <;> simp
  have hh := (critical_root_moved HA HL g hx hF).symm
  change F (diskState 2 (toStrip 2 (moved 2 g (ofStrip 2 f))), if e then -1 else 1) = _ at hh
  rw [← hg] at hh
  cases e <;> simpa only [S44.rootedDisk, toStrip, Bool.false_eq_true, ↓reduceIte, h0, h1] using hh

theorem critical_disk_good_area (s : ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    P47.CriticalGood (ofStrip 2 (diskField 2 s ω)) := by
  filter_upwards [P283.st_good (γ := 2) (Or.inr rfl)] with ω hω
  have hs : P47.CriticalGood (stripShape 2 ω) := by
    have h := hω (S04.drift 2)
    rw [P283.st_drift] at h
    rcases h with ⟨hγ, _⟩ | ⟨_, hg⟩
    · exact False.elim (lt_irrefl _ hγ.2)
    · exact hg
  have hf : P47.CriticalGood (diskField 2 s ω) := by
    exact P47.criticalGood_add hs continuous_const.continuousOn
  exact critical_good_chg hf S06P9.conf_log

theorem critical_disk_good_boundary {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂stripNoiseLaw,
    CriticalBoundaryFull2 (ofStrip 2 (diskField 2 s ω)) := by
  have hh := ae_of_ae_map (P88.measurable_halfSample 2 s).aemeasurable (critical_disk_full_boundary hs)
  simpa [shapeLaw, halfSample, ofStrip] using hh

#print axioms marked_moved
#print axioms rooted_marked
#print axioms critical_disk_good_area
#print axioms critical_disk_good_boundary
end CriticalFK.P468
