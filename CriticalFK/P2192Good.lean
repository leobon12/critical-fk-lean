import CriticalFK.P228Avoid
import CriticalFK.P228Geometry
import CriticalFK.P475Read
import CriticalFK.P471MixSource
import CriticalFK.P474Nondegenerate
import CriticalFK.S44StatementsContacts

/-! P2192, part 1: almost every critical cut with a random split is a good sample (`P228.Good`). New against `P228.ae_start` are the lengths on the
rims of the children: the bad set is measurable for the clipped readout, so it can be integrated over the splits. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2192
open S07
open P463 (clB clP)

/-- 0 if the rim of the child number `n` is good or if there is no child, else 1. -/
def rimTest (n : ℕ) (b : CriticalBranch) : ℝ≥0∞ := (b.exploration.offspring n).elim 0 fun c => P228.badTest c.disk

theorem rimTest_meas (n : ℕ) : Measurable (rimTest n) :=
  (P158.opt_meas (g := fun o : Option (S05.PinchDisk S05.D) => o.elim 0 fun c => P228.badTest c.disk)
    (P228.measurable_badTest.comp P158.meas_pinch.fst)).comp (P158.meas_off n)

theorem rimTest_clip (n : ℕ) (b : CriticalBranch) : rimTest n (clB b) = rimTest n b := by
  change ((b.exploration.offspring n).map clP).elim 0 _ = (b.exploration.offspring n).elim 0 _
  cases b.exploration.offspring n <;> rfl

theorem rimTest_zero {n : ℕ} {b : CriticalBranch} {c : S05.PinchDisk S05.D} (hc : b.exploration.offspring n = some c) (h : rimTest n b = 0) :
    P228.CircleGood (c.disk.1.2.2 : Measure ℂ) := by
  by_contra hn
  rw [rimTest, hc] at h
  simp [P228.badTest, hn] at h

/-- The rims of all children are good. -/
theorem rims_mix (h5 : S44.P5_3) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) : ∀ᵐ p ∂cutMix σ, ∀ n c,
    (cutReadout 2 p).exploration.offspring n = some c → P228.CircleGood (c.disk.1.2.2 : Measure ℂ) := by
  have key : ∀ n, ∀ᵐ p ∂cutMix σ, rimTest n (cutReadout 2 p) = 0 := by
    intro n
    have hm : AEMeasurable (fun p => rimTest n (cutReadout 2 p)) (cutMix σ) := by
      have := P471.markedMix_probability hσ
      have h1 := P475.clB_ae (P474.critMap_exists_of h5) (P471.markedMix_marks hσ)
      have h2 := (rimTest_meas n).comp_aemeasurable h1
      rw [← P471.cutMix_prod] at h2
      exact h2.congr (Eventually.of_forall fun p => rimTest_clip n _)
    have h1 := Measure.ae_ae_of_ae_bind S44.measurable_cutLaw.aemeasurable hm.ae_eq_mk
    have hS : MeasurableSet {p : CutSample | hm.mk _ p = 0} := hm.measurable_mk (measurableSet_singleton 0)
    have h2 := P229.ae_bind S44.measurable_cutLaw.aemeasurable hS (by
      filter_upwards [h1, hσ.2] with z a hz
      obtain ⟨c1, c2, c3⟩ := P474.cuttingLaw h5 hz
      have h3 := P228.ae_child P474.disk_limit c1.1 c2.2.2.2.1 (c3.mono fun p hp => hp.2.2.2.2.1)
      filter_upwards [a, h3] with p b c
      show hm.mk _ p = 0
      rw [← b, rimTest]
      rcases ho : (cutReadout 2 p).exploration.offspring n with _ | x
      · rfl
      · simp [P228.badTest, c n x ho])
    filter_upwards [hm.ae_eq_mk, show ∀ᵐ p ∂cutMix σ, p ∈ _ from h2] with p a b
    rw [a]; exact b
  filter_upwards [ae_all_iff.2 key] with p hp n c hc using rimTest_zero hc (hp n)

/-- **Almost every critical cut is a good sample**, for each random split. -/
theorem good_mix (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hl : S09.LabelInput_critical) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) :
    ∀ᵐ p ∂cutMix σ, P228.Good p ∧ S09.LabelInput (cutReadout 2 p) := by
  have := P471.markedMix_probability hσ
  have := S44.critLaw_prob
  have c3 : ∀ᵐ p ∂cutMix σ, P103.Tame p.2 ∧ p.2.full 0 = 0 := by
    rw [P471.cutMix_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (p := fun g => P103.Tame g ∧ g.full 0 = 0)
      ((S44.critLaw_gen (P474.critMap_exists_of h5)).mono fun _ h => ⟨h.tame, h.full0⟩)
  have c4 : ∀ᵐ p ∂cutMix σ, P112.Marks p.1 := by
    rw [P471.cutMix_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (P471.markedMix_marks hσ)
  filter_upwards [hx σ hσ, hl σ hσ, c3, c4, rims_mix h5 hσ] with p a1 a2 a3 a4 a6
  refine ⟨{ marks := a4, tame := a3.1, start := a3.2, regular := a2.1, exact_contacts := a1.1, polarity := a1.2.1, simple := a1.2.2.1
            jumps := a1.2.2.2.1, matched := a1.2.2.2.2.1, contour := fun a => ?_, child := fun n c hc => (a6 n c hc).length }, a2⟩
  have h := continuousOn_iff_continuous_domRestrict.1 (a2.2.2.2 a).2
  exact h.congr fun r => by
    dsimp only [Set.domRestrict, S09.branchPoint]
    split_ifs with hr
    · rfl
    · exact (hr r.property).elim

end CriticalFK.P2192
