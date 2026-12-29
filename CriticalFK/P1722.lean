import CriticalFK.P1722Geo
import CriticalFK.P650Plan
import CriticalFK.P460Meet
import CriticalFK.P460LoopsMain
import CriticalFK.P39Trace
import CriticalFK.P201Loops
import MoT.S34J1B

/-! P1722: **the place of the pieces** (`P650.Gap6`). Three clauses hold on every good sample (`P1722Geo`), almost every sample is good
(`P472.ae_smp`); the full area is `P158.full_ae` at the root of the recursion with root length 1 and constant 0. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1722
open P650
open S44 (levelLaw)

/-- The root of the recursion as an input: disk, fraction, field. -/
def rootInp (x : S07.RecursiveInput × ST3.LoopCollection) : Inp := (x.1.1, (x.1.2.2 [], x.1.2.1))

theorem meas_root : Measurable rootInp :=
  measurable_fst.fst.prodMk (((measurable_pi_apply []).comp measurable_fst.snd.snd).prodMk measurable_fst.snd.fst)

/-- The law of the root. -/
theorem root_law {Q : Measure (S07.RecursiveInput × ST3.LoopCollection)} (hQ : Q.map Prod.fst = S07.recursiveInputLaw 1 0) :
    Q.map rootInp = inpLaw := by
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have ht : IsProbabilityMeasure S07.freshTreeUniforms := P157.tree_prob
  have hl : IsProbabilityMeasure (levelLaw 0) := P475.level_prob 0
  have h1 : MeasurePreserving (fun U : S07.Node → ℝ => U []) S07.freshTreeUniforms P475.un :=
    measurePreserving_eval_infinitePi (fun _ : S07.Node => volume.restrict (Ioo (0 : ℝ) 1)) []
  have h2 : MeasurePreserving (fun y : Fld dWin × (S07.Node → ℝ) => (y.2 [], y.1)) ((levelLaw 0).prod S07.freshTreeUniforms)
      (P475.un.prod (levelLaw 0)) := (h1.prod (MeasurePreserving.id (levelLaw 0))).comp Measure.measurePreserving_swap
  have h3 := (MeasurePreserving.id (S05.K 2 1)).prod h2
  have e : Q.map rootInp = (Q.map Prod.fst).map (Prod.map id fun y : Fld dWin × (S07.Node → ℝ) => (y.2 [], y.1)) :=
    (Measure.map_map h3.measurable measurable_fst).symm
  rw [e, hQ]
  exact h3.map_eq

/-- **The pieces have the whole area.** -/
theorem area_ae (h1 : S44.R_coupling) (h2 : S44.R_marked) :
    ∀ᵐ w ∂law, ∃ U, P158.Cuts (br w) U ∧ P158.am w.1.1 (P158.Wh (br w) U)ᶜ = 0 := by
  have hC := h1 1 0 one_pos
  have := hC.1
  have := standard_D
  have := standard_fld
  have : StandardBorelSpace S07.RecursiveInput := inferInstanceAs (StandardBorelSpace (S05.D × Fld dWin × (S07.Node → ℝ)))
  have : StandardBorelSpace ST3.LoopCollection := P39.collection_standardBorel
  let p : Inp → Prop := fun v => ∃ U, P158.Cuts (S44.branchInField (S07.freshMarked v.1 v.2.1) 0 v.2.2) U ∧
    P158.am v.1 (P158.Wh (S44.branchInField (S07.freshMarked v.1 v.2.1) 0 v.2.2) U)ᶜ = 0
  have h3 : ∀ᵐ x ∂S07.recursiveCoupling 1 0, p (rootInp x) := by
    filter_upwards [P158.full_ae one_pos (h2 1 0 one_pos) hC.2.1] with x hx
    obtain ⟨-, U, hU, h0⟩ := hx.2 [] _ rfl
    exact ⟨U, hU, h0⟩
  have h4 := MoT.S34J1.ae_map' meas_root h3
  rw [root_law hC.2.1] at h4
  exact pres_inp.quasiMeasurePreserving.ae h4

/-- **`P650.Gap6`**: the place of the pieces. -/
theorem Gap6_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_dense) (h3 : CriticalFK.S44.Q17_clock)
    (h4 : CriticalFK.S44.R_coupling) (h5 : CriticalFK.S44.R_marked) : CriticalFK.P650.Gap6 := by
  intro _ _
  have hs := ae_mix fun ρ hρ => P472.ae_smp h1 P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) h2 h3 hρ
  filter_upwards [hs, area_ae h4 h5] with w ⟨h, g, S, hg⟩ ⟨U, hU, h0⟩
  have e : br w = S07.cutReadout 2 ((smp w).1, g) := P472.same_run hg
  obtain ⟨a, b, c⟩ := placed_three S e
  exact ⟨a, b, c, placed_rest (e ▸ S.matched) hU h0⟩

end CriticalFK.P1722

#print axioms CriticalFK.P1722.Gap6_of
