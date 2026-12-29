import CriticalFK.P302VarEvo
import CriticalFK.P302VarMeas
import CriticalFK.P302WeldPair
import CriticalFK.P300Box
import CriticalFK.P300Area
import CriticalFK.S41
import IGBlueprint.Lib.N7_4FinYCD
import IGBlueprint.Lib.N5_2Ready

/-!
# P302: the four chords are removable, without an estimate for crossings

`linesRemovable : S41.LinesRemovable`, no hypotheses: neither `S45.Tortuous` nor `S45.ReturnPast` nor `S45.FreeStrands`
is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal NNReal

namespace CriticalFK.P302

open InteractingSLE

theorem ae_tc {w : Word} (hw : w.legal) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) :
    ∀ᵐ c ∂chordal 4 w, TC K c := by
  have h4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
  obtain ⟨e, X, hR, hX, hmap⟩ : IsStageLaw 4 w (stageLaw 4 w) :=
    Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw four_pos hw.1)
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
    have h1 := Lib.N6_3.ae_life_legal (k := 4) four_pos hw
    rw [← hmap] at h1
    exact ae_of_ae_map hX h1
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
    have h1 := Lib.N7_4Fin.ae_inj_ord h4 (Lib.N5_2.ready_of_legal hw)
    rw [← hmap] at h1
    exact ae_of_ae_map hX h1
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  have := hEv.1
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [hmap]; exact Lib.PathMeasurable.aemeasurable_path four_pos hw.1
  have e2 : chordal 4 w = e.law.map (Stage.path ∘ X) := by
    show (stageLaw 4 w).map Stage.path = _
    rw [← hmap, AEMeasurable.map_map_of_aemeasurable hpath hX]
  have hsimple : ∀ᵐ ω ∂e.law, (X ω).path.Simple := by
    have h1 := Lib.N7_4.ae_simple_halfChord_legal h4 hw
    rw [e2] at h1
    exact (ae_of_ae_map (hpath.comp_aemeasurable hX) h1).mono fun _ h => h.1
  rw [e2, ae_map_iff (hpath.comp_aemeasurable hX) (measurableSet_setOfPred.2 (measurable_tc hK))]
  filter_upwards [ae_cnt_evolution hEv.2, hae, hlife, hinj, hsimple] with ω hd hfg hl hi hs
  obtain ⟨T, hT⟩ := P300.exists_time hfg.2 hl hK hKH
  refine tc_of_cnt hs hK (Cnt.mono (hd (X ω).η hfg.2.1 T (lt_of_lt_of_eq ENNReal.coe_lt_top hl.symm)
    (hi.mono fun t _ => ?_) K hK hKH) hT)
  show (t : ℝ≥0∞) ≤ (X ω).life
  rw [hl]; exact le_top

/-- **The count for every chord at 4 with a legal word.** -/
theorem ae_count {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal 4 w, Count IGBlueprint.H c.finiteTrace := by
  have h4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
  filter_upwards [ae_all_iff.2 fun j => ae_tc hw (P300.isCompact_exh j) (P300.exh_subset j),
    Lib.N7_4.ae_simple_halfChord_legal h4 hw] with c hc hs K hKH hK
  obtain ⟨j, hj⟩ := P300.exists_exh hK hKH
  obtain ⟨C, D₀, hD₀, h⟩ := (cnt_of_tc hs.1 (hc j)).mono (inter_subset_inter_right _ hj)
  exact ⟨15 / 8, ⟨by norm_num, by norm_num⟩, C, D₀, hD₀, h⟩

/-- **The four chords are nice.** -/
theorem ae_nice {l r : ℝ} (hl : S47.Weight l) (hr : S47.Weight r) : ∀ᵐ c ∂adjLaw 4 l r, Nice c.finiteTrace := by
  have hw := P300.weight_legal hl hr
  filter_upwards [ae_count hw, P300.ae_boxDim hw, Lib.N7_4.ae_simple_halfChord_legal ⟨by norm_num, le_rfl⟩ hw] with c h1 h2 h3
  exact ⟨⟨c, h3.1, h3.2, rfl⟩, P300.areaOfDim _ _ QuantumZipper.isOpen_H h2, h1⟩

/-- **`S41.LinesRemovable`**, no hypotheses. -/
theorem linesRemovable : CriticalFK.S41.LinesRemovable := by
  have g : ∀ ρL ρR : ℝ, S41.Force ρL → S41.Force ρR → ∀ᵐ c ∂adjLaw 4 ρL ρR, c.finiteTrace ∈ {t | Nice t} :=
    fun ρL ρR hL hR => ae_nice hL.symm hR.symm
  refine ⟨{t | Nice t}, remClass, g, fun back t => ?_⟩
  rw [S41.lineLaw_eq]
  cases t
  · exact g (-1) 0 (Or.inr rfl) (Or.inl rfl)
  · exact g 0 (-1) (Or.inl rfl) (Or.inr rfl)

end CriticalFK.P302
