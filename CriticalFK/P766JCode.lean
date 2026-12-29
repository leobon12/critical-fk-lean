import CriticalFK.P766JDefs
import CriticalFK.P767Code

/-! P766: measurability of the path `jumpReadout` passes from the field samples to the law of the cut; copies of lemmas of `P767Code`. -/

set_option autoImplicit false
noncomputable section
namespace CriticalFK.P766.J
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open S44 P469 CriticalFK.P767

def readPath (p : S07.CutSample) : S07.CornerPath := S07.branchPath (cutReadout 2 p)

/-- Trunk, clock and completion times of the raw geometry are not read. -/
theorem readPath_strip (p : S07.CutSample) :
    readPath p = readPath (p.1, { p.2 with
      trunk := fun _ => 0, clock := fun _ => 0, complete := fun _ => 0 }) := rfl

theorem readPath_eq_of_code {p q : S07.CutSample} (hp : Steady p.2) (hq : Steady q.2)
    (h : code p = code q) : readPath p = readPath q := by
  obtain ⟨d, g⟩ := p
  obtain ⟨d', g'⟩ := q
  have hd : d = d' := congrArg Prod.fst h
  have hv := congrFun (congrArg (fun x : Code => x.2.1) h)
  have he : g.excursion = g'.excursion := congrArg (fun x : Code => x.2.2) h
  have h1 : g.full = g'.full := P105.rational_dense.equalizer hp.1 hq.1
    (funext fun n => congrArg (fun x : ℂ × ℝ × ℝ => x.1) (hv n))
  have h2 : g.driver = g'.driver := P105.rational_dense.equalizer hp.2.2.1 hq.2.2.1
    (funext fun n => congrArg (fun x : ℂ × ℝ × ℝ => x.2.1) (hv n))
  have h3 : g.force = g'.force := P105.rational_dense.equalizer hp.2.2.2 hq.2.2.2
    (funext fun n => congrArg (fun x : ℂ × ℝ × ℝ => x.2.2) (hv n))
  subst hd
  rw [readPath_strip (d, g), readPath_strip (d, g')]
  simp only [h1, h2, h3, he]

/-- The converse of composition with the sample map. -/
theorem aemeasurable_cut {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (h : AEMeasurable (fun w => readPath (signedSample c w)) (S07.signedInputLaw z c)) :
    AEMeasurable readPath (cutLaw z) := by
  have s2 : StandardBorelSpace S05.MarkedD := P155.marked_standard
  have s3 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have s4 : StandardBorelSpace (Option (ℝ≥0 × ℝ≥0)) := Lib.N79_1Std.option_standard
  have : Nonempty S07.CornerPath := ⟨(0, S05.constantLengths 0)⟩
  have : IsProbabilityMeasure (gffLaw dWin (fun _ => c)) := disk_field_probability c
  have : IsProbabilityMeasure (S05.J 2 z) :=
    P101.J_prob P158.l44 (Or.inr rfl) (add_pos hz.1 hz.2) _
  have : IsProbabilityMeasure (S07.signedInputLaw z c) := by
    unfold S07.signedInputLaw; infer_instance
  have hsep : P470.Sep Code := by
    have t1 : StandardBorelSpace (ℕ → ℂ × ℝ × ℝ) := inferInstance
    have t2 : StandardBorelSpace (ℕ → Option (ℝ≥0 × ℝ≥0)) := inferInstance
    exact (P470.Sep.of S05.MarkedD).prod
      ((P470.Sep.of (ℕ → ℂ × ℝ × ℝ)).prod (P470.Sep.of (ℕ → Option (ℝ≥0 × ℝ≥0))))
  obtain ⟨hS, hLaw⟩ := sample_law hz c
  let ψ : Code → S07.CornerPath := fun y =>
    if H : ∃ p : S07.CutSample, Steady p.2 ∧ code p = y then readPath H.choose
    else (0, S05.constantLengths 0)
  have hψ : ∀ p : S07.CutSample, Steady p.2 → readPath p = ψ (code p) := by
    intro p hp
    have H : ∃ q : S07.CutSample, Steady q.2 ∧ code q = code p := ⟨p, hp, rfl⟩
    simp only [ψ, dite_eq_left H]
    exact readPath_eq_of_code hp H.choose_spec.1 H.choose_spec.2.symm
  have hX : Measurable fun w => code (signedSample c w) := measurable_code.comp hS
  obtain ⟨g, hg, hge⟩ := exists_ae_measurable_factor (ψ := ψ) hX h
    (ae_of_all _ fun w => hψ _ (steady_sample c w))
  have h1 : ∀ᵐ w ∂S07.signedInputLaw z c,
      ψ (code (signedSample c w)) = g (code (signedSample c w)) :=
    hge.mono fun w hw => (hψ _ (steady_sample c w)).symm.trans hw
  have h2 : ∀ᵐ y ∂(S07.signedInputLaw z c).map (fun w => code (signedSample c w)),
      ψ y = g y := P470.ae_map_of hsep hX.aemeasurable h1
  have h3 : ∀ᵐ p ∂cutLaw z, ψ (code p) = g (code p) := by
    rw [show (fun w => code (signedSample c w)) = code ∘ signedSample c from rfl,
      ← Measure.map_map measurable_code hS, hLaw] at h2
    exact ae_of_ae_map measurable_code.aemeasurable h2
  have h4 : ∀ᵐ p ∂cutLaw z, Steady p.2 := by
    rw [← hLaw]
    exact (ae_map_iff (p := fun p : S07.CutSample => Steady p.2) hS.aemeasurable
      (measurableSet_steady.preimage measurable_snd)).2 (ae_of_all _ (steady_sample c))
  refine (hg.comp measurable_code).aemeasurable.congr ?_
  filter_upwards [h3, h4] with p h3 h4
  exact ((hψ p h4).trans h3).symm

/-- The readout with the path of the jumps is measurable for the law of the cut. -/
theorem read_cut (hR : CriticalReadout_measurable) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (h : AEMeasurable bR (S07.signedInputLaw z 0)) :
    AEMeasurable (cutReadout 2) (cutLaw z) := by
  have h1 : AEMeasurable (fun w => readPath (signedSample 0 w)) (S07.signedInputLaw z 0) := S07.measurable_branchPath.comp_aemeasurable h
  exact aem_cut (hR z hz).1 (measurable_snd.comp_aemeasurable (aemeasurable_cut hz 0 h1))

end CriticalFK.P766.J
