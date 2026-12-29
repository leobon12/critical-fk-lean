import CriticalFK.P467Ker

/-! P467, part 23: **`S44.Q14_link`**: the marked critical disks with an independent field are the pair of `duoLaw`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- A measurable version of `duoOf`. -/
def duoVer (c : ℝ) (w : S05.MarkedD × Fld dWin) : Duo :=
  (dver w.1, chordField c (P463.mk (w.1.1.2, w.1.2)).1 (P463.mk (w.1.1.2, w.1.2)).2 w.2)

theorem measurable_duoVer (c : ℝ) : Measurable (duoVer c) :=
  (measurable_dver.comp measurable_fst).prodMk (P463.measurable_chordMk.comp
    (f := fun w : S05.MarkedD × Fld dWin => ((c, w.1.1.2, w.1.2, w.2) : ℝ × ℂ × ℂ × Fld dWin)) (by fun_prop))

theorem duo_ver (c : ℝ) {w : S05.MarkedD × Fld dWin} (h : GoodMarks w.1.1.2 w.1.2) : duoOf c w = duoVer c w :=
  Prod.ext (df_ver h) (P463.chord_mk (q := (w.1.1.2, w.1.2)) h c w.2).symm

theorem Q14_link_of : CriticalFK.S44.Q14_link := by
  intro c
  have hP := P463.levelLaw_prob c
  have key : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ w ∂S07.signedInputLaw z c, P110.Marks w.1.1.2 w.1.2 ∧
      len 2 .right (df w.1) = ENNReal.ofReal z.1 ∧ len 2 .left (df w.1) = ENNReal.ofReal z.2 := fun z hz => by
    have := P463.J_finite z
    exact (Measure.quasiMeasurePreserving_fst (μ := S05.J 2 z) (ν := S44.levelLaw c)).ae (df_lens hz)
  refine ⟨fun z hz => ⟨⟨duoVer c, measurable_duoVer c, (key z hz).mono fun w hw => duo_ver c ⟨hw.1.hx, hw.1.hb, hw.1.ne⟩⟩,
    (key z hz).mono fun w hw => hw.2⟩, fun F mF hF => ?_⟩
  let ν : Measure HField := gffLaw hWin fun _ => 0
  have hν : ν = (heights 0 0).law := (const_law 0).symm
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  let Ψ : HField → ℝ≥0∞ := fun h => ∫⁻ ψ, F (h, ψ) ∂ν
  have mΨ : Measurable Ψ := mF.lintegral_prod_right'
  have iΨ : ∀ a : ℝ, 0 < a → ∀ h, Ψ (dl a h) = Ψ h := fun a ha h => mean_dl mF hF (fun a ha => by rw [hν]; exact const_dp 0 ha) ha h
  have e1 : ∫⁻ x, F x ∂duoLaw = ∫⁻ h, Ψ h ∂D2 := lintegral_prod _ mF.aemeasurable
  have e2 : ∀ z ∈ F04.positiveQuadrant, ∫⁻ w, F (duoOf c w) ∂S07.signedInputLaw z c = ∫⁻ d, Ψ (markedField 2 d) ∂S05.J 2 z := fun z hz => by
    have := P463.J_finite z
    have h1 : ∫⁻ w, F (duoOf c w) ∂S07.signedInputLaw z c = ∫⁻ w, F (duoVer c w) ∂(S05.J 2 z).prod (S44.levelLaw c) :=
      lintegral_congr_ae ((key z hz).mono fun w hw => by simp only [duo_ver c ⟨hw.1.hx, hw.1.hb, hw.1.ne⟩])
    rw [h1]
    refine (lintegral_prod (fun w : S05.MarkedD × Fld dWin => F (duoVer c w)) (mF.comp (measurable_duoVer c)).aemeasurable).trans ?_
    refine lintegral_congr_ae ((df_lens hz).mono fun d hd => ?_)
    have hg : GoodMarks d.1.2 d.2 := ⟨hd.1.hx, hd.1.hb, hd.1.ne⟩
    obtain ⟨a, ha, e⟩ := (df_moved hd.1).2
    have h3 : ∫⁻ ψ, F (duoVer c (d, ψ)) ∂S44.levelLaw c = Ψ (df d) := by
      show _ = ∫⁻ ψ, F (df d, ψ) ∂ν
      rw [show ν = (S44.levelLaw c).map (chordField c d.1.2 d.2) from (P463.map_chord c hg).symm,
        lintegral_map (f := fun ψ : HField => F (df d, ψ)) (mF.comp measurable_prodMk_left) (P463.measurable_chord c hg)]
      exact lintegral_congr fun ψ => by rw [← duo_ver c (w := (d, ψ)) hg]; rfl
    simp only [h3, e, iΨ a ha]
  rw [e1, q3_fun mΨ iΨ, setLIntegral_congr_fun (show MeasurableSet F04.positiveQuadrant from (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)) (fun z hz => by rw [e2 z hz])]
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := Measure.measurePreserving_swap
  have hq : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' F04.positiveQuadrant = quadrant := by ext p; exact and_comm
  have h5 := hs.setLIntegral_comp_preimage_emb (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
    (fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) * ∫⁻ d, Ψ (markedField 2 d) ∂S05.J 2 z) F04.positiveQuadrant
  rw [hq] at h5
  rw [← h5]
  exact lintegral_congr fun p => by simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2]; rfl

end CriticalFK.P467
