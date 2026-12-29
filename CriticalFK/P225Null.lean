import CriticalFK.P225Reader
import CriticalFK.P225Tail
import IGBlueprint.Lib.N36_3NullAnalytic

/-!
# P225: almost every observed field is the field of a good sample

`Seen S O`: the pairs of a word code and a field in the region which come from a good sample. `null_obs`: for one code and one chart
after the cut, almost every field after the cut is seen through the coordinate change as a field of a good sample.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11

/-- The codes and observed fields of the good samples. -/
def Seen (S : Set (WCode × HField)) (O : Set ℂ) : Set (WCode × Fld (win (Wr O))) :=
  (fun x : WCode × HField => (x.1, restrictField (win (Wr O)) x.2)) '' S

variable {S : Set (WCode × HField)} {O O' : Set ℂ}

theorem win_le (hO : IsOpen O) : win (Wr O) ≤ hWin := fun _ hz => (Wr_sub ((win_eq (Wr_open hO)).subset hz)).1

theorem null_image {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {F : X → Y}
    (hF : Measurable F) {A : Set X} (hA : MeasurableSet A) (μ : Measure Y) [IsFiniteMeasure μ] : NullMeasurableSet (F '' A) μ := by
  let _ := upgradeStandardBorel Y
  exact N36_3.nullMeasurableSet_of_analytic μ (hA.analyticSet_image hF)

theorem seen_null (hS : MeasurableSet S) (hO : IsOpen O) (μ : Measure (WCode × Fld (win (Wr O)))) [IsFiniteMeasure μ] :
    NullMeasurableSet (Seen S O) μ :=
  null_image (measurable_fst.prodMk ((N2_3R.measurable_restrictField (win_le hO)).comp measurable_snd)) hS μ

theorem null_obs (hS : MeasurableSet S) (hfull : ∀ b : WCode, b.valid → ∀ᵐ h ∂(tw b).field 4, (b, h) ∈ S) (hO : IsOpen O) (hO' : IsOpen O')
    (h0 : (0 : ℂ) ∈ O) (hb : Bornology.IsBounded O) (h : closure O ⊆ O') {φ ψ : SphereMap} {D R : Region} (C : Chg φ ψ D R (Wr O') (Jr O'))
    {T : ProtectionCode} (hw : ∀ s, 0 < T.flankWidth s) {u : Word} (hDM : Chg.DM φ ψ (Wr O') (Jr O') T.word u) :
    ∀ᵐ g ∂u.field 4, (bc T, pullAdd (win (Wr O)) (mv φ ψ (Wr O')) (fun _ => 0) g) ∈ Seen S O := by
  have hb' := bc_valid hw
  have hl := tw_legal hb'
  have hEq := (abs_cont hO hO' h0 hb h C hDM (by rw [word_bc]; exact hl.1))
  rw [word_bc] at hEq
  have e2 : points (win (Wr O)) = Wr O := win_eq (Wr_open hO)
  have hsub := (inner hO' h).1
  have mr : Measurable (restrictField (win (Wr O)) : HField → Fld (win (Wr O))) := N2_3R.measurable_restrictField (win_le hO)
  have ma : Measurable (pullAdd (win (Wr O)) (mv φ ψ (Wr O')) (fun _ => 0) : HField → Fld (win (Wr O))) :=
    P226.measurable_pullAdd (U := hWin) (V := win (Wr O)) (by rw [e2]; exact C.mv_diff.mono hsub) (by rw [e2]; exact C.mv_inj.mono hsub)
      (by rw [e2]; exact C.mv_maps.mono_left hsub) continuousOn_const
  let A : Set (Fld (win (Wr O))) := {o | (bc T, o) ∈ Seen S O}
  have : IsProbabilityMeasure ((tw (bc T)).field 4) := N7_1F.isProb_word 4 _
  have hA : NullMeasurableSet Aᶜ (((tw (bc T)).field 4).map (restrictField (win (Wr O)))) := by
    refine NullMeasurableSet.compl ?_
    have e : A = restrictField (win (Wr O)) '' {h : HField | (bc T, h) ∈ S} := by
      ext o
      constructor
      · rintro ⟨⟨b, h⟩, hx, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨h, hx, rfl⟩
      · rintro ⟨h, hx, rfl⟩; exact ⟨(bc T, h), hx, rfl⟩
    rw [e]
    exact null_image mr (measurable_prodMk_left hS) _
  have h1 : (((tw (bc T)).field 4).map (restrictField (win (Wr O)))) Aᶜ = 0 := by
    rw [Measure.map_apply₀ mr.aemeasurable hA]
    refine measure_mono_null (fun h hh hs => hh ⟨(bc T, h), hs, rfl⟩) (ae_iff.1 (hfull _ hb'))
  have h2 := hEq.1 h1
  exact ae_of_ae_map ma.aemeasurable (show ∀ᵐ o ∂_, o ∈ A from h2)

end CriticalFK.P225
