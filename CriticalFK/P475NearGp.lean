import CriticalFK.P475NearGood
import CriticalFK.P475Geom

/-! P475: **almost all inputs near the critical disks are good** (`Gp`), and their remaining disk is regular at a time which is read from the length
path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular)
open S44 (levelLaw critLaw signedSample cutLaw cutMix SplitLaw)
open P231 (mv gm)

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

/-- The remaining disk at the time `τ` is regular. -/
def Pok (b : ℝ) (τ : E → ℝ≥0) (d : S05.D) (u : ℝ) (J : Fld dWin) : Prop :=
  (τ (br b d u J).exploration : ℝ≥0∞) < (br b d u J).exploration.lifetime →
    OA (rem (freshMarked d u) (gm b (freshMarked d u) J) (τ (br b d u J).exploration)).1

variable {θ : DiskAut} {b u : ℝ} {d d' : S05.D} {J : Fld dWin} {τ : E → ℝ≥0} {past : MeasurableSpace E}

theorem Pok.move (hL : LengthReadoutTwo) (H : Pst τ past) (g1 : Gp b d u J) (g2 : Gp b d' u (mv θ J)) (r : Rel θ d d') (h : Pok b τ d u J) :
    Pok b τ d' u (mv θ J) := by
  obtain ⟨e1, e2⟩ := g1.gg.same_path hL g2.gg r
  intro hl
  have et := H.time _ _ e2
  rw [← et, ← e1] at hl
  rw [← et]
  exact (g1.gg.rtw g2.gg r).regular (h hl)

omit [IsFiniteMeasure μ] in
/-- **Almost all inputs are good.** -/
theorem near_gp (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) (b : ℝ) (H : Pst τ past)
    (hf : ∀ᵐ q ∂ρ.prod un, MarkedFactorizationOn 2 (cutLaw (sp q)) (fun p => (cutReadout 2 p).exploration) τ past) :
    ∀ᵐ w ∂μ.prod (un.prod (levelLaw b)), Gp b w.1 w.2.1 w.2.2 ∧ Pok b τ w.1 w.2.1 w.2.2 := by
  have := level_prob b
  obtain ⟨R, mR, R1, R2⟩ := exists_goodQuad I.tv I.trunk I.map I.tour I.transport
  have mf : Measurable fun w : S05.D × (ℝ × Fld dWin) => freshMarked w.1 w.2.1 := P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)
  have m0 : Measurable fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin) := mf.prodMk measurable_snd.snd
  have mq : Measurable fun w : S05.D × (ℝ × Fld dWin) => (b, w.1.2, (freshMarked w.1 w.2.1).2, w.2.2) :=
    measurable_const.prodMk (measurable_fst.snd.prodMk (mf.snd.prodMk measurable_snd.snd))
  let N : Set (S05.D × (ℝ × Fld dWin)) := {w | w.2.1 ∈ Ioo (0 : ℝ) 1} ∩ {w | (b, w.1.2, (freshMarked w.1 w.2.1).2, w.2.2) ∈ R}
  have mN : MeasurableSet N := (measurable_snd.fst measurableSet_Ioo).inter (mq mR)
  have hN : ∀ d, OK d → ∀ᵐ v ∂un.prod (levelLaw b), (d, v) ∈ N := fun d hd => by
    have m1 : MeasurableSet {v : ℝ × Fld dWin | (d, v) ∈ N} := measurable_prodMk_left mN
    refine (Measure.ae_prod_iff_ae_ae m1).2 (un_ae.mono fun u hu => ?_)
    exact (R1 b _ _ (ok_marks hd hu)).mono fun J hJ => ⟨hu, hJ⟩
  have gd : ∀ d u J, OK d → (d, u, J) ∈ N → u ∈ Ioo (0 : ℝ) 1 ∧ Gd b d J u := fun d u J hd h =>
    ⟨h.1, R2 _ _ _ _ (ok_marks hd h.1) h.2⟩
  have hi : ∀ d d' θ u J, OK d → OK d' → Rel θ d d' → (d, u, J) ∈ N → (d', u, mv θ J) ∈ N → (Gp b d u J ∧ Pok b τ d u J) →
      Gp b d' u (mv θ J) ∧ Pok b τ d' u (mv θ J) := by
    intro d d' θ u J h h' r n1 n2 hP
    have g := hP.1.move hL h' (gd _ _ _ h' n2).2 r
    exact ⟨g, hP.2.move hL H hP.1 g r⟩
  refine (near_joint (P := fun d u J => Gp b d u J ∧ Pok b τ d u J) hρ hn b mN hN hi ?_).mono fun w h => h.2.2
  -- the critical disks
  obtain ⟨ρ', f1, f2, f3⟩ := kids_null I.tv I.trunk I.map I.tour I.transport I.cut hρ
  obtain ⟨T, hT, T0, T1⟩ := exists_tstOA
  have hT' : ∀ᵐ d ∂ρ'.bind (S05.K 2), T d = 0 :=
    P11.ae_bind_of_measurable (P := ρ') meas_K.aemeasurable (measurableSet_eq_fun hT.meas measurable_const) (f2.mono fun l hl => T0 l hl)
  have pull : ∀ {q : Cs → Prop}, (∀ᵐ p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw, q p) →
      ∀ᵐ w ∂(ρ.bind (S05.K 2)).prod (un.prod (levelLaw b)), q (signedSample b (freshMarked w.1 w.2.1, w.2.2)) := fun h =>
    ae_pull m0 (fresh_map _ b) (ae_pull (sample_meas I.transport b) (sample_law I.transport b _ (mkd_marks (ae_OK_bind hρ))) h)
  have a1 := ae_pull m0 (fresh_map _ b) (f3 _ (near_mix hρ) b _ hT hT')
  have a2 := pull (ae_mixed hρ hc)
  have a3 := pull (mix_rest I.map I.cut hc hρ hT T0)
  have a4 := pull (mix_post I.map I.cut hc hρ H hf hT T0)
  have hO : ∀ᵐ w ∂(ρ.bind (S05.K 2)).prod (un.prod (levelLaw b)), OA w.1 := Measure.quasiMeasurePreserving_fst.ae (ae_OA_bind hρ)
  have hNN : ∀ᵐ w ∂(ρ.bind (S05.K 2)).prod (un.prod (levelLaw b)), w ∈ N :=
    (Measure.ae_prod_iff_ae_ae mN).2 ((ae_OK_bind hρ).mono fun d hd => hN d hd)
  filter_upwards [a1, a2, a3, a4, hO, hNN] with w b1 b2 b3 b4 b5 b6
  obtain ⟨hu, g⟩ := gd _ _ _ b5.ok b6
  refine ⟨⟨⟨b5, hu, g, fun n ch hc => T1 _ (kid_form hc) (b1 n ch hc).2, ?_⟩, b2.2.2.1, b2.1⟩, fun hl => ?_⟩
  · filter_upwards [b3] with t h ht hl
    exact T1 _ (rem_form _ _ _) ((ite_eq_left hl).symm.trans (h ht))
  · exact T1 _ (rem_form _ _ _) ((ite_eq_left hl).symm.trans b4)

omit [IsFiniteMeasure μ] in
/-- The version without a time. -/
theorem near_gp0 (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) (b : ℝ) :
    ∀ᵐ w ∂μ.prod (un.prod (levelLaw b)), Gp b w.1 w.2.1 w.2.2 :=
  (near_gp I hc hL hρ hn b (pst_const 0) ((mix_ae hρ).mono fun q hq => (I.cut q.1 q.2 hq.1 hq.2.1 hq.2.2).2.1.2.2.2.2.1 0)).mono fun _ h => h.1

end CriticalFK.P475
