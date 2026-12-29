import CriticalFK.P475Locl
import IGBlueprint.Lib.N11_4StrokesDown

/-! P475: **the field of the critical disk through an inert random map**, on the space of rooted disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real unitInterval
namespace CriticalFK.P475
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S06 CriticalFK.P126 CriticalFK.P155

variable {E : Type} [MeasurableSpace E]

/-- A field on the samples which is a function `g` of the image point: the law of `g`, and `g` is measurable. -/
theorem push_law {Om W T : Type} [MeasurableSpace Om] [MeasurableSpace W] [MeasurableSpace T] [StandardBorelSpace Om] [StandardBorelSpace W]
    [StandardBorelSpace T] [Nonempty T] {P : Measure Om} [IsFiniteMeasure P]
    {m : Om → W} (mm : Measurable m) {M N : Set W} (mM : MeasurableSet M) (hMN : M ⊆ N) (hNM : ∀ᵐ w ∂P.map m, w ∈ N → w ∈ M) {G : Om → T}
    (mG : Measurable G) {g : W → T} (h : ∀ o, m o ∈ M → G o = g (m o)) :
    AEMeasurable g ((P.map m).restrict N) ∧ ((P.map m).restrict N).map g = (P.restrict (m ⁻¹' M)).map G := by
  have e1 : (P.map m).restrict N = (P.restrict (m ⁻¹' M)).map m := by
    rw [← Measure.restrict_map mm mM]
    exact Measure.restrict_congr_set (hNM.mono fun w hw => propext ⟨hw, fun h => hMN h⟩)
  have e2 : G =ᵐ[P.restrict (m ⁻¹' M)] fun o => g (m o) := (ae_restrict_iff' (mm mM)).2 (ae_of_all _ h)
  have h1 : AEMeasurable g ((P.restrict (m ⁻¹' M)).map m) :=
    IGBlueprint.Lib.N11_4Strokes.aemeasurable_of_comp mm.aemeasurable mG.aemeasurable e2
  rw [e1]
  refine ⟨h1, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h1 mm.aemeasurable]
  exact (Measure.map_congr e2).symm

/-- The samples behind a rooted disk and an independent datum. -/
abbrev nP (η : Measure E) : Measure ((StripNoise × I) × E) := (stripNoiseLaw.prod (volume : Measure I)).prod η

theorem rooted_meas {s : ℝ} (hs : 0 < s) {lab : FiniteMeasure ℂ → I → ℂ} (mlab : Measurable (Function.uncurry lab)) :
    Measurable (rooted (E := E) s lab) :=
  ((((meas_stOf hs).comp measurable_fst).prodMk (mlab.comp (((meas_stOf hs).comp measurable_fst).snd.snd.prodMk measurable_snd))).comp
    measurable_fst).prodMk measurable_snd

theorem rooted_law {s : ℝ} (hs : 0 < s) {lab : FiniteMeasure ℂ → I → ℂ} (mlab : Measurable (Function.uncurry lab))
    (hlab : (stripNoiseLaw.prod (volume : Measure I)).map (fun p => (stOf s p.1, lab (stOf s p.1).2.2 p.2)) = S05.K 2 s)
    {η : Measure E} [IsProbabilityMeasure η] : (nP η).map (rooted s lab) = (S05.K 2 s).prod η := by
  have mm₀ : Measurable fun p : StripNoise × I => (stOf s p.1, lab (stOf s p.1).2.2 p.2) :=
    ((meas_stOf hs).comp measurable_fst).prodMk (mlab.comp (((meas_stOf hs).comp measurable_fst).snd.snd.prodMk measurable_snd))
  have pk : IsProbabilityMeasure (S05.K 2 s) := by rw [← hlab]; exact (Measure.isProbabilityMeasure_map_iff mm₀.aemeasurable).2 inferInstance
  have := Measure.map_prod_map (stripNoiseLaw.prod (volume : Measure I)) η mm₀ measurable_id
  rw [Measure.map_id, hlab] at this
  exact this.symm

open Classical in
/-- The map, continued by the identity. -/
def extM {W : Type} (M : Set W) (F : W → ℂ → ℂ) (w : W) : ℂ → ℂ := if w ∈ M then F w else id

theorem extM_eq {W : Type} {M : Set W} {F : W → ℂ → ℂ} {w : W} (h : w ∈ M) : extM M F w = F w := ite_eq_left h

theorem extM_conf {W : Type} {M : Set W} {F : W → ℂ → ℂ} (hF : ∀ w ∈ M, Conf (F w) dWin dWin) (w : W) : Conf (extM M F w) dWin dWin := by
  by_cases h : w ∈ M
  · rw [extM_eq h]; exact hF _ h
  · have e : extM M F w = id := ite_eq_right h
    rw [e]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem extM_meas {W : Type} [MeasurableSpace W] {M : Set W} {F : W → ℂ → ℂ} {z : ℂ}
    (h : Measurable fun w => M.indicator (fun w => F w z) w + Mᶜ.indicator (fun _ => id z) w) : Measurable fun w => extM M F w z := by
  have e : (fun w => extM M F w z) = fun w => M.indicator (fun w => F w z) w + Mᶜ.indicator (fun _ => id z) w := by
    funext w
    by_cases h : w ∈ M <;> simp [extM, h]
  rw [e]; exact h

theorem meas_toS : Measurable toS := by unfold toS uncayley; exact Complex.measurable_log.comp (by fun_prop)

theorem std_disk [StandardBorelSpace E] : StandardBorelSpace (S05.D × E) := by
  have a1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have a2 : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _
  exact inferInstanceAs (StandardBorelSpace (((StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ) × E))

/-- The field on the samples. -/
def nG (s : ℝ) (H : (StripNoise × I) × E → ℂ → ℂ) (o : (StripNoise × I) × E) : Fld dWin := chg 2 dWin (toS ∘ H o) (S04.diskField 2 s o.1.1)

theorem chg_meas {T : Type} [MeasurableSpace T] {V W : Window} {f : T → ℂ → ℂ} (hf : ∀ o, Conf (f o) V W)
    (mf : ∀ z ∈ points V, Measurable fun o => f o z) {h : T → Fld W} (mh : Measurable h) : Measurable fun o => chg 2 V (f o) (h o) :=
  (S05M6.measurable_chg_family 2 hf mf).comp (mh.prodMk measurable_id)

theorem nG_meas {s : ℝ} (hs : 0 < s) {H : (StripNoise × I) × E → ℂ → ℂ} (hH : ∀ o, Conf (H o) dWin dWin)
    (mH : ∀ z ∈ points dWin, Measurable fun o => H o z) : Measurable (nG s H) := by
  have h1 : ∀ o, Conf (toS ∘ H o) dWin quantumStrip := fun o => conf_toS.comp (hH o)
  have h2 : ∀ z ∈ points dWin, Measurable fun o => (toS ∘ H o) z := fun z hz => meas_toS.comp (mH z hz)
  have h3 : Measurable fun o : (StripNoise × I) × E => S04.diskField 2 s o.1.1 := (meas_field hs).comp measurable_fst.fst
  unfold nG
  exact chg_meas h1 h2 h3

/-- The noise version for a map read from the rooted disk. -/
theorem loc_rooted {s : ℝ} (hs : 0 < s) [StandardBorelSpace E] {η : Measure E} [IsProbabilityMeasure η] {F : S05.D × E → ℂ → ℂ}
    {N A M : Set (S05.D × E)} (hF : ∀ w ∈ N, Conf (F w) dWin dWin) (hI : Inert F N A) (mM : MeasurableSet M) (hMN : M ⊆ N)
    (mFM : ∀ z ∈ points dWin, Measurable fun w => extM M F w z) {lab : FiniteMeasure ℂ → I → ℂ} (mm : Measurable (rooted (E := E) s lab))
    (h0 : ∀ᵐ o ∂nP η, rooted s lab o ∈ A ∧ (rooted s lab o ∈ N → rooted s lab o ∈ M)) :
    LocGFF dWin (((nP η).restrict (rooted s lab ⁻¹' M)).map (nG s fun o => extM M F (rooted s lab o))) := by
  have neE : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact IsProbabilityMeasure.ne_zero η (Measure.eq_zero_of_isEmpty η)
  have hc : ∀ w, Conf (extM M F w) dWin dWin := extM_conf fun w hw => hF w (hMN hw)
  refine loc_noise hs (η := η) (Fs := fun o => toS ∘ extM M F (rooted s lab o)) (fun o => conf_toS.comp (hc _))
    (fun z hz => meas_toS.comp ((mFM z hz).comp mm)) (M' := rooted s lab ⁻¹' M) (mm mM) h0 fun c ρ hcb o o' h h1 h2 h3 h4 => ?_
  have h3' : rooted s lab o ∈ M := h3
  rw [extM_eq h3'] at h4
  obtain ⟨h6, h7⟩ := seen_swap hF hI hcb h h1.1 (hMN h3') h4
  have h8 : rooted s lab o' ∈ M := h2.2 h6
  refine ⟨h8, ?_⟩
  rw [extM_eq h3', extM_eq h8]
  exact fun z hz => congrArg toS (h7 hz)

/-- **The field through an inert random map** is locally free, and measurable. -/
theorem loc_master {s : ℝ} (hs : 0 < s) [StandardBorelSpace E] {η : Measure E}
    [IsProbabilityMeasure η] {F : S05.D × E → ℂ → ℂ} {N A : Set (S05.D × E)} (mN : NullMeasurableSet N ((S05.K 2 s).prod η))
    (mF : ∀ z ∈ points dWin, AEMeasurable (fun w => F w z) (((S05.K 2 s).prod η).restrict N)) (hF : ∀ w ∈ N, Conf (F w) dWin dWin)
    (hA : ∀ᵐ w ∂(S05.K 2 s).prod η, w ∈ A) (hI : Inert F N A) :
    AEMeasurable (fun w : S05.D × E => chg 2 dWin (F w) (unitField 2 w.1.1)) (((S05.K 2 s).prod η).restrict N) ∧
      LocGFF dWin ((((S05.K 2 s).prod η).restrict N).map fun w => chg 2 dWin (F w) (unitField 2 w.1.1)) := by
  obtain ⟨lab, mlab, hlab⟩ := root_rep hs
  obtain ⟨M, mM, hMN, hNM, mFM⟩ := borel_version mN mF hF
  have mm := rooted_meas (E := E) hs mlab
  have hP := rooted_law hs mlab hlab (η := η)
  rw [← hP] at hNM hA ⊢
  have mX : ∀ z ∈ points dWin, Measurable fun w => extM M F w z := fun z hz => extM_meas (mFM id z hz)
  have T := loc_rooted hs hF hI mM hMN mX mm (ae_of_ae_map mm.aemeasurable (hA.and hNM))
  have mG := nG_meas hs (H := fun o => extM M F (rooted (E := E) s lab o)) (fun o => extM_conf (fun w hw => hF w (hMN hw)) _) fun z hz => (mX z hz).comp mm
  have a := std_disk (E := E)
  have b : StandardBorelSpace ((StripNoise × I) × E) := std_sample
  have c' : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨k1, k2⟩ := push_law (P := nP η) (g := fun w : S05.D × E => chg 2 dWin (F w) (unitField 2 w.1.1)) mm mM hMN hNM mG fun o h => by
    show chg 2 dWin (toS ∘ extM M F _) _ = chg 2 dWin (F _) (chg 2 dWin toS (S04.diskField 2 s o.1.1))
    rw [extM_eq h, chg_comp 2 conf_toS (hF _ (hMN h))]
  exact ⟨k1, by rw [k2]; exact T⟩

end CriticalFK.P475
