import CriticalFK.P130Field
import CriticalFK.P130Chains
import CriticalFK.P130Weighted
import CriticalFK.S06StatementsProxyLocal

/-! P130: the two boundary sides of the strip are joined at finite cost, for infinitely many slabs in
each direction, by stationarity of the lateral field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P130
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P120

/-- The local distance on the strip. -/
abbrev LD : StripField → ℂ → ℂ → ℝ≥0∞ := localProxy quantumStrip

theorem strip_conn : IsConnected (points quantumStrip) := by
  have hc : Convex ℝ (points quantumStrip) := by
    intro x hx y hy a b ha hb hab
    have h1 := mem_strip.1 hx; have h2 := mem_strip.1 hy
    refine mem_strip.2 ?_
    have e : (a • x + b • y).im = a * x.im + b * y.im := by simp
    rw [e]
    have := h1.1; have := h1.2; have := h2.1; have := h2.2
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; constructor <;> linarith
    · constructor
      · nlinarith [mul_pos ha h1.1, mul_nonneg hb h2.1.le]
      · nlinarith [mul_pos ha (sub_pos.2 h1.2), mul_nonneg hb (sub_pos.2 h2.2).le]
  exact ⟨⟨_, box_strip (interior_subset (seg_interior (z := mid 0 false) (by simp [mid]) (by
    have := Real.pi_gt_three; simp [mid]; linarith)))⟩, hc.isPreconnected⟩

theorem interior_ae (hP : D4_6_proxy_repaired) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → StripField}
    (hg : Measurable g) (h : LocGFF quantumStrip (P.map g)) :
    ∀ᵐ ω ∂P, InteriorMetric (points quantumStrip) (LD (g ω)) :=
  ae_of_ae_map hg.aemeasurable (hP.2.2.2.2.2.2.2.2.1 quantumStrip _ h strip_conn)

theorem loc_tr (k : ℤ) : LocGFF quantumStrip (stripNoiseLaw.map fun ω => tr k (lat ω)) := by
  rw [law_tr]; exact loc_lat

theorem measurable_trlat (k : ℤ) : Measurable fun ω => tr k (lat ω) := (measurable_tr k).comp measurable_lat

/-- The fields for which all subdivisions of at least `M` pieces are fine. -/
def good (M : ℕ) : Set StripField := {g | ∀ m, M ≤ m → Fine (LD g) m}

theorem measurable_good (hP : D4_6_proxy_repaired) (M : ℕ) : MeasurableSet (good M) := by
  have e : good M = ⋂ m : ℕ, ⋂ _ : M ≤ m, {g | Fine (LD g) m} := by ext g; simp [good]
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurable_fine (hP.2.2.2.2.2.2.2.1 quantumStrip).1 m

theorem frequent (hP : D4_6_proxy_repaired) (κ : ℕ → ℤ) :
    ∀ᵐ ω ∂stripNoiseLaw, ∃ M, ∃ᶠ n in atTop, Fine (LD (tr (κ n) (lat ω))) M := by
  set l : Measure StripField := stripNoiseLaw.map lat with hl
  have : IsProbabilityMeasure l := (Measure.isProbabilityMeasure_map_iff measurable_lat.aemeasurable).2 inferInstance
  have hanti : Antitone fun M => (good M)ᶜ := by
    intro M N h
    exact compl_subset_compl.2 fun g hg m hm => hg m (h.trans hm)
  have h0 : l (⋂ M, (good M)ᶜ) = 0 := by
    have h1 : ∀ᵐ g ∂l, InteriorMetric (points quantumStrip) (LD g) :=
      hP.2.2.2.2.2.2.2.2.1 quantumStrip _ loc_lat strip_conn
    refine measure_mono_null ?_ h1
    intro g hg hm
    obtain ⟨M, hM⟩ := eventually_atTop.1 (fine_eventually hm)
    exact mem_iInter.1 hg M hM
  have h1 : ⨅ M, l (good M)ᶜ = 0 := by
    rw [← hanti.measure_iInter (fun M => (measurable_good hP M).compl.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact h0
  have key : ∀ M, stripNoiseLaw {ω | ∀ᶠ n in atTop, tr (κ n) (lat ω) ∈ (good M)ᶜ} ≤ l (good M)ᶜ := by
    intro M
    set B : ℕ → Set StripNoise := fun N => {ω | ∀ n ≥ N, tr (κ n) (lat ω) ∈ (good M)ᶜ}
    have e : {ω | ∀ᶠ n in atTop, tr (κ n) (lat ω) ∈ (good M)ᶜ} = ⋃ N, B N := by
      ext ω; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, B]
    have hmono : Monotone B := fun N N' h ω hω n hn => hω n (h.trans hn)
    rw [e, hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    calc stripNoiseLaw (B N) ≤ stripNoiseLaw ((fun ω => tr (κ N) (lat ω)) ⁻¹' (good M)ᶜ) :=
          measure_mono fun ω hω => hω N le_rfl
      _ = l (good M)ᶜ := by
          rw [← Measure.map_apply (measurable_trlat _) (measurable_good hP M).compl, law_tr]
  have h2 : stripNoiseLaw {ω | ∀ M, ∀ᶠ n in atTop, tr (κ n) (lat ω) ∈ (good M)ᶜ} = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← h1]
    refine le_iInf fun M => le_trans (measure_mono ?_) (key M)
    intro ω hω
    exact (show ∀ M, ∀ᶠ n in atTop, tr (κ n) (lat ω) ∈ (good M)ᶜ from hω) M
  have h3 : ∀ᵐ ω ∂stripNoiseLaw, ¬ ∀ M, ∀ᶠ n in atTop, tr (κ n) (lat ω) ∈ (good M)ᶜ := by
    rw [ae_iff]; simpa only [not_not] using h2
  filter_upwards [h3] with ω hω
  push Not at hω
  obtain ⟨M, hM⟩ := hω
  refine ⟨M, hM.mono fun n hn => ?_⟩
  exact (not_not.1 hn) M le_rfl

/-- Translation of a path. -/
def slide (k : ℤ) {U : Set ℂ} (p : InteriorPath U) : C(ℝ, ℂ) := ⟨fun t => p.1 t + (k : ℂ), by fun_prop⟩

theorem shift_len (hP : D4_6_proxy_repaired) (hL : U4_6_pullback_repaired) (κ : ℕ → ℤ) :
    ∀ᵐ ω ∂stripNoiseLaw, ∀ n, ∀ p : InteriorPath (points quantumStrip),
      length (LD (lat ω)) (slide (κ n) p) 0 1 ≤ length (LD (tr (κ n) (lat ω))) p.1 0 1 := by
  have hm : ∀ n, Measurable fun ω : Unit × StripNoise => tr (κ n) (lat ω.2) := fun n =>
    (measurable_trlat (κ n)).comp measurable_snd
  have hsnd : ((Measure.dirac ()).prod stripNoiseLaw).map Prod.snd = stripNoiseLaw := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h := hL (Measure.dirac ()) stripNoiseLaw quantumStrip quantumStrip 2 lat
    (fun n _ z => z + (κ n : ℂ)) (fun _ _ => id) (fun n ω => tr (κ n) (lat ω.2)) measurable_lat loc_lat
    (fun n _ => conf_tr (κ n)) (fun n => ae_of_all _ fun _ => ⟨differentiableOn_id, bijOn_id _⟩)
    (fun n => ⟨hm n, by
      have e := Measure.map_map (μ := (Measure.dirac ()).prod stripNoiseLaw) (measurable_trlat (κ n)) measurable_snd
      rw [hsnd] at e
      exact e ▸ loc_tr (κ n)⟩)
    (fun n => ae_of_all _ fun _ => rfl) (fun _ _ => measurable_const) (fun _ z => measurable_const)
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have h2 : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, InteriorMetric (points quantumStrip) (LD (tr (κ n) (lat ω))) :=
    ae_all_iff.2 fun n => interior_ae hP (measurable_trlat (κ n)) (loc_tr (κ n))
  filter_upwards [hx, h2] with ω h3 h4 n p
  refine (h3 n p).le.trans ?_
  refine (wl_le_mul (semiMetric_of_interior (h4 n)) p.2 (c := 1) fun t _ => ?_).trans (one_mul _).le
  have e : deriv ((fun z : ℂ => z + (κ n : ℂ)) ∘ id) (p.1 t) = 1 := deriv_tr (κ n) (p.1 t)
  rw [e]; simp

end CriticalFK.P130
