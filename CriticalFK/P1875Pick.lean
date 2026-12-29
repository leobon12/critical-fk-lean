import CriticalFK.P1875Proto

/-! P1875: a Borel set of near reads of large probability in which a good shortcut exists. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465 S17 P373

/-- Borel choice under any finite measure. -/
theorem exists_pick {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {n : ℕ} (hn : 0 < n) (ν : Measure Z) [IsFiniteMeasure ν]
    {P : Z → Datum n → Prop} (hP : MeasurableSet {q : Z × Datum n | P q.1 q.2}) :
    ∃ G : Z → Datum n, Measurable G ∧ ∀ᵐ z ∂ν, (∃ v, P z v) → P z (G z) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨G, hG, h⟩ := P1467.exists_coded (Z := Z) (U := Datum n) (W := Unit) ν
    (Q := {q | P q.1 q.2.1}) (hP.preimage (measurable_fst.prodMk measurable_snd.fst))
  refine ⟨fun z => (G z).1, hG.fst, ?_⟩
  filter_upwards [h] with z hz ⟨v, hv⟩
  exact hz ⟨(v, ()), hv⟩

theorem pick_meas {ι : Type*} (g : ι → ℕ) : Measurable fun (y : ℕ → ℝ≥0∞) (q : ι) => y (g q) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem nearRead_measurable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (l : ℤ) :
    Measurable (nearRead x ξ l) := by
  have hm : Measurable (fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ l ω.1) :=
    (P545.ordinaryProfiles_measurable hx ξ l).comp measurable_fst
  exact ((P589.localFields_measurable _).comp (P545.ordinaryFields_measurable hx)).prodMk
    (((pick_meas _).comp hm.fst).prodMk ((pick_meas _).comp hm.snd))

theorem exists_near (hext : OrdinaryFieldExtension_repaired) {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (c₁ : ℝ≥0) {d δ p : ℝ} (hd : 0 < d)
    (hδ : 0 < δ) (hdδ : d + δ < (shellGeometry.outer - shellGeometry.inner) / 100) (hp : 0 < p) (hp1 : p < 1) :
    ∃ a A : ℝ, 0 < a ∧ a < A ∧ ∀ e : ℝ, 0 < e → ∃ (r : CapShape) (C : Fin r.bins → Set ℂ), r.Geometry ∧ r.scale = 1 ∧
      (∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) ∧ ∀ l : ℤ, ENNReal.ofReal p ≤ x.val.law (ordinaryShortcutEvent x.val ξ D d δ c₁ l) →
        ∃ E : Set (S15.LocalPair near × PassageProfiles), MeasurableSet E ∧
          ENNReal.ofReal (p / 4) ≤ ordinaryFieldLaw x.val (nearRead x.val ξ.val l ⁻¹' E) ∧
          ∀ z ∈ E, ∃ v, Good ξ D r C (net r) c₁ a A e 1 z.1.1 z.2.2 v := by
  obtain ⟨a, A, ha, haA, hcut⟩ := P530.OrdinaryShortcutCutoffs_of P1437.sphere_area_input ξ D hD Ω x d δ hd hδ hdδ c₁ p hp hp1
  refine ⟨a, A, ha, haA, fun e he => ?_⟩
  have hx := x.2.1
  have : IsProbabilityMeasure x.val.law := hx.2.1
  have hext' := hext Ω x.val hx
  have : IsProbabilityMeasure (ordinaryFieldLaw x.val) := hext'.2.2.1.2.1
  obtain ⟨r, C, hr, hr1, hC, H, hH, hHp, hserve⟩ := exists_caps P1437.sphere_area_input hD hx (η := p / 4) hd hδ
    (by norm_num [shellGeometry] at hdδ; linarith) (by positivity) (by linarith) he
  refine ⟨r, C, hr, hr1, hC, fun l hl => ?_⟩
  set B := robustPrototypeShortcut x.val ξ D d δ c₁ a A l
  have hB : MeasurableSet B := robustPrototypeShortcut_measurable ..
  have hHB : ENNReal.ofReal (p / 4) ≤ x.val.law (H ∩ B) := by
    have h := P530.half_left x.val.law (C := H) hB.nullMeasurableSet
      (p := p / 2) (by positivity) (by linarith) (hcut l hl).2
    have heq : (p / 2) / 2 = p / 4 := by ring
    simpa only [heq] using h (by simpa only [heq] using hHp)
  have := P589.localPair_standardBorel near
  have hread := nearRead_measurable hx ξ.val l
  have hG : MeasurableSet {q : (S15.LocalPair near × PassageProfiles) × Datum r.bins |
      Good ξ D r C (net r) c₁ a A e 1 q.1.1.1 q.1.2.2 q.2} :=
    good_measurable hD (fun k => (hC k).1) (net_countable r) c₁ a A e 1
      (fun i => plc_le hr hr1 one_pos le_rfl (by norm_num) i) (f := fun q : (S15.LocalPair near × PassageProfiles) × Datum r.bins => q.1.1.1)
      measurable_fst.fst.fst measurable_fst.snd.snd measurable_snd
  let ν : Measure (S15.LocalPair near × PassageProfiles) := (ordinaryFieldLaw x.val).map (nearRead x.val ξ.val l)
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  obtain ⟨G, hGm, hsel⟩ := exists_pick (Z := S15.LocalPair near × PassageProfiles)
    (P := fun z v => Good ξ D r C (net r) c₁ a A e 1 z.1.1 z.2.2 v) hr.1.1 ν hG
  refine ⟨{z | Good ξ D r C (net r) c₁ a A e 1 z.1.1 z.2.2 (G z)}, hG.preimage (measurable_id.prodMk hGm), ?_, fun z hz => ⟨_, hz⟩⟩
  have hO : ∀ i, ∀ w ∈ cell r i, mv 0 1 (mv 10 1 w) ∈ (prototypeChart.1 : Set ℂ) := fun i w hw => by
    have e : mv 0 1 (mv 10 1 w) = w + 10 := by simp [mv, add_comm]
    rw [e]
    exact P1464.band_subset_chart (band_iff.2 (by rw [add_sub_cancel_right]; exact cell_band hr hr1 i hw))
  have hm := field_ae hx (cell_metric hD hx hr 0 one_pos one_pos 0 hO)
  have hpre : x.val.law (H ∩ B) = ordinaryFieldLaw x.val (Prod.fst ⁻¹' (H ∩ B)) := by
    rw [← hext'.2.1, Measure.map_apply measurable_fst (hH.inter hB)]
  refine (hHB.trans_eq hpre).trans (measure_mono_ae ((ae_of_ae_map hread.aemeasurable hsel).and hm |>.mono ?_))
  · rintro ω ⟨h1, h2⟩ ⟨hω, hωB⟩
    have hv := measurableCore_subset x.val.law _ hωB
    obtain ⟨hv, h3, h4⟩ := hv
    have hw : (ordinaryShortcutDatum x.val ξ D d δ c₁ l ω.1).width = d := hv.1.1
    have hR : (ordinaryShortcutDatum x.val ξ D d δ c₁ l ω.1).rectangle =
        ⟨(ordinaryShortcutDatum x.val ξ D d δ c₁ l ω.1).center, d, (ordinaryShortcutDatum x.val ξ D d δ c₁ l ω.1).direction⟩ := by
      rw [OrdinaryShortcutDatum.rectangle, hw]
    obtain ⟨k, hk⟩ := hserve ω.1 hω _ _ _ _ (hR ▸ hv.1) (hR ▸ hv.2.1) (hR ▸ hv.2.2.1)
    exact h1 ⟨_, good_of_serves hr hr1 hC h2 hv h3 h4 (hR ▸ hk)⟩

end CriticalFK.P1875
