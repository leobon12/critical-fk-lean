import CriticalFK.P1305Fresh
import CriticalFK.P1305Mean
import CriticalFK.P1306

/-! P1305: `P1171.Gap2`, avoidance locality of the selected cell. The noise of the field in a stable
window `D` is drawn again. Neither the two intensities of walls with `D` well inside a side, nor the
rank and the height step of the cell, nor the events off `D` notice this. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1305
open S10 P801 P1080 P202 P1171 P1180 P206 P1306 P1304

/-- A σ-algebra enlarged by one set. -/
theorem sup_single {Ω : Type*} {m : MeasurableSpace Ω} {B A : Set Ω}
    (hA : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {B}] A) :
    ∃ A₁ A₂, MeasurableSet[m] A₁ ∧ MeasurableSet[m] A₂ ∧
      ∀ x, (x ∈ B → (x ∈ A ↔ x ∈ A₁)) ∧ (x ∉ B → (x ∈ A ↔ x ∈ A₂)) := by
  let Pr : Set Ω → Prop := fun A => ∃ A₁ A₂, MeasurableSet[m] A₁ ∧ MeasurableSet[m] A₂ ∧
      ∀ x, (x ∈ B → (x ∈ A ↔ x ∈ A₁)) ∧ (x ∉ B → (x ∈ A ↔ x ∈ A₂))
  have h0 : Pr ∅ := ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty,
    fun x => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
  have h1 : ∀ s, Pr s → Pr sᶜ := fun s ⟨A₁, A₂, a, b, h⟩ => ⟨A₁ᶜ, A₂ᶜ, a.compl, b.compl,
    fun x => ⟨fun hx => not_congr ((h x).1 hx), fun hx => not_congr ((h x).2 hx)⟩⟩
  have h2 : ∀ f : ℕ → Set Ω, (∀ n, Pr (f n)) → Pr (⋃ n, f n) := fun f h => by
    choose A₁ A₂ a b h using h
    refine ⟨⋃ n, A₁ n, ⋃ n, A₂ n, MeasurableSet.iUnion a, MeasurableSet.iUnion b, fun x => ⟨fun hx => ?_,
      fun hx => ?_⟩⟩
    · simp only [mem_iUnion]; exact exists_congr fun n => (h n x).1 hx
    · simp only [mem_iUnion]; exact exists_congr fun n => (h n x).2 hx
  have hle : m ⊔ MeasurableSpace.generateFrom {B} ≤ closed Pr h0 h1 h2 := by
    refine sup_le (fun s hs => ⟨s, s, hs, hs, fun x => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩) ?_
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ rfl
    exact ⟨univ, ∅, MeasurableSet.univ, MeasurableSet.empty,
      fun x => ⟨fun hx => iff_of_true hx trivial, fun hx => iff_of_false hx fun h => h⟩⟩
  exact hle A hA

/-- From exterior events, and their traces on one event, to all events of the enlarged σ-algebra. -/
theorem glue_events {Ω Y : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace Y] {Λ : Measure Ω} {w : Ω → Y}
    (hw : Measurable w) [SigmaFinite (Λ.map w)]
    (hmw : MeasurableSpace.comap w inferInstance ≤ m)
    (hnull : ∀ A, MeasurableSet[m] A → NullMeasurableSet A Λ) {B U : Set Ω} (hB : MeasurableSet B)
    (hU : MeasurableSet U) {h : Ω → ℂ} (hh : AEStronglyMeasurable h Λ) {c : ℝ} (hc : ∀ y, ‖h y‖ ≤ c)
    (h1 : ∀ A, MeasurableSet[m] A → Λ (A ∩ U) < ∞ → ∫ y in A ∩ U, h y ∂Λ = 0)
    (h2 : ∀ A, MeasurableSet[m] A → Λ (A ∩ (B ∩ U)) < ∞ → ∫ y in A ∩ (B ∩ U), h y ∂Λ = 0)
    {A : Set Ω} (hA : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {B}] A)
    (hAU : ∀ᵐ y ∂Λ, y ∈ A → y ∈ U) (hfin : Λ A < ∞) : ∫ y in A, h y ∂Λ = 0 := by
  have hint : ∀ {s : Set Ω}, Λ s < ∞ → IntegrableOn h s Λ := fun {s} hs => by
    have : IsFiniteMeasure (Λ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
    exact Integrable.of_bound hh.restrict c (ae_of_all _ hc)
  obtain ⟨A₁, A₂, m1, m2, hs⟩ := sup_single hA
  have hBU := hB.inter hU
  rw [← integral_inter_add_sdiff₀ hBU.nullMeasurableSet (hint hfin)]
  have e1 : A ∩ (B ∩ U) = A₁ ∩ (B ∩ U) := by
    ext y; exact and_congr_left fun hy => (hs y).1 hy.1
  have e2 : (A \ (B ∩ U) : Set Ω) =ᵐ[Λ] (A₂ ∩ U) \ (B ∩ U) := by
    filter_upwards [hAU] with y hy
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have hyU := hy h.1
      exact ⟨⟨((hs y).2 fun hb => h.2 ⟨hb, hyU⟩).1 h.1, hyU⟩, h.2⟩
    · exact ⟨((hs y).2 fun hb => h.2 ⟨hb, h.1.2⟩).2 h.1.1, h.2⟩
  have f1 : Λ (A₁ ∩ (B ∩ U)) < ∞ := by
    rw [← e1]; exact (measure_mono inter_subset_left).trans_lt hfin
  rw [e1, h2 A₁ m1 f1, zero_add, setIntegral_congr_set e2]
  set b : Set Ω := (A₂ ∩ U) \ (B ∩ U) with hb
  have fb : Λ b < ∞ := by
    rw [← measure_congr e2]; exact (measure_mono sdiff_subset).trans_lt hfin
  let σ : ℕ → Set Ω := fun k => w ⁻¹' spanningSets (Λ.map w) k
  have hσ : ∀ k, MeasurableSet (σ k) := fun k => hw (measurableSet_spanningSets _ k)
  have hσm : ∀ k, MeasurableSet[m] (σ k) := fun k => hmw _ ⟨_, measurableSet_spanningSets _ k, rfl⟩
  have hσf : ∀ k, Λ (σ k) < ∞ := fun k => by
    rw [← Measure.map_apply hw (measurableSet_spanningSets _ k)]
    exact measure_spanningSets_lt_top _ k
  have hbn : NullMeasurableSet b Λ :=
    ((hnull _ m2).inter hU.nullMeasurableSet).diff hBU.nullMeasurableSet
  have hk : ∀ k, ∫ y in b ∩ σ k, h y ∂Λ = 0 := fun k => by
    have hm : MeasurableSet[m] (A₂ ∩ σ k) := m2.inter (hσm k)
    have f3 : Λ ((A₂ ∩ σ k) ∩ U) < ∞ :=
      (measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt (hσf k)
    have h3 := integral_inter_add_sdiff₀ (f := h) hBU.nullMeasurableSet (hint f3)
    have e3 : ((A₂ ∩ σ k) ∩ U) ∩ (B ∩ U) = (A₂ ∩ σ k) ∩ (B ∩ U) := by
      rw [inter_assoc, inter_eq_right.2 (inter_subset_right : B ∩ U ⊆ U)]
    have e4 : ((A₂ ∩ σ k) ∩ U) \ (B ∩ U) = b ∩ σ k := by
      ext y
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩; exact ⟨⟨⟨x1, x3⟩, x4⟩, x2⟩
      · rintro ⟨⟨⟨x1, x3⟩, x4⟩, x2⟩; exact ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩
    have f4 : Λ ((A₂ ∩ σ k) ∩ (B ∩ U)) < ∞ :=
      (measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt (hσf k)
    rwa [e3, e4, h1 _ hm f3, h2 _ hm f4, zero_add] at h3
  have hU' : b = ⋃ k, b ∩ σ k := by
    rw [← inter_iUnion, ← preimage_iUnion, iUnion_spanningSets, preimage_univ, inter_univ]
  have hmono : Monotone fun k => b ∩ σ k := fun j k hjk =>
    inter_subset_inter_right _ (preimage_mono (monotone_spanningSets _ hjk))
  have hlim := tendsto_setIntegral_of_monotone₀ (f := h) (μ := Λ)
    (fun k => hbn.inter (hσ k).nullMeasurableSet) hmono (by rw [← hU']; exact hint fb)
  rw [← hU'] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (hk k).symm)

theorem norm_char_le {v : ℝ} (hv : 0 ≤ v) (a : ℝ) : ‖charGaussian a v‖ ≤ 1 := by
  rw [charGaussian_split, norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]
  exact norm_charGaussian_le hv

/-- **`P1171.Gap2`.** -/
theorem Gap2_of : CriticalFK.P1171.Gap2 := by
  intro hF p Q R K L hP i N hN hNe E hE hEe n
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_shape hP
  set D := stab n with hDdef
  obtain ⟨hst, hD⟩ := stab_stable n
  let P : AuxiliaryProjection D := proj n
  have hfit := ae_fit hF hP
  have hfw : ∀ A : AuxiliaryField → Prop, (∀ᵐ J ∂auxiliaryLaw, A J) →
      ∀ᵐ y ∂pairMark K L, A y.1.1 := fun A h => by
    have h1 : ∀ᵐ x ∂(pairMark K L).map fw, A x.1 := by
      rw [map_fw hP]; exact ae_fst_compProd h
    exact ae_of_ae_map measurable_fw.aemeasurable h1
  obtain ⟨g, hg, hgN⟩ := exists_mean (N := N) hfw (hfit.mono fun _ h => h.1)
    (by filter_upwards [hNe, hfit] with y a b; rw [a]; exact b.2.1) i.1 hst P
  refine ⟨g, hg, hgN.mono fun y hy h => (hy h).2, fun A hA hAD hfin φ => ?_⟩
  let φ' : PlaneTest := asTest ⊤ φ
  have hφ' : (φ' : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest _ (φ.tsupport_subset.trans le_top)
  have hres : ∀ T : PlaneField, restrictField D T φ = T φ' := fun T =>
    Lib.N2_3R.restrictField_apply le_top T φ
  have hl : AEMeasurable (fun y : Marked => liftAtWall (fw y).1 (fw y).2) (pairMark K L) :=
    hN.aemeasurable.congr hNe
  have hnull : ∀ A, MeasurableSet[sideExt i.1 D N] A → NullMeasurableSet A (pairMark K L) := fun A hA => by
    obtain ⟨C, hC, hAC⟩ := exists_copy hNe hA
    exact (null_ext measurable_fw (hfit.mono fun _ h => h.1) hl hC).congr
      (hAC.mono fun y hy => propext hy.symm)
  have hbel : MeasurableSet (below D E) := hE (MoT.S05M2.meas_sub hD.isCompact_closure)
  have hAn : NullMeasurableSet A (pairMark K L) := by
    obtain ⟨A₁, A₂, m1, m2, hs⟩ := sup_single hA
    have e : A = (A₁ ∩ below D E) ∪ (A₂ \ below D E) := by
      ext y
      by_cases hy : y ∈ below D E
      · rw [(hs y).1 hy]
        exact ⟨fun h => Or.inl ⟨h, hy⟩, fun h => h.elim (fun h => h.1) fun h => (h.2 hy).elim⟩
      · rw [(hs y).2 hy]
        exact ⟨fun h => Or.inr ⟨h, hy⟩, fun h => h.elim (fun h => (hy h.2).elim) fun h => h.1⟩
    rw [e]
    exact ((hnull _ m1).inter hbel.nullMeasurableSet).union ((hnull _ m2).diff hbel.nullMeasurableSet)
  have hf1 := chL_aesm (π := fw) hl φ'
  have hf2 := chR_aesm (π := fw) P hl φ'
  have hb1 : ∀ y, ‖chL φ' (fw y)‖ ≤ 1 := fun y => (Lib.N27_1Fin.norm_cis_one _).le
  have hb2 : ∀ y, ‖chR P φ' (fw y)‖ ≤ 1 := fun y => norm_char_le (stab_green_nonneg n φ') _
  have hi1 : ∀ {s : Set Marked}, pairMark K L s < ∞ →
      IntegrableOn (fun y => chL φ' (fw y)) s (pairMark K L) := fun {s} hs => by
    have : IsFiniteMeasure ((pairMark K L).restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
    exact Integrable.of_bound hf1.restrict 1 (ae_of_all _ hb1)
  have hi2 : ∀ {s : Set Marked}, pairMark K L s < ∞ →
      IntegrableOn (fun y => chR P φ' (fw y)) s (pairMark K L) := fun {s} hs => by
    have : IsFiniteMeasure ((pairMark K L).restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
    exact Integrable.of_bound hf2.restrict 1 (ae_of_all _ hb2)
  have hsingle : ∀ A, MeasurableSet[sideExt i.1 D N] A → pairMark K L (A ∩ Gd D i.1) < ∞ →
      ∫ y in A ∩ Gd D i.1, (chL φ' (fw y) - chR P φ' (fw y)) ∂pairMark K L = 0 := fun A hA hs => by
    rw [integral_sub (hi1 hs) (hi2 hs), fresh_single hF hP hN hNe hD P i.1 hA φ', sub_self]
  have hzero : ∫ y in A, (chL φ' (fw y) - chR P φ' (fw y)) ∂pairMark K L = 0 := by
    refine glue_events (h := fun y => chL φ' (fw y) - chR P φ' (fw y)) (w := Prod.snd) measurable_snd (m := sideExt i.1 D N) le_sup_left hnull hbel
      (measurableSet_Gd hD i.1) (hf1.sub hf2) (c := 2)
      (fun y => (norm_sub_le _ _).trans (by linarith [hb1 y, hb2 y])) hsingle (fun A hA hs => ?_) hA
      (by
        filter_upwards [hfit] with y hy hyA
        show closure (points D) ⊆ points (sw i.1 y.2)
        rw [sw_eq hy.1]; exact hAD y hyA) hfin
    by_cases hne : (points D).Nonempty
    · rw [integral_sub (hi1 hs) (hi2 hs), fresh_pair hF hP i hN hNe hE hEe hD hne P hA φ', sub_self]
    · have e : below D E ∩ Gd D i.1 = Gd D i.1 := by
        refine inter_eq_right.2 fun y _ => ?_
        show closure (points D) ⊆ _
        rw [not_nonempty_iff_eq_empty.1 hne, closure_empty]; exact empty_subset _
      rw [e] at hs ⊢
      exact hsingle A hA hs
  rw [integral_sub (hi1 hfin) (hi2 hfin), sub_eq_zero] at hzero
  refine Eq.trans (integral_congr_ae ?_) (hzero.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_of_ae hNe] with y hy
    show cis (restrictField D (N y) φ) = cis (liftAtWall y.1.1 y.2 φ')
    rw [hres, hy]
  · refine (ae_restrict_iff'₀ hAn).2 ?_
    filter_upwards [hNe, hgN] with y h1 h2 hyA
    show charGaussian ((liftAtWall y.1.1 y.2 - P.map (liftAtWall y.1.1 y.2)) φ')
      (greenCov (points D) φ' φ') = charGaussian (g y φ) (greenCov (points D) φ φ)
    rw [(h2 (hAD y hyA)).1, hres, h1, hφ']

#print axioms Gap2_of

end CriticalFK.P1305
