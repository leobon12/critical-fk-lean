import CriticalFK.P110Gauge
import CriticalFK.P101DiskLaw
import CriticalFK.P110Mark
import CriticalFK.P104Law

/-! P110: a Borel set of fields, invariant under translations, on which the centre is a Borel function. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04

theorem shift0 (h : StripField) : IGBlueprint.shift h 0 = h :=
  S03S2.fext fun φ => by rw [S03F1.shift_eval, zero_mul, add_zero]

/-- `V` is a Borel version of the centre on the invariant set `T`. -/
structure Cen (γ : ℝ) (P : Measure StripField) (T : Set StripField) (V : StripField → ℝ) : Prop where
  setMeas : MeasurableSet T
  meas : Measurable V
  ae : ∀ᵐ h ∂P, h ∈ T ∧ V h = 0
  inv : ∀ (h : StripField) (t : ℝ), tra γ t h ∈ T ↔ h ∈ T
  full : ∀ h ∈ T, ∀ c : ℝ, Nice (IGBlueprint.shift h c) ∧ V h = S05.fieldGauge (IGBlueprint.shift h c)

/-- Translations and constants commute. -/
theorem tra_shift (γ t c : ℝ) (h : StripField) : tra γ t (IGBlueprint.shift h c) = IGBlueprint.shift (tra γ t h) c :=
  S08J.chg_shift (conf_tra t) h c

theorem Cen.move {γ : ℝ} {P : Measure StripField} {T : Set StripField} {V : StripField → ℝ} (H : Cen γ P T V) {h : StripField}
    (hh : h ∈ T) (t : ℝ) : V (tra γ t h) = V h - t := by
  rw [(H.full _ ((H.inv h t).2 hh) 0).2, (H.full h hh 0).2, ← tra_shift, gauge_tra (H.full h hh 0).1]

theorem exists_cen (γ : ℝ) {P : Measure StripField}
    (hP : ∀ᵐ h ∂P, ∀ c : ℝ, Nice (IGBlueprint.shift h c) ∧ S05.fieldGauge (IGBlueprint.shift h c) = 0) : ∃ T V, Cen γ P T V := by
  obtain ⟨S, hS, hSm, hS1⟩ := ae_iff_exists_measurableSet_conull hP
  have hQ : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hSm.prod MeasurableSet.univ
  let Θ : (S ×ˢ (univ : Set ℝ) : Set (StripField × ℝ)) → StripField := fun q => tra γ q.1.2 q.1.1
  have hΘ : Measurable Θ := (measurable_tra γ).comp measurable_subtype_coe
  have hi : Function.Injective Θ := by
    rintro ⟨⟨h, s⟩, hq⟩ ⟨⟨k, t⟩, hq'⟩ (e : tra γ s h = tra γ t k)
    have h1 := hS h hq.1 0
    have h2 := hS k hq'.1 0
    rw [shift0] at h1 h2
    have h3 := congrArg S05.fieldGauge e
    rw [gauge_tra h1.1, gauge_tra h2.1, h1.2, h2.2] at h3
    have h4 : s = t := by linarith
    subst h4
    have h5 := congrArg (tra γ (-s)) e
    rw [tra_tra, tra_tra, neg_add_cancel, tra_zero, tra_zero] at h5
    subst h5; rfl
  have : StandardBorelSpace (S ×ˢ (univ : Set ℝ) : Set (StripField × ℝ)) := hQ.standardBorel
  have hE : MeasurableEmbedding Θ := hΘ.measurableEmbedding hi
  obtain ⟨V, hV, hVe⟩ := hE.exists_measurable_extend
    (g := fun q : (S ×ˢ (univ : Set ℝ) : Set (StripField × ℝ)) => -q.1.2) (measurable_subtype_coe.snd.neg) fun _ => ⟨0⟩
  have hVe' : ∀ h ∈ S, ∀ t, V (tra γ t h) = -t := fun h hh t => congrFun hVe ⟨(h, t), hh, trivial⟩
  have hinv : ∀ (h : StripField) (t : ℝ), h ∈ range Θ → tra γ t h ∈ range Θ := by
    rintro _ t ⟨⟨⟨k, s⟩, hq⟩, rfl⟩
    exact ⟨⟨(k, t + s), hq⟩, (tra_tra γ t s k).symm⟩
  refine ⟨range Θ, V, hE.measurableSet_range, hV, ?_, fun h t => ⟨fun h' => ?_, hinv h t⟩, ?_⟩
  · filter_upwards [hS1] with h hh
    have e : tra γ 0 h = h := tra_zero γ h
    refine ⟨⟨⟨(h, 0), hh, trivial⟩, e⟩, ?_⟩
    have := hVe' h hh 0
    rwa [e, neg_zero] at this
  · have := hinv _ (-t) h'
    rwa [tra_tra, neg_add_cancel, tra_zero] at this
  · rintro _ ⟨⟨⟨k, s⟩, hq⟩, rfl⟩ c
    have h1 := hS k hq.1 c
    show Nice (IGBlueprint.shift (tra γ s k) c) ∧ V (tra γ s k) = _
    rw [← tra_shift, hVe' k hq.1]
    exact ⟨nice_tra h1.1 γ s, by show _ = S05.fieldGauge (tra γ s _); rw [gauge_tra h1.1, h1.2, zero_sub]⟩

/-- **The centre of the disk field**, for all additive constants together. -/
theorem centre_all {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c : ℝ,
    Nice (IGBlueprint.shift (stripShape γ ω) c) ∧ S05.fieldGauge (IGBlueprint.shift (stripShape γ ω) c) = 0 := by
  have h1 : ∀ᵐ ω ∂stripNoiseLaw, Continuous (hat 2 (drift γ) ω.1) ∧ hat 2 (drift γ) ω.1 0 = 0 ∧
      ∀ x, x ≠ 0 → hat 2 (drift γ) ω.1 x < 0 :=
    Measure.quasiMeasurePreserving_fst.ae (hat_strict (drift_nonneg h0 h2))
  have h3 : ∀ᵐ ω ∂stripNoiseLaw, LatGood ω.2 := Measure.quasiMeasurePreserving_snd.ae ae_latGood
  filter_upwards [h1, h3] with ω hω hl c
  have hc : Continuous fun x => hat 2 (drift γ) ω.1 x + c := hω.1.add continuous_const
  have hc' : Continuous fun z : ℂ => hat 2 (drift γ) ω.1 z.re := hω.1.comp Complex.continuous_re
  have e : IGBlueprint.shift (stripShape γ ω) c = S03F1.comp quantumStrip Complex.exp ω.2 +
      regular quantumStrip fun z => hat 2 (drift γ) ω.1 z.re + c := by
    unfold IGBlueprint.shift stripShape
    rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont hc'.continuousOn) (S03S2.loc_cont continuousOn_const)]
  have ht : ∀ u, S05.transverseAverage (IGBlueprint.shift (stripShape γ ω) c) u = hat 2 (drift γ) ω.1 u + c := fun u => by
    rw [e]; exact transverse_eq hl hc u
  refine nice_of_eq ?_
  have hg : IsGreatest (range (S05.transverseAverage (IGBlueprint.shift (stripShape γ ω) c))) c := by
    refine ⟨⟨0, by rw [ht, hω.2.1, zero_add]⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [ht]
    rcases eq_or_ne u 0 with rfl | hu
    · rw [hω.2.1, zero_add]
    · linarith [hω.2.2 u hu]
  ext u
  simp only [tops, mem_ofPred_eq, mem_singleton_iff, hg.csSup_eq, ht]
  constructor
  · intro h; by_contra hu; linarith [hω.2.2 u hu]
  · rintro rfl; rw [hω.2.1, zero_add]

/-- The set and the centre for the disks of length one. -/
theorem strip_cen {γ : ℝ} (hγ : S04.Subcritical γ) : ∃ T V, Cen γ (stripLaw γ 1) T V := by
  have := P101.shape_prob (Or.inl hγ)
  refine exists_cen γ (S03F2.ae_law (measurable_field γ 1) ?_)
  refine (shape_ac γ).ae_le ((centre_all (range_le (Or.inl hγ)).1 (range_le (Or.inl hγ)).2).mono fun ω h c => ?_)
  unfold S04.diskField
  rw [P104.shift_add']
  exact h _

theorem marked_int' {γ s : ℝ} (hγ : S04.Subcritical γ) (hs : 0 < s) {Φ : StripField → ℝ≥0∞}
    (hΦ : Measurable Φ) (hinv : ∀ h t, Φ (tra γ t h) = Φ h) :
    ∫⁻ H, ∫⁻ x, ∫⁻ y, Φ (mk γ H x y) ∂lengthProbability (diskState γ H).2.2 ∂lengthProbability (diskState γ H).2.2
      ∂stripLaw γ s = ∫⁻ H, Φ H ∂stripLaw γ s := by
  have hg : ∀ᵐ H ∂stripLaw γ s, CircleLength (diskState γ H).2.2 s :=
    ae_of_ae_map (P101.measurable_diskState γ).aemeasurable (by rw [← disk_eq]; exact P91.diskLaw_good hγ hs)
  obtain ⟨F, hF, hFe⟩ := MoT.S33P1.exists_lift (γ := γ) (G := fun h => Φ (Anc6.toStrip γ h)) (hΦ.comp (measurable_toStrip γ))
    fun h a ha => by rw [strip_dil γ h ha, hinv]
  have hI := P91.marking_identity hγ hs F (fun _ => 1) hF measurable_const (fun _ => ENNReal.one_ne_top) fun _ _ _ => rfl
  simp only [one_mul, hFe] at hI
  rw [half_int, half_int] at hI
  rw [lintegral_congr_ae (hg.mono fun H hH => inner_int (range_le (Or.inl hγ)).2 hs hΦ hH)]
  refine Eq.trans hI.symm (lintegral_congr fun H => ?_)
  rw [S06P9.toStrip_ofStrip]

end CriticalFK.P110
