import CriticalFK.P541Plan
import CriticalFK.P555Laws

/-! P1445: `P541.Gap6`. The reading of L8.2 is a bounded Borel function of the germ at the origin after the change
ρ ↦ (1 + ρ)⁻¹; so L8.2 makes it constant, and Fubini gives one null set for almost every sample. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1445
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541

/-- `P541.reading`, written with the upper profiles (odd indices) of a profile vector. -/
def rho (p : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun N : ℕ => limsup (fun m => p (2 * code m N + 1)) atTop / ENNReal.ofReal ((N : ℝ) + 1)) atTop

def squash (r : ℝ≥0∞) : ℝ := ((1 + r)⁻¹).toReal

theorem inv_ne_top (r : ℝ≥0∞) : (1 + r)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (one_pos.trans_le le_self_add).ne'

theorem squash_injective : Function.Injective squash := by
  intro r s h
  unfold squash at h
  rw [ENNReal.toReal_eq_toReal_iff' (inv_ne_top r) (inv_ne_top s), inv_inj] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h

theorem squash_bound (r : ℝ≥0∞) : |squash r| ≤ 1 := by
  rw [squash, abs_of_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact ENNReal.inv_le_one.2 le_self_add

theorem measurable_squash : Measurable squash := by
  have h1 : Measurable fun r : ℝ≥0∞ => 1 + r := measurable_const_add 1
  have h2 : Measurable fun r : ℝ≥0∞ => (1 + r)⁻¹ := h1.inv
  exact ENNReal.measurable_toReal.comp h2

variable {M : Type} [MeasurableSpace M]

abbrev data (μ : Measure (GermSample M)) : GermData (GermSample M) := P541.germDataOf μ fun _ => 1

theorem profile_odd (μ : Measure (GermSample M)) (s : GermSample M) (q : ℕ) :
    (data μ).profile s (2 * q + 1) = (P541.germArray (fun _ => 1) s).upperProfile q := by
  change (if (2 * q + 1) % 2 = 0 then _ else (P541.germArray (fun _ => 1) s).upperProfile ((2 * q + 1) / 2)) = _
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]

theorem support_odd (μ : Measure (GermSample M)) (q : ℕ) : (data μ).support (2 * q + 1) = testSupport q := by
  change testSupport ((2 * q + 1) / 2) = _
  rw [show (2 * q + 1) / 2 = q by omega]

/-- Each profile which is read is measurable, so the reading is. -/
theorem measurable_rho {A : Type*} [MeasurableSpace A] {p : A → ℕ → ℝ≥0∞} (K : ℕ → ℕ)
    (h : ∀ N m, K N ≤ m → Measurable fun s => p s (2 * code m N + 1)) : Measurable fun s => rho (p s) := by
  refine Measurable.limsup fun N => Measurable.div_const ?_ _
  have e : (fun s => limsup (fun m => p s (2 * code m N + 1)) atTop) =
      fun s => limsup (fun m => p s (2 * code (m + K N) N + 1)) atTop := by
    funext s
    exact (limsup_nat_add (fun m => p s (2 * code m N + 1)) (K N)).symm
  rw [e]
  exact Measurable.limsup fun m => h N _ (Nat.le_add_left _ _)

theorem measurable_profile (g5 : Gap5) (μ : Measure (GermSample M)) (q : ℕ) :
    Measurable fun s => (data μ).profile s (2 * q + 1) := by
  simp only [profile_odd]
  exact Measurable.iSup fun k => Measurable.limsup fun j => g5 M j q k

/-- The tests of small size have their support in the window. -/
theorem support_small (μ : Measure (GermSample M)) (n N m : ℕ) (h : (N + 3) * (n + 1) ≤ m) :
    (data μ).support (2 * code m N + 1) ⊆ points (germWindow 0 n) := by
  rw [support_odd]
  refine (isCode_code m N).1.trans ?_
  change Metric.closedBall (0 : ℂ) _ ⊆ Metric.ball 0 _
  refine Metric.closedBall_subset_ball ?_
  have h' : ((N : ℝ) + 3) * ((n : ℝ) + 1) ≤ m := by exact_mod_cast h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem local_rho (μ : Measure (GermSample M)) (n : ℕ) :
    @Measurable (GermSample M) ℝ≥0∞ ((data μ).localProfileSigma 0 n) inferInstance
      fun s => rho ((data μ).profile s) := by
  refine @measurable_rho _ ((data μ).localProfileSigma 0 n) _ (fun N => (N + 3) * (n + 1)) fun N m hm => ?_
  let i : {q // (data μ).support q ⊆ points (germWindow 0 n)} := ⟨_, support_small μ n N m hm⟩
  have h1 : @Measurable _ _ ((data μ).localProfileSigma 0 n) _
      (fun s (q : {q // (data μ).support q ⊆ points (germWindow 0 n)}) => (data μ).profile s q.val) :=
    comap_measurable _
  have h2 : Measurable fun f : {q // (data μ).support q ⊆ points (germWindow 0 n)} → ℝ≥0∞ => f i :=
    measurable_pi_apply i
  exact h2.comp h1

omit [MeasurableSpace M] in
/-- On a sample whose charts are homeomorphisms the profiles are the ones of `P541.upper`. -/
theorem upperProfile_eq (s : GermSample M) (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (h : ∀ j p, s.2.1 j p = f j p) (q : ℕ) :
    (P541.germArray (fun _ => 1) s).upperProfile q = P541.upper f q := by
  have hf : ∀ j k, (P541.germArray (fun _ => 1) s).family j q k = P703.testFamily (f j) q k := fun j k => by
    ext γ
    constructor
    · rintro ⟨g, hg, hγ⟩
      obtain rfl : f j = g := Homeomorph.ext fun p => (h j p).symm.trans (hg p)
      exact hγ
    · exact fun hγ => ⟨f j, h j, hγ⟩
  have ha : ∀ j, (P541.germArray (fun _ => 1) s).area j = roundArea := fun j => by
    change ENNReal.ofReal 1 • roundArea = _
    rw [ENNReal.ofReal_one, one_smul]
  unfold S12.VariationalArray.upperProfile S12.VariationalArray.value P541.upper
  simp only [hf, ha]

theorem rho_eq (μ : Measure (GermSample M)) (s : GermSample M) (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (h : ∀ j p, s.2.1 j p = f j p) : rho ((data μ).profile s) = reading f := by
  unfold rho reading
  simp only [profile_odd, upperProfile_eq s f h]

omit [MeasurableSpace M] in
theorem regauge_chart {g : AffineGauge} (hg : g.1 ≠ 0) (s : GermSample M) (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (h : ∀ j p, s.2.1 j p = f j p) (j : ℕ) (p : ST2.Sphere) :
    (regauge g s).2.1 j p = ((gaugeHomeo g).trans (f j)) p := by
  rw [regauge, ite_eq_right hg]
  change s.2.1 j (affineInverse g p) = f j (gaugeHomeo g p)
  rw [h, affineInverse_eq]

/-- The canonical sample of the exact experiment. -/
def sample {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (p : Ω × S10.WallSample) :
    GermSample (Σ k : ℕ, FiniteSample k) :=
  ((ST2.localField 2 (x.limit p.1).1.1.1, p.2.1), (fun j => ⟨x.coordinate p.1 j,
    (x.coordinate p.1 j).continuous⟩), fun j => ⟨x.index j, x.finite j p.1⟩)

theorem exactGermLaw_eq {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) : exactGermLaw x =
    x.law.bind fun ω => (fieldCompanionKernel (x.limit ω).1).map fun w => sample x (ω, w) := rfl

theorem measurable_sample {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} {T : ℕ → ℝ}
    (hx : IsEarlySpatialExtraction x T) : Measurable (sample x) := by
  have hs : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have hr : Measurable (fun ω => ST2.localField 2 (x.limit ω).1.1.1) :=
    (P11.measurable_localField 2).comp (hs.comp hx.1.2.2.2.1.fst.fst)
  have hc : Measurable (fun ω => fun j => (⟨x.coordinate ω j,
      (x.coordinate ω j).continuous⟩ : I01.SphereMap)) := measurable_pi_iff.2 hx.2.2.2.2.2
  have hf : Measurable (fun ω => fun j => (⟨x.index j, x.finite j ω⟩ : Σ k, FiniteSample k)) :=
    measurable_pi_iff.2 fun j => (P555.measurable_sigma_in (x.index j)).comp (hx.1.2.2.1 j).1
  exact ((hr.comp measurable_fst).prodMk measurable_snd.fst).prodMk
    ((hc.comp measurable_fst).prodMk (hf.comp measurable_fst))

/-- A companion exists only if the kernel is the chosen one, not the fallback 0. -/
theorem markov_of_companion {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} (hp : IsProbabilityMeasure x.law)
    (hx : HasFieldCompanion x) : IsMarkovKernel fieldCompanionKernel := by
  by_cases h : ∃ K, FieldCompanionKernelSpec K
  · rw [fieldCompanionKernel, dite_eq_left h]; exact h.choose_spec.1
  · exfalso
    obtain ⟨J, w, -, -, -, -, he⟩ := hx
    have h0 : (fun ω => (fieldCompanionKernel (x.target ω)).map fun w => (fieldPast x ω, w)) = fun _ => 0 := by
      funext ω; rw [fieldCompanionKernel, dite_eq_right h]; simp
    rw [h0] at he
    have h1 : x.law.map (fun ω => (fieldPast x ω, J ω, w ω)) = 0 := by rw [he]; simp
    have hne : x.law ≠ 0 := IsProbabilityMeasure.ne_zero x.law
    by_cases hm : AEMeasurable (fun ω => (fieldPast x ω, J ω, w ω)) x.law
    · exact hne ((Measure.map_eq_zero_iff hm).1 h1)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm hne] at h1
      exact Measure.dirac_ne_zero h1

theorem probability_exact {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} {T : ℕ → ℝ}
    (hx : IsEarlySpatialExtraction x T) : IsProbabilityMeasure (exactGermLaw x) := by
  have hP : IsProbabilityMeasure x.law := hx.1.2.1
  have hK := markov_of_companion hP hx.2.2.2.2.1
  rw [exactGermLaw_eq]
  exact P555.probability_kernel_readout x.law fieldCompanionKernel hx.1.2.2.2.1.fst (measurable_sample hx)

/-- What holds for almost every sample holds, for almost every ω, at some companion of ω. -/
theorem ae_law {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} {T : ℕ → ℝ} (hx : IsEarlySpatialExtraction x T)
    {p : GermSample (Σ k : ℕ, FiniteSample k) → Prop} (h : ∀ᵐ s ∂exactGermLaw x, p s) :
    ∀ᵐ ω ∂x.law, ∃ w, p (sample x (ω, w)) := by
  have hP : IsProbabilityMeasure x.law := hx.1.2.1
  have hK := markov_of_companion hP hx.2.2.2.2.1
  have hm := measurable_sample hx
  rw [exactGermLaw_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_bind
    (P555.measurable_kernel_readout fieldCompanionKernel hx.1.2.2.2.1.fst hm).aemeasurable h] with ω hω
  exact (ae_of_ae_map (hm.comp measurable_prodMk_left).aemeasurable hω).exists

theorem reading_sample {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (μ : Measure (GermSample (Σ k : ℕ, FiniteSample k))) {a : ℂ} (ha : a ≠ 0) (z : ℂ) (p : Ω × S10.WallSample) :
    rho ((data μ).profile (regauge (recentering a z) (sample x p))) =
      reading fun n => (gaugeHomeo (recentering a z)).trans (x.coordinate p.1 n) :=
  rho_eq μ _ _ (regauge_chart (g := recentering a z) ha (sample x p) (x.coordinate p.1) fun _ _ => rfl)

theorem measurable_recentered {Φ : GermSample M → ℝ} (hΦ : Measurable Φ) (a : ℂ) :
    Measurable fun p : ℂ × GermSample M => Φ (regauge (recentering a p.1) p.2) := by
  have h1 : Measurable fun p : ℂ × GermSample M => (p.2, recentering a p.1) :=
    measurable_snd.prodMk (measurable_const.prodMk (measurable_const.mul measurable_fst).neg)
  exact hΦ.comp ((P555.GaugeMeasurable_of M).comp h1)

/-- Fubini: for almost every sample one null set of points. -/
theorem ae_swap {μ : Measure (GermSample M)} [SFinite μ] {Φ : GermSample M → ℝ} (hΦ : Measurable Φ) {a : ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ s ∂μ, Φ (regauge (recentering a z) s) = c) :
    ∀ᵐ s ∂μ, ∀ᵐ z ∂(volume : Measure ℂ), Φ (regauge (recentering a z) s) = c :=
  (Measure.ae_ae_comm (p := fun (z : ℂ) s => Φ (regauge (recentering a z) s) = c)
    (measurable_recentered hΦ a (measurableSet_singleton c))).1 h

/-- The reading of a sample, bounded. -/
def Phi (μ : Measure (GermSample M)) (s : GermSample M) : ℝ := squash (rho ((data μ).profile s))

theorem measurable_Phi (g5 : Gap5) (μ : Measure (GermSample M)) : Measurable (Phi μ) :=
  measurable_squash.comp (measurable_rho (fun _ => 0) fun N m _ => measurable_profile g5 μ (code m N))

theorem local_Phi (μ : Measure (GermSample M)) (n : ℕ) :
    @Measurable (GermSample M) ℝ ((data μ).localProfileSigma 0 n) inferInstance (Phi μ) :=
  measurable_squash.comp (local_rho μ n)

theorem Gap6_of : CriticalFK.P541.Gap6 := by
  intro g5 hg Ω _ x T _ hx
  have hP : IsProbabilityMeasure x.law := hx.1.2.1
  have hμ : IsProbabilityMeasure (exactGermLaw x) := probability_exact hx
  obtain ⟨c, hc⟩ := hg.2 Ω x T hx (Phi (exactGermLaw x)) (measurable_Phi g5 _)
    ⟨1, fun s => squash_bound _⟩ (local_Phi _)
  have key : ∀ a : ℂ, a ≠ 0 → ∀ᵐ ω ∂x.law, ∀ᵐ z ∂(volume : Measure ℂ),
      squash (reading fun n => (gaugeHomeo (recentering a z)).trans (x.coordinate ω n)) = c := by
    intro a ha
    filter_upwards [ae_law hx (ae_swap (measurable_Phi g5 _) (hc a ha))] with ω ⟨w, hw⟩
    filter_upwards [hw] with z hz
    rw [← hz, Phi, reading_sample x _ ha]
  -- the constant is a value of `squash`
  obtain ⟨ω, hω⟩ := (key 1 one_ne_zero).exists
  obtain ⟨z, hz⟩ := hω.exists
  refine ⟨_, fun a ha => (key a ha).mono fun ω' h => h.mono fun z' hz' => squash_injective (hz'.trans hz.symm)⟩

end CriticalFK.P1445

#print axioms CriticalFK.P1445.Gap6_of
#print axioms CriticalFK.P541.Gap6
