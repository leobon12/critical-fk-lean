import CriticalFK.P576Points

/-! What holds at almost every joint limit of the readings, because it holds for the
finite readings which converge to it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}

abbrev Sample (c : S20.ScaleParameters) := (HelperSample × (Fin c.moment → ℤ)) × ℤ

/-- The point `w` is a limit of actual readings at typical levels. -/
def IsPoint (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (φ : ℕ → ℕ)
    (w : PassageArray c.moment) (L : Filter (ℕ × Sample c)) : Prop :=
  Tendsto (fun q => passageReading c (s (φ q.1)) q.2) L (𝓝 w) ∧
    ∀ h, Tendsto (fun q => unitAt c (s (φ q.1)) h q.2.2) L atTop

theorem ae_isPoint (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    (hν : IsPassageExtraction c buffers s interval φ ν) :
    ∀ᵐ w ∂ν, ∃ L, L.NeBot ∧ IsPoint c s φ w L := by
  obtain ⟨c₀,-,hb⟩ := lifted_bound hs hl
  have hG : ∀ᶠ n in atTop, S20.typicalLaw c (helperExperiment c buffers s interval) (φ n)
      {x : Sample c | x.2 ∈ S20.logLevels c (s (φ n))}ᶜ = 0 := by
    filter_upwards [hν.1.tendsto_atTop.eventually hb] with n hn
    have := hn.2.1
    rw [typical_apply _ _ .of_discrete]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
    convert measure_empty (μ := S20.liftedLaw c (helperExperiment c buffers s interval) (φ n))
    ext x
    simpa using (show i ∈ S20.logLevels c (s (φ n)) from hi)
  filter_upwards [exists_sample_filter (fun n => measurable_of_countable _) hν.2.2 hν.2.1
    (hν.1.tendsto_atTop.eventually (typical_prob hs hl)) hG] with w ⟨L,h1,h2,h3,h4⟩
  refine ⟨L,h1,h3,fun h => tendsto_atTop.mpr fun M => ?_⟩
  filter_upwards [h4, (hν.1.tendsto_atTop.comp h2).eventually
    (units_large hs h (le_max_left 1 M))] with q h5 h6
  exact (le_max_right _ _).trans (h6 _ h5).1

/-! ### Parts of a reading -/

lemma continuous_perimeter : Continuous HelperReading.perimeter :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp helperHomeo.continuous))
lemma continuous_executed : Continuous HelperReading.executed :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp helperHomeo.continuous))))
lemma continuous_kind {d : ℕ} : Continuous (ApertureReading.kind (d := d)) :=
  continuous_fst.comp (apertureHomeo d).continuous
lemma continuous_crossing {d : ℕ} : Continuous (ApertureReading.crossing (d := d)) :=
  continuous_fst.comp (continuous_snd.comp (apertureHomeo d).continuous)
lemma continuous_apertureAt {d : ℕ} (a : Fin d) (i : Fin 2) (b : Bool) (h : ℤ) :
    Continuous fun w : PassageArray d => (w h a).aperture i b :=
  (continuous_apply b).comp ((continuous_apply i).comp (continuous_snd.comp
    ((baseHomeo d).continuous.comp ((continuous_apply a).comp (continuous_apply h)))))

variable {w : PassageArray c.moment} {L : Filter (ℕ × Sample c)}

abbrev unitOf (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (φ : ℕ → ℕ) (h : ℤ)
    (q : ℕ × Sample c) : ℝ := unitAt c (s (φ q.1)) h q.2.2

/-- The aperture reading at the shift `h`. -/
abbrev apertureOf (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (φ : ℕ → ℕ) (h : ℤ)
    (a : Fin c.moment) (i : Fin 2) (b : Bool) (q : ℕ × Sample c) : ApertureReading c.moment :=
  apertureReading q.2.1.1 q.2.1.2 (unitOf c s φ h q) (perAt (unitOf c s φ h q)) a i b

abbrev readingOf (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (φ : ℕ → ℕ) (h : ℤ)
    (a : Fin c.moment) (i : Fin 2) (b : Bool) (k : ℕ) (q : ℕ × Sample c) : HelperReading :=
  helperReading q.2.1.1 q.2.1.2 (unitOf c s φ h q) (perAt (unitOf c s φ h q)) a i b k

lemma point_aperture (hw : IsPoint c s φ w L) (h : ℤ) (a : Fin c.moment) (i : Fin 2) (b : Bool) :
    Tendsto (apertureOf c s φ h a i b) L (𝓝 ((w h a).aperture i b)) :=
  ((continuous_apertureAt a i b h).tendsto w).comp hw.1

lemma point_helper (hw : IsPoint c s φ w L) (h : ℤ) (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (k : Fin (2*c.moment)) :
    Tendsto (readingOf c s φ h a i b k) L (𝓝 (helperAt a i b k h w)) :=
  ((continuous_helperAt a i b k h).tendsto w).comp hw.1

lemma available_charge {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d}
    {i : Fin 2} {past : Bool} {k : ℕ}
    (h : (helperReading z t r P a i past k).available = true) :
    ((apertureReading z t r P a i past).kind ≠ .none ∧
      (apertureReading z t r P a i past).kind ≠ .initialWall) ∧
    ∃ q, chargeAt z t r a i past k = some q ∧
      (helperReading z t r P a i past k).record = S20.observeTangent (q.run.path q.tail) 0 r P ∧
      (helperReading z t r P a i past k).perimeter = (q.run.filling.1 : ℝ≥0∞) / ENNReal.ofReal P ∧
      (helperReading z t r P a i past k).executed =
        (q.run.trace.steps.length : ℝ≥0∞) / ENNReal.ofReal r := by
  constructor
  · by_contra hc
    have hc' : (apertureReading z t r P a i past).kind = .none ∨
        (apertureReading z t r P a i past).kind = .initialWall := by tauto
    unfold helperReading at h
    dsimp only [apertureReading] at h hc'
    rw [ite_eq_left hc'] at h
    exact absurd h (by simp [noReading])
  · unfold helperReading at h ⊢
    dsimp only at h ⊢
    split at h
    · exact absurd h (by simp [noReading])
    · cases hq : chargeAt z t r a i past k with
      | none => rw [hq] at h; exact absurd h (by simp [noReading])
      | some q => exact ⟨q,rfl,rfl,rfl,rfl⟩

/-- Letters of the run which is read, or no letters. -/
def lettersOf (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (φ : ℕ → ℕ) (h : ℤ)
    (a : Fin c.moment) (i : Fin 2) (b : Bool) (k : ℕ) (q : ℕ × Sample c) : ℕ → RawMove :=
  match chargeAt q.2.1.1 q.2.1.2 (unitOf c s φ h q) a i b k with
  | none => fun _ => (.left,0)
  | some y => y.run.increment y.tail

section one
variable [L.NeBot] (hw : IsPoint c s φ w L) (h : ℤ) (a : Fin c.moment) (i : Fin 2) (b : Bool)
  (k : Fin (2*c.moment)) (hav : (helperAt a i b k h w).available = true)
include hw hav

omit [L.NeBot] in
lemma point_available : ∀ᶠ q in L, (readingOf c s φ h a i b k q).available = true :=
  ((continuous_available.tendsto _).comp (point_helper hw h a i b k)).eventually
    ((isOpen_discrete ({true} : Set Bool)).mem_nhds hav)

omit [L.NeBot] in
lemma point_record : Tendsto (fun q => S20.observeTangent (letterPath (lettersOf c s φ h a i b k q)) 0
    (unitOf c s φ h q) (perAt (unitOf c s φ h q))) L (𝓝 (helperAt a i b k h w).record) := by
  refine ((continuous_record.tendsto _).comp (point_helper hw h a i b k)).congr' ?_
  filter_upwards [point_available hw h a i b k hav] with q hq
  obtain ⟨-,y,hy,hrec,-⟩ := available_charge hq
  simp only [Function.comp, hrec, lettersOf, hy]
  rfl

lemma point_kind : ((w h a).aperture i b).kind ≠ .none ∧
    ((w h a).aperture i b).kind ≠ .initialWall := by
  have h1 := ((continuous_kind.tendsto _).comp (point_aperture hw h a i b)).eventually
    ((isOpen_discrete {((w h a).aperture i b).kind}).mem_nhds rfl)
  obtain ⟨q,h2,h3⟩ := (h1.and (point_available hw h a i b k hav)).exists
  rw [← show _ = ((w h a).aperture i b).kind from h2]
  exact (available_charge h3).1

lemma point_executed (hosc : ∃ j, (helperAt a i b k h w).record.oscillation j < ∞)
    (hper : (helperAt a i b k h w).perimeter = ∞) : (helperAt a i b k h w).executed = ∞ := by
  obtain ⟨j,hj⟩ := hosc
  by_contra hne
  obtain ⟨K,hK,-⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hne)
  obtain ⟨B,hB0,hB⟩ := walk_bounded (hw.2 h) (point_record hw h a i b k hav) hj K
  obtain ⟨r₀,hr₀⟩ := budget_large K (NNReal.coe_nonneg K)
  have h1 := ((continuous_executed.tendsto _).comp (point_helper hw h a i b k)).eventually
    (gt_mem_nhds hK)
  have h2 := ((continuous_perimeter.tendsto _).comp (point_helper hw h a i b k)).eventually
    (lt_mem_nhds (hper ▸ ENNReal.ofReal_lt_top (r := max (3*(K+1)) (4*B+1))))
  obtain ⟨q,h1,h2,h3,h4,h5⟩ := (h1.and (h2.and (hB.and ((point_available hw h a i b k hav).and
    ((hw.2 h).eventually_ge_atTop (max 100 r₀)))))).exists
  obtain ⟨-,y,hy,-,hpe,hex⟩ := available_charge h4
  have hr1 : 100 ≤ unitOf c s φ h q := (le_max_left _ _).trans h5
  have hr0 : 0 < unitOf c s φ h q := by linarith
  have hP := perAt_pos hr1
  simp only [Function.comp, hpe, hex] at h1 h2
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hr0).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)] at h1
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hP).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h2
  have h6 : 3*((K:ℝ)+1) * perAt (unitOf c s φ h q) ≤ y.run.filling.1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le).trans h2.le
  have h7 : (4*B+1) * perAt (unitOf c s φ h q) < y.run.filling.1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le).trans_lt h2
  have h8 := hr₀ _ ((le_max_right _ _).trans h5) _ h6
  obtain ⟨-,hrun,-⟩ := charge_some hy
  obtain ⟨-,hseg⟩ := run_some hrun
  obtain ⟨e,he⟩ := stop_displacement hseg y.run rfl y.tail (by exact_mod_cast h1.trans h8)
  have h9 := h3 _ h1.le e
  have h10 : lettersOf c s φ h a i b k q = y.run.increment y.tail := by
    unfold lettersOf; rw [hy]
  rw [h10] at h9
  nlinarith

end one

/-- Oscillations decrease for every reading. -/
lemma point_anti [L.NeBot] (hw : IsPoint c s φ w L) (h : ℤ) (a : Fin c.moment) (i : Fin 2)
    (b : Bool) (k : Fin (2*c.moment)) : Antitone (helperAt a i b k h w).record.oscillation := by
  intro m n hmn
  have h1 := (continuous_record.tendsto _).comp (point_helper hw h a i b k)
  refine le_of_tendsto_of_tendsto (((continuous_oscillation n).tendsto _).comp h1)
    (((continuous_oscillation m).tendsto _).comp h1) ?_
  filter_upwards [(hw.2 h).eventually_ge_atTop 100] with q hq
  rcases record_cases q.2.1.1 q.2.1.2 (unitOf c s φ h q) (perAt (unitOf c s φ h q)) a i b k with
    h0 | ⟨y,-,h0⟩
  · simp only [Function.comp, h0]; exact le_rfl
  · simp only [Function.comp, h0]
    exact osc_anti _ _ (by linarith) (perAt_pos hq).le hmn

end CriticalFK.P576
