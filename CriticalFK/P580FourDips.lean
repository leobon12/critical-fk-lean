import CriticalFK.P580Small
import CriticalFK.P580Null

/-! P580: the criterion for null sets of limit readings, and the exclusion of four dips (P10.13(A),
p. 196). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

instance : Countable PassageCase :=
  Function.Injective.countable (β := S20.RecordRegime × ℚ × S20.TransferKind × S21.Bit × ℕ)
    (f := fun e => (e.regime,e.bound,e.kind,e.half,e.prescription)) (by
      rintro ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      rfl)

/-- A set of limit readings is null if, near each of its points, all late bad bases outside events of
vanishing probability have a regular buffered record of one fixed type. -/
theorem passage_null {N : IncidenceNames} (hN : CertificatesFor N) (h13 : U10_5_failure_actual)
    (hG : I01.SegmentGeometryRealization) (hb : buffers.Admissible)
    (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (hx : CriticalExponent c.xi) {φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment)
    (Bad : PassageCase → ℕ → Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ))
    (hBad : ∀ e, e.Valid c.moment → Tendsto (fun n =>
      S20.typicalLaw c (helperExperiment c buffers s interval) n (Bad e n)) atTop (𝓝 0))
    (E : Set (PassageArray c.moment))
    (hE : ∀ x ∈ E, ∃ e, PassageCase.Valid e c.moment ∧ ∃ U ∈ 𝓝 (x 0 a), ∀ᶠ n in atTop,
      ∀ z ∈ Late c buffers s interval n, z ∉ Bad e n → passageReading c (s n) z 0 a ∈ U →
        z ∈ Recorded c s a e n) : ν E = 0 := by
  obtain ⟨hφ,hνp,hw⟩ := hν
  let G : {e : PassageCase // e.Valid c.moment} → ℕ →
      Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) := fun e n =>
    (Late c buffers s interval (φ n))ᶜ ∪ Bad e.1 (φ n) ∪
      (Late c buffers s interval (φ n) ∩ Recorded c s a e.1 (φ n))
  refine null_of_local (μ := fun n => S20.typicalLaw c (helperExperiment c buffers s interval) (φ n))
    (hφ.tendsto_atTop.eventually (P574.typical_prob hs (P574.liftFacts c buffers s interval hs hf)))
    (f := fun n => passageReading c (s (φ n))) (fun n => measurable_of_countable _) hνp hw G ?_ E ?_
  · intro e
    have h1 : Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n
        (Late c buffers s interval n)ᶜ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((late_null hG hs hf).mono fun n h => h.symm)
    have h2 := ((h1.add (hBad e.1 e.2)).add
      (recorded_null hN h13 hb hs hf hx a e.2)).comp hφ.tendsto_atTop
    simp only [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
    exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
  · intro x hx
    obtain ⟨e,he,U,hU,hn⟩ := hE x hx
    refine ⟨⟨e,he⟩, (fun y : PassageArray c.moment => y 0 a) ⁻¹' U,
      ((continuous_apply a).comp (continuous_apply 0)).continuousAt.preimage_mem_nhds hU, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually hn] with n hn z hz
    by_cases h1 : z ∈ Late c buffers s interval (φ n)
    · by_cases h2 : z ∈ Bad e (φ n)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, hn z h1 h2 hz⟩
    · exact Or.inl (Or.inl h1)

/-- The main record at shift zero is read in the units of the sampled level. -/
theorem reading_main (z : (HelperSample × (Fin c.moment → ℤ)) × ℤ) (n : ℕ) (a : Fin c.moment) :
    passageReading c (s n) z 0 a =
      { main := S20.observeTangent (labelPath z.1.1.main) (z.1.2 a) (levelTime c (s n) z.2)
          (levelPerimeter c (s n) z.2)
        aperture := apertureReading z.1.1 z.1.2 (levelTime c (s n) z.2)
          (levelPerimeter c (s n) z.2) a } := by
  simp only [passageReading, add_zero]; rfl

/-- `Near` for the main part of the readings. -/
theorem near_main {d : ℕ} {x : BaseReading d} {Q : S20.IntegerPath → ℤ → ℝ → ℝ → Prop}
    (h : Near x.main Q) : ∃ r₀ : ℝ, ∀ᶠ y in 𝓝 x, ∀ X t r P, r₀ ≤ r → 0 < P →
      S20.observeTangent X t r P = y.main → Q X t r P := by
  obtain ⟨r₀,-,h⟩ := h
  exact ⟨r₀, P574.continuous_main.continuousAt.eventually h⟩

theorem rat_below {x : ℝ} (hx : 0 < x) : ∃ q : ℚ, 0 < q ∧ (q:ℝ) ≤ x := by
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn hx
  exact ⟨q, by exact_mod_cast h1, h2.le⟩

theorem rat_above (x : ℝ) : ∃ q : ℚ, 0 < q ∧ x ≤ (q:ℝ) := by
  obtain ⟨q,h⟩ := exists_rat_gt (max x 0)
  exact ⟨q, by exact_mod_cast (le_max_right _ _).trans_lt h, (le_max_left _ _).trans h.le⟩

/-- Four dips give a regular buffered record of the type without helper and transfer. -/
theorem four_dips (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (a : Fin c.moment)
    {x : BaseReading c.moment} (h : S20.FourDips x.main) :
    ∃ e, PassageCase.Valid e c.moment ∧ ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∀ z ∈ Late c buffers s interval n, passageReading c (s n) z 0 a ∈ U →
        z ∈ Recorded c s a e n := by
  obtain ⟨D₀,hD₀,hD⟩ := near_shape h.1 (dips := fun _ => True) fun b _ => h.2 b
  obtain ⟨D,hD0,hDD⟩ := rat_below hD₀
  obtain ⟨j₀,hj⟩ := hD D (by exact_mod_cast hD0) hDD
  obtain ⟨M₀,-,hM⟩ := hj (max j₀ 1) (le_max_left _ _)
  set j := max j₀ 1 with hjdef
  obtain ⟨M,hM0,hMM⟩ := rat_above M₀
  obtain ⟨r₀,hN⟩ := near_main (hM M hMM)
  let e : PassageCase := ⟨reg D j, M, .none, ⟨0,true⟩, 0⟩
  have hd : 0 < c.moment := hs.1.2.2.2.2.2.2.1
  refine ⟨e, ⟨reg_valid hD0 (le_max_right _ _), hM0, by simp [e], by simp only [e]; omega,
    by simp [e], by simp [e]⟩, _, hN, ?_⟩
  have hD' : (0:ℝ) < D := by exact_mod_cast hD0
  have hM' : (0:ℝ) < M := by exact_mod_cast hM0
  filter_upwards [placed (interval := interval) hb hs j (K := 24*D + 4*M + 20) (by linarith) r₀]
    with n hn z hz hU
  obtain ⟨ht,hP,hg,hr,-⟩ := hn z hz a
  set r := levelTime c (s n) z.2
  set P := levelPerimeter c (s n) z.2
  have hP0 : 0 < P := zero_lt_one.trans_le hP.unit
  have hS := hU _ _ _ _ hr hP0 (congrArg BaseReading.main (reading_main z n a)).symm
  rw [← ht] at hS
  set w := actualView e r a z.1 with hw
  have hT : w.trace = balancedTrace z.1.1.main.code := rfl
  have hq : e.hasHelper = false := by simp [PassageCase.hasHelper, e]
  have hreg := main_regular (e := e) (w := w) rfl hT hS hP (fun _ _ => trivial)
    (fun h => absurd rfl h) (by simp [passageRecord, e]) (by
      rw [hq]; simp [passageRecord, hq])
  refine ⟨hreg, ?_⟩
  obtain ⟨h1,h2⟩ := main_buffers (e := e) (w := w) rfl hT hS hP hD0 hM0 rfl
  have hfit : w.Fits e := by
    refine ⟨by simp [hw, actualView, e], fun h => ?_⟩
    rw [hq] at h; simp at h
  have hbig : ((e.regime.exterior : ℝ)) * P < ((⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1 : ℤ) : ℝ) := by
    have hi : (0:ℝ) ≤ e.regime.inset := by
      simp only [e, reg]; push_cast; positivity
    have := Int.le_ceil (((e.regime.exterior : ℝ) + e.regime.inset + 1) * P)
    push_cast
    nlinarith
  obtain ⟨-,ho,-,-⟩ := cuts (e := e) (w := w) rfl hT hS hP
  have hl := main_length z.1.1.main
  have hoj : (e.regime.outerBefore : ℝ) = S20.windowOuter j ∧
      (e.regime.outerAfter : ℝ) = S20.windowOuter j ∧ (e.regime.eta : ℝ) = S20.windowInner j := by
    simp only [e, reg, S20.windowOuter, S20.windowInner]; push_cast; exact ⟨rfl,rfl,rfl⟩
  have hk : e.kind = .none := rfl
  unfold buffersOf
  rw [ite_eq_right (not_not.2 hfit)]
  refine ⟨zero_lt_one.trans_le hP.time, hP0, by simpa using h1, fun h => by rw [hq] at h; simp at h,
    ?_, fun h => by simp [hk] at h, by rw [hoj.2.2]; exact hg, ?_, ?_⟩
  · intro i
    dsimp only
    rw [ite_eq_right (by simp), add_zero]
    by_cases hi : i = 3
    · rw [ite_eq_left hi]; exact h2
    · rw [ite_eq_right hi, ite_eq_left hk]; exact hbig
  · rw [hoj.1]
    have := hP.left
    simp only [Nat.cast_zero, zero_add, Int.cast_natCast] at this ⊢
    exact this
  · rw [hoj.2.1]
    have := hP.right
    dsimp only
    rw [hT, hl]
    simp only [Nat.cast_zero, add_zero, Int.cast_natCast] at this ⊢
    exact this

/-- P10.13(A) for the repaired text. -/
theorem allDip_null {N : IncidenceNames} (hN : CertificatesFor N) (h13 : U10_5_failure_actual)
    (hG : I01.SegmentGeometryRealization) (hb : buffers.Admissible)
    (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (hx : CriticalExponent c.xi) {φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment) :
    ν {x | S20.FourDips (x 0 a).main} = 0 := by
  refine passage_null hN h13 hG hb hs hf hx hν a (fun _ _ => ∅) (fun _ _ => by simp) _ fun x h => ?_
  obtain ⟨e,he,U,hU,hn⟩ := four_dips (interval := interval) hb hs a h
  exact ⟨e,he,U,hU,hn.mono fun n hn z hz _ => hn z hz⟩

end CriticalFK.P580
