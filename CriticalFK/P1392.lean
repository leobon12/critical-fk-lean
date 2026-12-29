import CriticalFK.P575Plan
import CriticalFK.P576Facts
import CriticalFK.P576Far
import CriticalFK.P581Main
import CriticalFK.P526Escape

/-! P1392 (Gap4 of the plan P575): if the exterior margin of the selected aperture is zero, then
the label comes back to an end of the list far away, and the walls hold up to a tight tolerance.
Near almost every point of the event one tolerance works for ALL late samples; the open sets on
which the tolerance `m` works increase to the event, so the portmanteau theorem gives the bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1392
open I01 S08 P574 P576

/-- Portmanteau with an exhaustion by open sets. -/
lemma cover {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] {P : ℕ → Measure Ω} {f : ℕ → Ω → X}
    (hf : ∀ n, Measurable (f n)) {ν : Measure X}
    (h : S03.WeakLimit (fun n => (P n).map (f n)) ν) (hν : IsProbabilityMeasure ν)
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (P n)) {G : ℕ → Set Ω}
    (hG : ∀ᶠ n in atTop, P n (G n)ᶜ = 0) {N : ℕ → ℕ → Set Ω}
    (hN : ∀ᶠ n in atTop, ∀ x ∈ G n, ∀ m m', m ≤ m' → x ∈ N n m → x ∈ N n m') {E : Set X}
    (hE : ∀ᵐ w ∂ν, w ∈ E → ∃ m, ∃ U, IsOpen U ∧ w ∈ U ∧
      ∀ᶠ n in atTop, ∀ x ∈ G n, f n x ∈ U → x ∈ N n m) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop, ν E ≤ P n (N n m) + ENNReal.ofReal ε := by
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp hN
  let V : ℕ → Set X := fun m => ⋃₀ {U | IsOpen U ∧
    ∀ n ≥ max m n₁, ∀ x ∈ G n, f n x ∈ U → x ∈ N n m}
  have hVo : ∀ m, IsOpen (V m) := fun m => isOpen_sUnion fun U hU => hU.1
  have hVm : Monotone V := by
    intro m m' hm
    refine sUnion_subset_sUnion fun U hU => ⟨hU.1,fun n hn x hx hxU => ?_⟩
    exact hn₁ n ((le_max_right _ _).trans hn) x hx m m' hm
      (hU.2 n ((max_le_max_right _ hm).trans hn) x hx hxU)
  have hcov : ν E ≤ ν (⋃ m, V m) := by
    refine measure_mono_ae ?_
    filter_upwards [hE] with w hw hwE
    obtain ⟨m,U,hU,hwU,hn⟩ := hw hwE
    obtain ⟨n₂,hn₂⟩ := eventually_atTop.mp hn
    refine mem_iUnion.mpr ⟨max m n₂, U, ⟨hU,fun n hn x hx hxU => ?_⟩, hwU⟩
    have h1 : max m n₂ ≤ n := (le_max_left _ _).trans hn
    exact hn₁ n ((le_max_right _ _).trans hn) x hx m _ (le_max_left _ _)
      (hn₂ n ((le_max_right _ _).trans h1) x hx hxU)
  have hε2 : ENNReal.ofReal (ε/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hsum : ENNReal.ofReal ε = ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have hpm : ∀ᶠ n in atTop, IsProbabilityMeasure ((P n).map (f n)) := hp.mono fun n hn =>
    (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 hn
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hVm
  have hev : ∀ᶠ m in atTop, ν E ≤ ν (V m) + ENNReal.ofReal (ε/2) := by
    by_cases h0 : ν (⋃ m, V m) = 0
    · exact Eventually.of_forall fun m => (hcov.trans h0.le).trans zero_le
    · filter_upwards [hlim.eventually (lt_mem_nhds
        (ENNReal.sub_lt_self (measure_ne_top _ _) h0 hε2))] with m hm
      exact hcov.trans (tsub_le_iff_right.mp hm.le)
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hev
  refine ⟨m₀,fun m hm => ?_⟩
  have h1 := weak_open_le h hν hpm (hVo m)
  have h2 : ∀ᶠ n in atTop, ν (V m) ≤ (P n).map (f n) (V m) + ENNReal.ofReal (ε/2) := by
    by_cases h0 : ν (V m) = 0
    · exact Eventually.of_forall fun n => h0.le.trans zero_le
    · filter_upwards [eventually_lt_of_lt_liminf
        ((ENNReal.sub_lt_self (measure_ne_top _ _) h0 hε2).trans_le h1)] with n hn
      exact tsub_le_iff_right.mp hn.le
  filter_upwards [h2, hG, eventually_ge_atTop (max m n₁)] with n h2 h3 h4
  rw [Measure.map_apply (hf n) (hVo m).measurableSet] at h2
  have h5 : P n (f n ⁻¹' V m) ≤ P n (N n m) := by
    refine (measure_mono (t := N n m ∪ (G n)ᶜ) fun x hx => ?_).trans
      ((measure_union_le _ _).trans (by rw [h3, add_zero]))
    by_cases hxG : x ∈ G n
    · obtain ⟨U,hU,hxU⟩ := hx
      exact Or.inl (hU.2 n h4 x hxG hxU)
    · exact Or.inr hxG
  calc ν E ≤ ν (V m) + ENNReal.ofReal (ε/2) := hm₀ m hm
    _ ≤ P n (N n m) + ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by rw [hsum, add_assoc]

/-- A small margin is attained at a state of the list. -/
lemma margin_state {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} (hP : 0 < P) {a : Fin d}
    {i : Fin 2} {past : Bool} {K : ℕ} {E : ℝ}
    (hk : (apertureReading z t r P a i past).kind ≠ .none)
    (h : (apertureReading z t r P a i past).margin K < ENNReal.ofReal E) :
    let T := z.trace
    let H := T.label (t a).toNat i
    let A := T.aperture H past (startAt past (t a).toNat r)
    ∃ u : ℕ, u ≤ T.steps.length ∧
      (if past then A.step ≤ u ∧ (u : ℝ) + (K+1)*r ≤ (t a).toNat
        else ((t a).toNat : ℝ) + (K+1)*r ≤ u ∧ u ≤ A.step+1) ∧
      min |((T.height u - H : ℤ) : ℝ)| |((H - T.floor u : ℤ) : ℝ)| < E * P := by
  intro T H A
  have hk' : A.kind ≠ .none := hk
  have h' : (if A.kind = .none then 0 else
      ⨅ (u : ℕ) (_ : u ≤ T.steps.length ∧
          if past then A.step ≤ u ∧ (u : ℝ) + (K+1)*r ≤ (t a).toNat
          else ((t a).toNat : ℝ) + (K+1)*r ≤ u ∧ u ≤ A.step+1),
        ENNReal.ofReal (min |((T.height u - H : ℤ) : ℝ)| |((H - T.floor u : ℤ) : ℝ)| / P)) <
      ENNReal.ofReal E := h
  rw [ite_eq_right hk'] at h'
  simp only [iInf_lt_iff] at h'
  obtain ⟨u,hu,hlt⟩ := h'
  exact ⟨u,hu.1,hu.2,(div_lt_iff₀ hP).mp (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1⟩

/-- The central oscillation bounds all increments up to one unit. -/
lemma osc_bound {X : S20.IntegerPath} {t : ℤ} {r P C : ℝ} (hP : 0 < P)
    (h : (S20.observeTangent X t r P).oscillation 0 < ENNReal.ofReal C) (k : ℤ)
    (hk : |k| ≤ ⌈r⌉) (a : Fin 2) : |((X (t+k) a - X t a : ℤ) : ℝ)| ≤ C * P := by
  have h1 := (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  rw [div_lt_iff₀ hP, P581.inner_zero, one_mul] at h1
  have h2 : (X (t+k) a - X t a).natAbs ≤ (Finset.Icc (-⌈r⌉) ⌈r⌉).sup fun k =>
      (Finset.univ : Finset (Fin 2)).sup fun a => (X (t + k) a - X t a).natAbs :=
    (Finset.le_sup (f := fun a => (X (t + k) a - X t a).natAbs) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 2)).sup
        fun a => (X (t + k) a - X t a).natAbs) (Finset.mem_Icc.mpr (abs_le.mp hk)))
  rw [← P580.natAbs_real]
  exact (Nat.cast_le.mpr h2).trans h1.le

/-- One sample: a small margin and a bounded core give the near link. -/
theorem sample_link {d : ℕ} {x : HelperSample} {t : Fin d → ℤ} {r P C : ℝ} {a : Fin d}
    {b : S21.Bit} {K : ℕ} {M : ℝ} (hC : 2 ≤ C) (hK : M + 1 ≤ K) (hM : 0 < M)
    (ht : ((t a).toNat : ℤ) = t a) (hPl : P580.Placed x.main ((t a).toNat : ℤ) 0 r P (6*C))
    (hk : (apertureReading x t r P a b.coordinate (!b.forward)).kind ≠ .none)
    (hm : (apertureReading x t r P a b.coordinate (!b.forward)).margin K < ENNReal.ofReal 1)
    (ho : (S20.observeTangent (labelPath x.main) (t a) r P).oscillation 0 < ENNReal.ofReal C) :
    ∃ (u : ℕ) (j : Fin 2), u ≤ x.main.word.length ∧
      S20.EndpointNearLink (labelPath x.main) (t a) u b.coordinate j (M*r) (C*P) := by
  have hr := hPl.time
  have hP1 := hPl.unit
  have hP : 0 < P := by linarith
  have hlen : x.trace.steps.length = x.main.word.length := P580.main_length x.main
  have htl : (t a).toNat < x.main.word.length := by
    have h1 := hPl.right
    have : (0:ℝ) < S20.windowOuter 0 * r := by unfold S20.windowOuter; push_cast; linarith
    push_cast at h1
    exact_mod_cast (by linarith : ((t a).toNat:ℝ) < x.main.word.length)
  obtain ⟨u,hu,hrange,hmin⟩ := margin_state hP hk hm
  rw [hlen] at hu
  have hce := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  have hKr : (⌈r⌉₊:ℝ) ≤ (K+1)*r ∧ M*r < (K+1)*r := by constructor <;> nlinarith
  have hcz : ((⌈r⌉₊ : ℕ) : ℤ) = ⌈r⌉ := Int.natCast_ceil_eq_ceil (by linarith)
  have hosc : ∀ m : ℕ, m ≤ ⌈r⌉₊ → ∀ i, |((labelPath x.main (((t a).toNat : ℤ) +
      S20.directionSign b.forward * m) i - labelPath x.main ((t a).toNat : ℤ) i : ℤ) : ℝ)| ≤
      1*(C*P) := by
    intro m hm i
    rw [ht, one_mul]
    refine osc_bound hP ho _ ?_ i
    rw [← hcz]
    cases b.forward <;> simp [S20.directionSign, hm]
  have key : ∃ j, ∀ A ≥ C*P, ∀ S < |(u:ℝ) - (t a).toNat|,
      S21.NearLink (labelPath x.main) ((t a).toNat : ℤ) u b.coordinate j S A := by
    refine P581.link x.main (R₀ := ⌈r⌉₊) (P := C*P) (M := 1) b
      htl hu ?_ ?_ ?_ ?_ hosc (by nlinarith) (by have := hPl.width; linarith)
    · cases hf : b.forward <;> simp only [hf, Bool.not_true, Bool.not_false, ite_true, ite_false,
          Bool.false_eq_true] at hrange ⊢
      · have : ((u + ⌈r⌉₊ : ℕ):ℝ) ≤ (t a).toNat := by push_cast; linarith [hrange.2, hKr.1]
        exact_mod_cast this
      · have : (((t a).toNat + ⌈r⌉₊ : ℕ):ℝ) ≤ u := by push_cast; linarith [hrange.1, hKr.1]
        exact_mod_cast this
    · intro v hv
      have hk' : (x.trace.aperture (x.trace.label (t a).toNat b.coordinate) (!b.forward)
        (startAt (!b.forward) (t a).toNat r)).kind ≠ .none := hk
      change x.trace.Inside (x.trace.label (t a).toNat b.coordinate) v ∨ v = u
      cases hf : b.forward <;> simp only [hf, Bool.not_true, Bool.not_false, ite_true, ite_false,
          Bool.false_eq_true, startAt] at hrange hv hk'
      · rcases P580.aperture_past_cases x.trace (H := x.trace.label (t a).toNat b.coordinate)
          ((t a).toNat - ⌈r⌉₊) with h | ⟨-,-,-,h⟩ | ⟨-,-,-,-,h⟩
        · exact absurd h hk'
        · exact Or.inl (h v (by omega))
        · rcases hv.1.eq_or_lt with h1 | h1
          · exact Or.inr h1.symm
          · exact Or.inl (h v (lt_of_le_of_lt hrange.1 h1) (by omega))
      · rcases P580.aperture_future_cases x.trace (H := x.trace.label (t a).toNat b.coordinate)
          ((t a).toNat + ⌈r⌉₊) with h | ⟨-,-,-,h⟩ | ⟨-,-,-,-,h⟩
        · exact absurd h hk'
        · exact Or.inl (h v hv.1 (by rw [hlen]; omega))
        · rcases hv.2.eq_or_lt with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (h v hv.1 (by have := hrange.2; omega))
    · refine lt_of_lt_of_le hmin ?_
      nlinarith
    · intro m hm
      have h1 := hosc m hm b.coordinate
      rw [one_mul] at h1
      exact (abs_le.mp h1).1
  obtain ⟨j,hj⟩ := key
  refine ⟨u,j,hu,?_⟩
  have h1 := hj (C*P) le_rfl (M*r) (by
    rw [lt_abs]
    cases hf : b.forward <;> simp only [hf, Bool.not_true, Bool.not_false, ite_true, ite_false,
      Bool.false_eq_true] at hrange
    · right; linarith [hrange.2, hKr.2]
    · left; linarith [hrange.1, hKr.2])
  rw [ht] at h1
  exact h1

lemma measurableSet_event : MeasurableSet
    {x : S20.PassageObservation | S20.ExactlyOnePositive x.main ∧ x.exteriorMargin = 0} := by
  have h := P575.measurable_observationTuple
  exact (h.fst P574.measurableSet_onePositive).inter
    (h.snd.snd.snd.snd.snd.fst (measurableSet_singleton 0))

lemma word_le (z : FiniteBalancedSample) : z.word.length ≤ F14.segmentBudget z.1 :=
  P526.segment_word_length _ _ _ |>.trans (by
    rw [show z.code.perimeter = z.1 from (P587.code_facts z.disk.1 z.disk.2).2.1])

theorem Gap4_of : CriticalFK.P575.Gap4 := by
  intro _ _ _ c buffers s interval hb hs hf φ ν hν a M ε hM hε
  have hP := hν.2.1
  have hl := P574.liftFacts c buffers s interval hs hf
  have hφ := hν.1.tendsto_atTop
  have hme : Measurable fun w : PassageArray c.moment => passageOf (w 0 a) :=
    measurable_passageOf.comp (P575.measurable_base 0 a)
  set S := passageSystem c buffers s interval φ ν a with hSdef
  have hkey : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
      ν ((fun w => passageOf (w 0 a)) ⁻¹'
        {x | S20.ExactlyOnePositive x.main ∧ x.exteriorMargin = 0}) ≤
      S20.typicalLaw c (helperExperiment c buffers s interval) (φ n) (S.nearLinkEvent n M m) +
        ENNReal.ofReal ε := by
    refine cover (f := fun n => passageReading c (s (φ n))) (N := fun n m => S.nearLinkEvent n M m)
      (G := fun n => Deep c buffers s interval (φ n)) (fun n => measurable_of_countable _)
      hν.2.2 hP (hφ.eventually (typical_prob hs hl)) (hφ.eventually (deep_null hs hf)) ?_ ?_ hε
    · filter_upwards [hφ.eventually (deep_placed (interval := interval) hb hs 0 le_rfl 0)]
        with n hn x hx m m' hm
      obtain ⟨-,hPl,-⟩ := hn x hx a
      rintro ⟨q,i,j,h0,h1,h2,h3,h4⟩
      have h5 : (m:ℝ) * levelPerimeter c (s (φ n)) x.2 ≤ m' * levelPerimeter c (s (φ n)) x.2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (zero_le_one.trans hPl.unit)
      refine ⟨q,i,j,h0,h1,h2,h3.trans h5,fun u hu hu' => ?_⟩
      obtain ⟨h6,h7⟩ := h4 u hu hu'
      exact ⟨(sub_le_sub_left h5 _).trans h6,(sub_le_sub_left h5 _).trans h7⟩
    · filter_upwards [aperture_far hb hs hl hf hν a] with w hfar hw
      obtain ⟨he,hz⟩ := hw
      have he' : S20.ExactlyOnePositive (w 0 a).main := he
      obtain ⟨-,hk⟩ := hfar he'
      set b := positiveHalf (w 0 a).main with hbdef
      set K := ⌈M⌉₊ + 1 with hKdef
      have hz' : ((w 0 a).aperture b.coordinate (!b.forward)).margin K = 0 :=
        le_antisymm ((le_iSup (fun K => ((w 0 a).aperture b.coordinate (!b.forward)).margin K) K).trans
          (le_of_eq hz)) zero_le
      obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (he'.1.1 0).ne
      have hap := continuous_apertureAt (d := c.moment) a b.coordinate (!b.forward) 0
      have hmain : Continuous fun y : PassageArray c.moment => (y 0 a).main.oscillation 0 :=
        (P580.continuous_osc 0).comp (continuous_main.comp
          ((continuous_apply a).comp (continuous_apply 0)))
      have hmarg : Continuous fun g : ApertureReading c.moment => g.margin K :=
        (continuous_apply K).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (apertureHomeo c.moment).continuous)))
      refine ⟨m+2, {y | (y 0 a).main.oscillation 0 < ENNReal.ofReal ((m+2 : ℕ):ℝ)} ∩
        ({y | ((y 0 a).aperture b.coordinate (!b.forward)).margin K < ENNReal.ofReal 1} ∩
         {y | ((y 0 a).aperture b.coordinate (!b.forward)).kind ≠ S20.TransferKind.none}),
        (isOpen_lt hmain continuous_const).inter
          ((isOpen_lt (hmarg.comp hap) continuous_const).inter
            ((isOpen_discrete {k | k ≠ S20.TransferKind.none}).preimage
              (continuous_kind.comp hap))), ⟨?_,?_,hk⟩, ?_⟩
      · show (w 0 a).main.oscillation 0 < _
        rw [ENNReal.ofReal_natCast]
        exact hm.trans_le (Nat.cast_le.mpr (by omega))
      · show ((w 0 a).aperture b.coordinate (!b.forward)).margin K < _
        rw [hz']; simp
      · have hC : (2:ℝ) ≤ ((m+2 : ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        filter_upwards [hφ.eventually (deep_placed (interval := interval) hb hs 0
          (K := 6*((m+2 : ℕ):ℝ)) (by linarith) 0)] with n hn x hx ⟨h1,h2,h3⟩
        obtain ⟨ht,hPl,-⟩ := hn x hx a
        simp only [mem_ofPred_eq] at h1 h2 h3
        rw [reading_main] at h1 h2 h3
        obtain ⟨u,j,hu,hlink⟩ := sample_link hC (by
          rw [hKdef]; push_cast; linarith [Nat.le_ceil M]) hM ht hPl h3 h2 h1
        refine ⟨u,b.coordinate,j,Int.natCast_nonneg u,?_,hlink⟩
        have h4 := word_le x.1.1.main
        rw [hx.2.1] at h4
        show ((u:ℤ):ℝ) ≤ (F14.segmentBudget (s (φ n)).p : ℝ)
        exact_mod_cast hu.trans h4
  obtain ⟨m₀,hm₀⟩ := hkey
  refine ⟨((m₀+1 : ℕ):ℝ), by positivity, ?_⟩
  filter_upwards [hm₀ (m₀+1) (Nat.le_succ _)] with n hn
  refine le_trans (le_of_eq ?_) hn
  exact Measure.map_apply hme measurableSet_event

end CriticalFK.P1392
