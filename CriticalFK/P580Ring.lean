import CriticalFK.P580Small
import CriticalFK.P394
import CriticalFK.P509

/-! P580: all rings of the main segment have unit slope on the scale `P`, except on an event of
vanishing typical probability (p. 184: the lift costs only a power of the scale). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01 F14 S19 P394

/-- Ring steps of bounded length with a short chunk whose sum is not close to its length. -/
def BadStep (L : ℕ) (D ε P : ℝ) : Set Step :=
  {x | ∃ side runs, x = .face side runs ∧ runs.length ≤ L ∧ runs ∈ badChunks D ε P}

theorem raw_total : ∑' x : Step, rawAtom x ≤ 1 := by
  have h1 : ∀ x : Step, rawAtom x = ∑' a : S08.RawMove, if S08.forgetStep x = a then rawAtom x else 0 :=
    fun x => by rw [tsum_ite_eq']
  rw [tsum_congr h1, ENNReal.tsum_comm, tsum_congr P509.marks_sum]
  have h2 := (P509.rawMove_prob).measure_univ
  unfold S08.rawMoveLaw at h2
  rw [Measure.sum_apply _ .univ] at h2
  refine le_of_eq (Eq.trans (tsum_congr fun a => ?_) h2)
  simp [P509.mv]

theorem raw_face (side : Side) (runs : List ℕ) : rawAtom (.face side runs) ≤
    ENNReal.ofReal (S03.cStar⁻¹ ^ 2) * S08.ringMass S03.f runs.length runs := by
  unfold rawAtom S08.markedWeight S08.ringMass
  rw [ite_eq_left rfl, ← ENNReal.ofReal_mul (sq_nonneg _)]
  dsimp only
  split_ifs
  · exact (congrArg ENNReal.ofReal (mul_assoc _ _ _)).le
  · simp

/-- Weight of one bad ring step. -/
def badWeight (L : ℕ) (κ P : ℝ) : ℝ :=
  2 * ((L+1 : ℝ) * (S03.cStar⁻¹ ^ 2 * (4 * (L+1 : ℝ)^2 * Real.exp (-κ*P))))

theorem badWeight_nonneg (L : ℕ) (κ P : ℝ) : 0 ≤ badWeight L κ P := by
  unfold badWeight; positivity

theorem bad_step_sum (L : ℕ) {D ε P t : ℝ} (hP : 0 ≤ P) (ht : 0 ≤ t) (ht8 : t ≤ 1/8)
    (htD : 3*t*D ≤ ε/2) : ∑' x : Step, (if x ∈ BadStep L D ε P then rawAtom x else 0) ≤
      ENNReal.ofReal (badWeight L (t*ε/2) P) := by
  set B : ℝ≥0∞ := ENNReal.ofReal ((L+1 : ℝ) * (S03.cStar⁻¹ ^ 2 *
    (4 * (L+1 : ℝ)^2 * Real.exp (-(t*ε/2)*P)))) with hB
  have hside : ∀ side : Side, ∑' runs : List ℕ,
      (if Step.face side runs ∈ BadStep L D ε P then rawAtom (.face side runs) else 0) ≤ B := by
    intro side
    have h1 : ∀ runs : List ℕ, (if Step.face side runs ∈ BadStep L D ε P then
        rawAtom (.face side runs) else 0) ≤ ∑ k ∈ Finset.range (L+1),
          ENNReal.ofReal (S03.cStar⁻¹ ^ 2) * (badChunks D ε P).indicator (S08.ringMass S03.f k) runs := by
      intro runs
      split_ifs with h
      · obtain ⟨s',r',he,hl,hb⟩ := h
        obtain ⟨rfl,rfl⟩ := Step.face.inj he
        refine (raw_face side runs).trans ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun k => ENNReal.ofReal (S03.cStar⁻¹ ^ 2) *
          (badChunks D ε P).indicator (S08.ringMass S03.f k) runs) (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        rw [indicator_of_mem hb]
      · exact zero_le
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp_rw [ENNReal.tsum_mul_left]
    have h2 : ∀ k ∈ Finset.range (L+1), ENNReal.ofReal (S03.cStar⁻¹ ^ 2) *
        (∑' r, (badChunks D ε P).indicator (S08.ringMass S03.f k) r) ≤
        ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * (4 * (L+1 : ℝ)^2 * Real.exp (-(t*ε/2)*P))) := by
      intro k hk
      have hk' : (k:ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      refine mul_le_mul_right ((tilted_numerator P73.E3_3_of hP ht ht8 htD k).trans
        (ENNReal.ofReal_le_ofReal ?_)) _
      gcongr
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul, hB, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast; rfl
  rw [tsum_step]
  have h3 : ∀ side j, (if Step.bridge side j ∈ BadStep L D ε P then rawAtom (.bridge side j) else 0) = 0 := by
    intro side j
    refine ite_eq_right ?_
    rintro ⟨_,_,h,-⟩
    exact absurd h (by simp)
  simp only [h3, tsum_zero, zero_add]
  rw [tsum_side]
  refine (add_le_add (hside _) (hside _)).trans_eq ?_
  rw [← two_mul, hB, badWeight, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]

/-- Strong Markov inequality for the presence of a bad step in a stopped word. -/
theorem stopped_bad (p : ℕ) (B : Set Step) {β : ℝ≥0∞}
    (hβ : ∑' x : Step, (if x ∈ B then rawAtom x else 0) ≤ β) : ∀ (t s : ℕ),
    (∑' w : Word, (if IsSegmentFrom p t s w then (w.map rawAtom).prod else 0) ≤ 1) ∧
    ∑' w : Word, (if IsSegmentFrom p t s w ∧ ∃ x ∈ w, x ∈ B then (w.map rawAtom).prod else 0) ≤ t * β := by
  intro t
  induction t with
  | zero =>
    intro s
    constructor
    · rw [tsum_eq_single []]
      · simp [IsSegmentFrom]
      · intro w hw; simp [IsSegmentFrom, hw]
    · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun w => ite_eq_right ?_) zero_le
      rintro ⟨h,x,hx,-⟩
      simp only [IsSegmentFrom] at h
      rw [h] at hx; simp at hx
  | succ t ih =>
    intro s
    constructor
    · rw [P509.word_split]
      by_cases hb : InBand p s
      · rw [ite_eq_right (by simp [IsSegmentFrom, hb]), zero_add]
        refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) raw_total
        calc _ ≤ ∑' w : Word, rawAtom a *
              (if IsSegmentFrom p t (a.next s) w then (w.map rawAtom).prod else 0) := by
              refine ENNReal.tsum_le_tsum fun w => ?_
              by_cases hw : IsSegmentFrom p t (a.next s) w
              · rw [ite_eq_left hw]
                split_ifs
                · simp
                · exact zero_le
              · rw [ite_eq_right (fun h => hw h.2.2)]; exact zero_le
          _ ≤ rawAtom a * 1 := by
              rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (ih _).1 _
          _ = _ := mul_one _
      · have h1 : ∀ (b : Step) (w : Word), ¬ IsSegmentFrom p (t+1) s (b :: w) := fun b w h => hb h.1
        simp only [h1, ite_false, tsum_zero, add_zero]
        split_ifs <;> simp
    · rw [P509.word_split, ite_eq_right (by rintro ⟨-,x,hx,-⟩; simp at hx), zero_add]
      calc _ ≤ ∑' a : Step, ((if a ∈ B then rawAtom a else 0) + rawAtom a * (t*β)) := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            calc _ ≤ ∑' w : Word, ((if a ∈ B then rawAtom a else 0) *
                    (if IsSegmentFrom p t (a.next s) w then (w.map rawAtom).prod else 0) +
                  rawAtom a * (if IsSegmentFrom p t (a.next s) w ∧ ∃ x ∈ w, x ∈ B then
                    (w.map rawAtom).prod else 0)) := by
                  refine ENNReal.tsum_le_tsum fun w => ?_
                  by_cases h : IsSegmentFrom p (t+1) s (a :: w) ∧ ∃ x ∈ a :: w, x ∈ B
                  · rw [ite_eq_left h, List.map_cons, List.prod_cons]
                    obtain ⟨hs,x,hx,hxB⟩ := h
                    have hs' : IsSegmentFrom p t (a.next s) w := hs.2.2
                    rcases List.mem_cons.1 hx with rfl | hx
                    · rw [ite_eq_left hxB, ite_eq_left hs']; exact le_self_add
                    · rw [ite_eq_left (show IsSegmentFrom p t (a.next s) w ∧ ∃ x ∈ w, x ∈ B from
                        ⟨hs',x,hx,hxB⟩)]
                      exact le_add_self
                  · rw [ite_eq_right h]; exact zero_le
              _ ≤ _ := by
                  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
                  refine add_le_add ?_ (mul_le_mul_right (ih _).2 _)
                  exact (mul_le_mul_right (ih _).1 _).trans_eq (mul_one _)
        _ ≤ β + 1 * (t*β) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
            exact add_le_add hβ (mul_le_mul_left raw_total _)
        _ = _ := by push_cast; ring

theorem finite_word (p : ℕ) (W : Set Word) : finiteBalancedLaw p {z | z.word ∈ W} ≤
    ∑' w : Word, if w ∈ W then wordMass p w else 0 := by
  have h1 : ∀ w, finiteBalancedLaw p {z | z.word = w} = wordMass p w := by
    intro w
    rw [P509.law_eq, Measure.map_apply (P509.read_measurable p) .of_discrete, ← P509.word_event]
    have h3 : P509.readSample p ⁻¹' {z | z.word = w} =
        {x : S03.Disk p × (ℕ → Bool) | (balancedSegment (diskCode x.1 x.2)).word = w} ×ˢ univ := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true, P509.read_word]
    rw [h3, Measure.prod_prod, measure_univ, mul_one]
  have h2 : {z : FiniteBalancedSample | z.word ∈ W} ⊆ ⋃ w : W, {z | z.word = w} := fun z hz =>
    mem_iUnion.2 ⟨⟨_,hz⟩,rfl⟩
  refine (measure_mono h2).trans ((measure_iUnion_le _).trans ?_)
  simp_rw [h1]
  rw [tsum_subtype W (wordMass p)]
  exact le_of_eq (tsum_congr fun w => by rw [indicator_apply])

/-- A bad ring of bounded length in the main segment. -/
theorem word_bad : ∃ (C : ℝ) (p₀ : ℕ), 0 < C ∧ ∀ p ≥ p₀, 0 < p → ∀ (B : Set Step) (β : ℝ≥0∞),
    ∑' x : Step, (if x ∈ B then rawAtom x else 0) ≤ β →
      finiteBalancedLaw p {z | ∃ x ∈ z.word, x ∈ B} ≤ ENNReal.ofReal C * (segmentBudget p * β) := by
  obtain ⟨C,hC,p₀,h⟩ := P386.StoppedDomination_of
  refine ⟨C,p₀,hC,fun p hp hp0 B β hβ => ?_⟩
  refine (finite_word p {w | ∃ x ∈ w, x ∈ B}).trans ?_
  refine le_trans ?_ (mul_le_mul_right (stopped_bad p B hβ (segmentBudget p) p).2 _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw : ∃ x ∈ w, x ∈ B
  · rw [ite_eq_left (show w ∈ {w : Word | ∃ x ∈ w, x ∈ B} from hw)]
    refine (h p hp w).trans (mul_le_mul_right ?_ _)
    unfold rawStoppedAtom
    by_cases hs : IsSegment p (segmentBudget p) w
    · rw [ite_eq_left hs, ite_eq_left ⟨hs.2.2,hw⟩]
    · rw [ite_eq_right hs]; exact zero_le
  · rw [ite_eq_right (show ¬ w ∈ {w : Word | ∃ x ∈ w, x ∈ B} from hw)]; exact zero_le

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- The event of a ring without unit slope at the sampled level. -/
def BadRing (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (D ε : ℝ) (n : ℕ) :
    Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) :=
  {z | ∃ x ∈ z.1.1.main.word, x ∈ BadStep (2*(s n).p+2) D ε (levelPerimeter c (s n) z.2)}

theorem levelAverage_le {n : ℕ} {f : ℤ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ i ∈ S20.logLevels c (s n), f i ≤ B) : levelAverage c (s n) f ≤ B := by
  unfold levelAverage
  refine ENNReal.div_le_of_le_mul ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

/-- The numerical limit. -/
theorem ring_limit (hs : S20.AdmissibleSequence c s) {c₀ C κ : ℝ} (hc₀ : 0 ≤ c₀) (hC : 0 < C)
    (hκ : 0 < κ) : ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      Real.exp (c₀ * (s n).N) * (C * (segmentBudget (s n).p *
        badWeight (2*(s n).p+2) κ (levelPerimeter c (s n) i))) ≤ g n := by
  have hδ := (P398.valid_facts hs.1).1
  set δ := c.exponents.delta with hδd
  set K : ℝ := C * (2 * (S03.cStar⁻¹ ^ 2 * 4)) * 5^3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((c₀+4)/(δ/2)) κ hκ).comp
    ((tendsto_rpow_atTop (half_pos hδ)).comp hs.2.1)).const_mul K
  rw [mul_zero] at hlim
  refine ⟨_,hlim,?_⟩
  have hl : Tendsto (fun n => Real.log ((s n).p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.2.2.1)
  filter_upwards [P398.units hs 0, P398.logs_large hs 0 5, hl.eventually_ge_atTop 6, hs.2.2.2.2,
    levelTime_large hs 1] with n h1 h2 h3 h4 h5 i hi
  have hy := interval_sub hs.1 (s n) (level_interval hs.1 hi)
  obtain ⟨hT,h6,h7,h8,-,-⟩ := h1 _ hy.1 hy.2
  obtain ⟨-,h9⟩ := h2 _ hy
  obtain ⟨hP1,-,-,h10⟩ := h4
  set q := (s n).pStar
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hP1.le
  have hk0 : (0:ℝ) ≤ (s n).k := Nat.cast_nonneg _
  have hp0 : (0:ℝ) < (s n).p := by
    rcases Nat.eq_zero_or_pos (s n).p with h | h
    · rw [h] at h3; simp at h3; linarith
    · exact_mod_cast h
  have hpq : ((s n).p:ℝ) ≤ q := by
    rw [← Real.log_le_log_iff hp0 hq0]; linarith
  have hp1 : (1:ℝ) ≤ (s n).p := by exact_mod_cast (show 0 < (s n).p by exact_mod_cast hp0)
  have hN : Real.exp (c₀ * (s n).N) ≤ q ^ c₀ := by
    rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc₀)
    nlinarith
  have hr : q ^ (δ/2) ≤ levelTime c (s n) i := by
    have h11 : 0 < levelTime c (s n) i := mul_pos hT (Real.exp_pos _)
    rw [Real.rpow_def_of_pos hq0, ← Real.exp_log h11]
    refine Real.exp_le_exp.2 ?_
    change _ ≤ Real.log (S20.tangentTime (s n) (Real.log c.shellRatio * i))
    linarith
  have hpi := P398.pi_sq_bounds
  have hPr : levelTime c (s n) i ≤ levelPerimeter c (s n) i := by
    change levelTime c (s n) i ≤ 2 / Real.pi ^ 2 * levelTime c (s n) i * Real.log (levelTime c (s n) i)
    change 5 ≤ Real.log (levelTime c (s n) i) at h9
    have h12 : (1:ℝ)/5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h13 := h5 i hi
    have h14 : 1/5 * levelTime c (s n) i ≤ 2 / Real.pi ^ 2 * levelTime c (s n) i :=
      mul_le_mul_of_nonneg_right h12 (by linarith)
    nlinarith
  have hseg : (segmentBudget (s n).p : ℝ) ≤ q := by
    refine ((P398.budget_bounds h3).2.trans ?_).trans hpq
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hL : ((2*(s n).p+2 : ℕ) : ℝ) + 1 ≤ 5*q := by push_cast; linarith
  have hexp : Real.exp (-κ * levelPerimeter c (s n) i) ≤ Real.exp (-κ * q ^ (δ/2)) :=
    Real.exp_le_exp.2 (by nlinarith [hr.trans hPr])
  have hpow : (q ^ (δ/2)) ^ ((c₀+4)/(δ/2)) = q ^ c₀ * q ^ 4 := by
    rw [← Real.rpow_mul hq0.le, mul_div_cancel₀ _ (half_pos hδ).ne', Real.rpow_add hq0]
    norm_cast
  simp only [Function.comp_apply]
  rw [hpow]
  unfold badWeight
  calc _ ≤ q ^ c₀ * (C * (q * (2 * ((5*q) * (S03.cStar⁻¹ ^ 2 * (4 * (5*q)^2 *
        Real.exp (-κ * q ^ (δ/2)))))))) := by gcongr
    _ = _ := by rw [hK]; ring

theorem ring_null (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) : Tendsto (fun n =>
      S20.typicalLaw c (helperExperiment c buffers s interval) n (BadRing c s D ε n)) atTop (𝓝 0) := by
  obtain ⟨c₀,hc₀,h⟩ := P574.lifted_bound hs (P574.liftFacts c buffers s interval hs hf)
  obtain ⟨C,p₀,hC,hword⟩ := word_bad
  set t := min (1/8) (ε/(6*D)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have htD : 3*t*D ≤ ε/2 := by
    have : t ≤ ε/(6*D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨g,hg,hbound⟩ := ring_limit hs hc₀ hC (show 0 < t*ε/2 by positivity)
  have hg' : Tendsto (fun n => ENNReal.ofReal (g n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, typical_level (h.mono fun n h => h.2.1), hbound,
    hs.2.2.1.eventually_ge_atTop (max p₀ 1), perimeter_bounds hs one_pos] with n h1 h2 h3 h4 h5
  rw [h2]
  refine levelAverage_le fun i hi => ?_
  have hP : 0 ≤ levelPerimeter c (s n) i := zero_le_one.trans (h5 i hi).1
  set β := ENNReal.ofReal (badWeight (2*(s n).p+2) (t*ε/2) (levelPerimeter c (s n) i)) with hβ
  have h6 := hword (s n).p ((le_max_left _ _).trans h4) ((le_max_right _ _).trans h4) _ β
    (bad_step_sum (2*(s n).p+2) hP ht0.le (min_le_left _ _) htD)
  have h7 : ∀ u, helperLaw c.moment (s n).p {x | (x,u) ∈ {x : HelperSample × (Fin c.moment → ℤ) |
      (x,i) ∈ BadRing c s D ε n}} ≤ ENNReal.ofReal C * (segmentBudget (s n).p * β) := by
    intro u
    rw [← (P572.HelperProbability_of c.moment (s n).p).2,
      Measure.map_apply (measurable_of_countable _) .of_discrete] at h6
    exact h6
  refine (h1.2.2 _ _ h7).trans ?_
  rw [hβ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (h3 i hi)

end CriticalFK.P580
