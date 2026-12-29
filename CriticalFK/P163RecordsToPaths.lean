import CriticalFK.P163RecordLaws
import CriticalFK.P163RegularBoxes

/-! Converging compact-prefix records give local J1 convergence before the
random lifetime, using a rational cut chosen separately for each prefix. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08
attribute [local instance] vectorMetric

lemma records_coordinate_tendsto {P : ℕ → ℝ} {b : ℕ → SideLengths}
    {w : ℕ → PeelingSequence} {v : S07.CornerPath}
    (hc : Tendsto (fun n => peelingRecord (P n) (b n) (w n)) atTop (𝓝 (cornerRecord v)))
    (i : RecordIndex) :
    Tendsto (fun n => peelingObservation (P n) (b n) (recordCut i) (recordTest i) (w n))
      atTop (𝓝 (cornerObservation (recordCut i) (recordTest i) v)) := by
  obtain ⟨j, rfl⟩ := recordIndex_surjective i
  exact (tendsto_pi_nhds.mp hc) j

lemma records_prefix_tendsto {P : ℕ → ℝ} {b : ℕ → SideLengths}
    {w : ℕ → PeelingSequence} {v : S07.CornerPath} (hv : S07.CornerRegular v)
    (hc : Tendsto (fun n => peelingRecord (P n) (b n) (w n)) atTop (𝓝 (cornerRecord v)))
    (q : ℚ) (hh : (Real.toNNReal (q : ℝ) : ℝ≥0∞) < v.1) :
    Tendsto (fun n => stopVector (Real.toNNReal (q : ℝ)) (sequencePath (P n) (b n) (w n)))
      atTop (𝓝 (stopVector (Real.toNNReal (q : ℝ)) (vectorVersion v.2))) := by
  obtain ⟨k, hk⟩ := regular_record_box hv q hh
  let H := Real.toNNReal (q : ℝ)
  let X : ℕ → VectorPath := fun n => stopVector H (sequencePath (P n) (b n) (w n))
  let x := stopVector H (vectorVersion v.2)
  let a : ℕ → ℝ := fun n => boxBump H ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) (X n)
  let a₀ := boxBump H ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) x
  let survivesAt : ℕ → Prop := fun n => w n ∈ survives ⌊F05.peelingTime (P n) * (H : ℝ)⌋₊
  have ha₀ : 0 < a₀ := hk
  have hmass : Tendsto (fun n => if survivesAt n then a n else 0) atTop (𝓝 a₀) := by
    simpa only [peelingObservation, cornerObservation, recordTest, recordCut, recordLower,
      recordUpper, H, X, x, a, a₀, survivesAt, Set.indicator_apply, Set.mem_setOf_eq,
      hh, if_true, mul_one] using
      records_coordinate_tendsto hc (q, k, none)
  have hs : ∀ᶠ n in atTop, survivesAt n := by
    filter_upwards [hmass.eventually_const_lt ha₀] with n hn
    by_contra h
    simpa [h] using hn
  have ha : Tendsto a atTop (𝓝 a₀) := hmass.congr'
    (hs.mono fun n hn => by rw [if_pos hn])
  apply weighted_pathCode_tendsto (X := X) (x := x) ha (ne_of_gt ha₀)
  intro j
  have hj : Tendsto (fun n => if survivesAt n then a n * (pathCode (X n) j : ℝ) else 0)
      atTop (𝓝 (a₀ * (pathCode x j : ℝ))) := by
    simpa only [peelingObservation, cornerObservation, recordTest, recordCut, recordLower,
      recordUpper, H, X, x, a, a₀, survivesAt, Set.indicator_apply, Set.mem_setOf_eq,
      hh, if_true, mul_one] using
      records_coordinate_tendsto hc (q, k, some j)
  exact hj.congr' (hs.mono fun n hn => by rw [if_pos hn])

lemma rational_cut_above {h : ℝ≥0} {T : ℝ≥0∞} (hh : (h : ℝ≥0∞) < T) :
    ∃ q : ℚ, h < Real.toNNReal (q : ℝ) ∧ (Real.toNNReal (q : ℝ) : ℝ≥0∞) < T := by
  obtain ⟨H, hH, HT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hh
  obtain ⟨q, hq, qH⟩ := exists_rat_btwn (show (h : ℝ) < H by exact_mod_cast hH)
  have hq₀ : 0 ≤ (q : ℝ) := h.coe_nonneg.trans hq.le
  have h₁ : h < Real.toNNReal (q : ℝ) := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq₀]
    exact hq
  have h₂ : Real.toNNReal (q : ℝ) < H := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq₀]
    exact qH
  exact ⟨q, h₁, (ENNReal.coe_lt_coe.mpr h₂).trans HT⟩

lemma stopped_j1_on_smaller {X : ℕ → VectorPath} {v : S07.CornerPath}
    {h H : ℝ≥0} (hh : h < H)
    (hc : Tendsto (fun n => stopVector H (X n)) atTop (𝓝 (stopVector H (vectorVersion v.2))))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ l : ℝ≥0 ≃o ℝ≥0,
      (∀ t ≤ h, |(l t : ℝ) - t| < ε) ∧
      ∀ t ≤ h, dist (vectorEval (X n) (l t)) (v.2.val t) < ε := by
  have hh' : (h : ℝ) < H := by exact_mod_cast hh
  let η := min (ε / 2) (((H : ℝ) - h) / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by linarith)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hc η hη h]
    with n ⟨l, hl, hd⟩
  refine ⟨l, fun t ht => (hl t).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)),
    fun t ht => ?_⟩
  have hlt : l t ≤ H := by
    have h₁ := (abs_le.mp (hl t)).2
    have h₂ : (t : ℝ) ≤ h := by exact_mod_cast ht
    have h₃ : η ≤ ((H : ℝ) - h) / 2 := min_le_right _ _
    rw [← NNReal.coe_le_coe]
    linarith
  have hd' := hd t ht
  simp only [P162.stopVector_eval, min_eq_left hlt, min_eq_left (ht.trans hh.le)] at hd'
  have hp : dist (vectorEval (X n) (l t)) (v.2.val t) ≤
      dist (X n (l t)) (vectorVersion v.2 t) := by
    rw [← P162.vectorVersion_eval v.2 t]
    exact max_le (PiLp.dist_apply_le _ _ 0) (PiLp.dist_apply_le _ _ 1)
  exact (hp.trans hd').trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

theorem preterminal_of_records {P : ℕ → ℝ} {b : ℕ → SideLengths}
    {w : ℕ → PeelingSequence} {v : S07.CornerPath} (hv : S07.CornerRegular v)
    (hc : Tendsto (fun n => peelingRecord (P n) (b n) (w n)) atTop (𝓝 (cornerRecord v))) :
    PreterminalJ1 (fun n => sequencePath (P n) (b n) (w n)) v := by
  intro h hh ε hε
  obtain ⟨q, hq, qT⟩ := rational_cut_above hh
  exact stopped_j1_on_smaller hq (records_prefix_tendsto hv hc q qT) hε

#print axioms preterminal_of_records
end CriticalFK.P163
