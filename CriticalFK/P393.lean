import CriticalFK.P393Chain
import CriticalFK.P33Paper
import CriticalFK.P75SpectralIdentification
import CriticalFK.P76ResolventFromRecursion
import CriticalFK.P76Hilbert
import CriticalFK.P77
import CriticalFK.P82Smooth
import CriticalFK.P161

/-! The two lattice estimates of Section 10 for the walk of (5.1). -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P393
open CriticalFK.P33

/-- The walk of the paper is in the class, from the disk recursion alone. -/
theorem logTail_of (h1 : CriticalFK.S03.E3_3) : LogTail rawWeight := by
  have hd := P75.U3_criticalDisk_of h1
  have he := P77.U3_endpoint_of (P76.U3_hilbertSetup_of (P76.U3_resolvent_of hd h1)) hd
  exact raw_logTail hd (P82.U3_smooth_of he hd) (P161.E5_1_of h1)

lemma vector_eq_height {n : ℕ} (v : Fin n → S08.RawMove) (t : ℕ) :
    S08.wordVector v t = ((S20.integerHeight v t 0 : ℝ), (S20.integerHeight v t 1 : ℝ)) := by
  unfold S08.wordVector S20.integerHeight
  ext
  · rw [Prod.fst_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hv : v i with ⟨s, d⟩
    by_cases h : (i : ℕ) < t <;> cases s <;> simp [h, S08.rawVector]
  · rw [Prod.snd_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hv : v i with ⟨s, d⟩
    by_cases h : (i : ℕ) < t <;> cases s <;> simp [h, S08.rawVector]

/-- The clock of the paper, two-sided. -/
lemma clock_upper {r : ℝ} (hr : Real.exp 8 ≤ r) :
    r ≤ (2 / Real.pi ^ 2) * r * Real.log r ∧
      r / 2 ≤ F05.peelingTime ((2 / Real.pi ^ 2) * r * Real.log r) := by
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le hr
  have hl : 8 ≤ Real.log r := by rwa [Real.le_log_iff_exp_le hr0]
  have hr4 : Real.exp 4 ≤ r := (Real.exp_le_exp.2 (by norm_num)).trans hr
  have hP1 := (clock_inverse hr4).1
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hlr : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  set P := (2 / Real.pi ^ 2) * r * Real.log r with hP
  have e1 : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have e2 : 2 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨?_, ?_⟩
  · calc r = 1 / 8 * r * 8 := by ring
      _ ≤ P := by rw [hP]; gcongr
  · have h2 : Real.log P ≤ 2 * Real.log r := by
      have : P ≤ r ^ 2 := by
        calc P ≤ 1 * r * r := by rw [hP]; gcongr
          _ = r ^ 2 := by ring
      calc _ ≤ Real.log (r ^ 2) := Real.log_le_log (by linarith) this
        _ = _ := by rw [Real.log_pow]; norm_num
    unfold F05.peelingTime
    rw [le_div_iff₀ (Real.log_pos hP1)]
    have h3 : Real.pi ^ 2 / 2 * P = r * Real.log r := by
      rw [hP]; have := Real.pi_pos; field_simp
    rw [h3]; nlinarith

/-- U10.5.localMass for every walk of the class. -/
theorem localMass_of_logTail (h : LogTail rawWeight) : S20.U10_5_localMass := by
  intro v lam rounding hv hlam hround
  obtain ⟨η, c, P₀, hη, hηb, hc, H⟩ := stay_mass_ge h (κ := v / 20) (b := min (lam / 4) (v / 200))
    (A := 4 * lam) (by positivity) (by positivity)
  have hb1 : min (lam / 4) (v / 200) ≤ lam / 4 := min_le_left _ _
  have hηv : η ≤ v / 200 := hηb.trans (min_le_right _ _)
  refine ⟨η, c, max (Real.exp 8) (max P₀ (2 * rounding / lam)), hη, by linarith, hc,
    lt_max_of_lt_left (by rw [Real.one_lt_exp_iff]; norm_num), fun r hr => ?_⟩
  intro P n hn shift z hs hz
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r1
  have hr4 : Real.exp 4 ≤ r := (Real.exp_le_exp.2 (by norm_num)).trans r1
  have hP1 : 1 < P := (clock_inverse hr4).1
  have hP0 : 0 < P := by linarith
  obtain ⟨u1, u2⟩ := clock_upper r1
  change r ≤ P at u1
  change r / 2 ≤ F05.peelingTime P at u2
  rw [div_le_iff₀ hlam] at r3
  have hn' := abs_le.1 hn
  have d1 : lam / 4 ≤ duration P n := by
    have := duration_clock hr4 (α := lam / 2) (n := n) (by linarith)
    change _ ≤ duration P n at this
    linarith
  have d2 : duration P n ≤ 4 * lam := by
    unfold duration
    rw [div_le_iff₀ (peelingTime_pos hP1)]
    nlinarith
  have hz' : ‖realEnd (z 0, z 1)‖ ≤ η * P := norm_prod_le_iff.2 ⟨hz 0, hz 1⟩
  have G := H P (r2.trans u1) hP1 n ⟨hb1.trans d1, d2⟩ (z 0, z 1) hz'
  refine G.trans (measure_mono ?_)
  rintro w ⟨he, hw⟩
  refine ⟨(integerHeight_iff w z).2 he, fun t ht a => ?_⟩
  have e := hw t ht
  rw [vector_eq_height, norm_prod_le_iff] at e
  have e' : |(S20.integerHeight w t a : ℝ)| ≤ v / 20 * P := by
    fin_cases a
    · exact e.1
    · exact e.2
  have e2 : η * P ≤ v / 200 * P := by gcongr
  have := abs_add_le (shift a) (S20.integerHeight w t a : ℝ)
  have := hs a
  have : 0 < v * P := by positivity
  linarith

/-- U10.5.localMass, p. 191. -/
theorem U10_5_localMass_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S20.U10_5_localMass :=
  localMass_of_logTail (logTail_of h1)

/-- The upper lattice estimate for L10.12 and L10.14. -/
theorem RawJointUpperMass_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S20.RawJointUpperMass :=
  rawJointUpperMass_of (logTail_of h1)

end CriticalFK.P393
