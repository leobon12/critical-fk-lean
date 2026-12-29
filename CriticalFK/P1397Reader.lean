import CriticalFK.P1397Words
import CriticalFK.P509Grid

/-! P1397: on the buffered event the two primitive main blocks of the record are read from the
raw increments; room and disjointness of the blocks at the tested levels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P1397
open I01 S08 P577

theorem step_increment (z : FiniteBalancedSample) (u : ℕ)
    (hu : u < (balancedTrace z.code).steps.length) :
    forgetStep ((balancedTrace z.code).steps[u]).1 = z.increment u := by
  have h1 : u < z.word.length := by
    simp only [balancedTrace, List.length_zip] at hu
    exact lt_of_lt_of_le hu (min_le_left _ _)
  have h2 : ((balancedTrace z.code).steps[u]).1 = z.word[u] := by
    simp [balancedTrace, FiniteBalancedSample.word]
  rw [h2, FiniteBalancedSample.increment, List.getElem?_eq_getElem h1]

theorem block_eq (z : FiniteBalancedSample) (b lo n : ℕ) (first : ℤ)
    (h : lo + n ≤ (balancedTrace z.code).steps.length) (hb : lo + n ≤ b) :
    primitiveBlock ((balancedTrace z.code).block lo n first) =
      (first, List.ofFn (blockFn (fun i : Fin b => z.increment i) lo n)) := by
  refine Prod.ext rfl ?_
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · simp [primitiveBlock, SegmentTrace.block]; omega
  · have hj : j < n := by simpa using h2
    simp only [primitiveBlock, SegmentTrace.block, List.map_map, List.getElem_map,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, blockFn, Function.comp_def, plainMove]
    rw [dite_eq_left (by omega)]
    exact step_increment z (lo + j) (by omega)

theorem read_eq {d : ℕ} (e : PassageCase) (he : e.Valid d) (r P : ℝ) (grid b : ℕ) (a : Fin d)
    (x : HelperSample × (Fin d → ℤ))
    (hB : S20.Buffered e.regime r P (buffersOf e r P grid (actualView e r a x))
      e.hasHelper (decide (e.kind ≠ .none)) false)
    (hb : (x.2 a).toNat + outerCut e r true ≤ b) :
    mainWords (passageRecord e r P (actualView e r a x)) =
      mainRead e r (x.2 a) (fun i : Fin b => x.1.main.increment i) := by
  obtain ⟨-, h2, -, h4, h5, h6, h7, h8, h9, h10⟩ := he.1
  have hv : (0 : ℚ) ≤ e.regime.exterior := by linarith
  have hfit : (actualView e r a x).Fits e := by
    by_contra hn
    rw [buffersOf, ite_eq_left hn] at hB
    exact failedBuffers_fail e.regime hv h9.le r P hB.2.1 _ _ _ hB
  rw [buffersOf, ite_eq_right (not_not.2 hfit)] at hB
  have hr := hB.1
  have hc := hB.2.2.2.2.2.2.2
  simp only [Nat.cast_zero, zero_add, add_zero, Int.cast_natCast] at hc
  have h1 := he.1.1
  have ho1 : (0 : ℝ) ≤ e.regime.outerBefore := by
    exact_mod_cast (h1.trans (h2.trans_le (min_le_left _ _))).le
  have ho2 : (0 : ℝ) ≤ e.regime.outerAfter := by
    exact_mod_cast (h1.trans (h2.trans_le (min_le_right _ _))).le
  have hO : outerCut e r false ≤ (x.2 a).toNat := by
    have := Nat.floor_le (mul_nonneg ho1 hr.le)
    have h := this.trans hc.1.le
    exact_mod_cast h
  have hO' : (x.2 a).toNat + outerCut e r true ≤
      (balancedTrace x.1.main.code).steps.length := by
    have h3 := Nat.floor_le (mul_nonneg ho2 hr.le)
    have h := (add_le_add_right h3 (((x.2 a).toNat : ℕ) : ℝ)).trans hc.2.le
    exact_mod_cast h
  have hin : innerCut e r ≤ outerCut e r true := by
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hr.le)
    exact_mod_cast (h2.trans_le (min_le_right _ _)).le
  have hbase : (actualView e r a x).base = (x.2 a).toNat := rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact block_eq x.1.main b _ _ _ (by omega) (by omega)
  · exact block_eq x.1.main b _ _ _ (by omega) (by omega)

/-- The larger of the two outer cutoffs. -/
def reach (e : PassageCase) : ℝ := max (e.regime.outerBefore : ℝ) e.regime.outerAfter

theorem outerCut_le (e : PassageCase) {r : ℝ} (hr : 0 ≤ r) (f : Bool) :
    outerCut e r f ≤ ⌊reach e * r⌋₊ := by
  refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hr)
  cases f
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The levels which are at least `m` apart read disjoint letters. -/
theorem indices_disjoint (b : ℕ) (e : PassageCase) {r r' : ℝ} (hr' : 0 ≤ r') (t : ℤ)
    (h : reach e * r' ≤ e.regime.eta * r) (ht : outerCut e r false ≤ t.toNat) :
    Disjoint (mainIndices b e r t) (mainIndices b e r' t) := by
  have h1 := (outerCut_le e hr' false).trans (Nat.floor_le_floor h)
  have h2 := (outerCut_le e hr' true).trans (Nat.floor_le_floor h)
  change _ ≤ innerCut e r at h1 h2
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [mainIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  omega

theorem log_ratio_pos {c : S20.ScaleParameters} (hc : c.Valid) :
    0 < Real.log (c.shellRatio : ℝ) :=
  Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hc.2.2.2.2.2.2.2)

theorem exists_stride {c : S20.ScaleParameters} (hc : c.Valid) (e : PassageCase)
    (he : e.regime.Valid) : ∃ m : ℕ, 0 < m ∧ ∀ (s : S20.LargeParameters) (i j : ℤ), i + m ≤ j →
      reach e * levelTime c s j ≤ e.regime.eta * levelTime c s i := by
  have hg := log_ratio_pos hc
  set g := Real.log (c.shellRatio : ℝ) with hgdef
  have heta : (0 : ℝ) < e.regime.eta := by exact_mod_cast he.1
  have hB : 0 ≤ reach e := by
    refine le_max_of_le_left ?_
    exact_mod_cast (he.1.trans (he.2.1.trans_le (min_le_left _ _))).le
  have hlim : Tendsto (fun m : ℕ => reach e * Real.exp (-(g * m))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hg)).const_mul (reach e)
  obtain ⟨m, hm, hm0⟩ := ((hlim.eventually (gt_mem_nhds heta)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨m, hm0, fun s i j hij => ?_⟩
  have hT := P509.T_pos s
  have hle : levelTime c s j ≤ Real.exp (-(g * m)) * levelTime c s i := by
    unfold levelTime S20.tangentTime
    rw [← hgdef, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hT.le
    have : (i : ℝ) + m ≤ j := by exact_mod_cast hij
    nlinarith
  have hpos : 0 < levelTime c s i := mul_pos hT (Real.exp_pos _)
  calc _ ≤ reach e * (Real.exp (-(g * m)) * levelTime c s i) := by gcongr
    _ = reach e * Real.exp (-(g * m)) * levelTime c s i := by ring
    _ ≤ _ := by gcongr

/-- For large sizes all retained blocks at all candidates lie inside the finite word. -/
theorem eventually_room {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (e : PassageCase) (he : e.regime.Valid) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), ∀ (I : ℕ), ∀ t ∈ mainCandidates c (s n) I,
      outerCut e (levelTime c (s n) i) false ≤ t.toNat ∧
      t.toNat + outerCut e (levelTime c (s n) i) true ≤ F14.segmentBudget (s n).p := by
  have hg := log_ratio_pos hs.1
  have ha : 0 < c.aPlus - c.exponents.a := sub_pos.2 hs.1.2.1
  have hB : 0 ≤ reach e := by
    refine le_max_of_le_left ?_
    exact_mod_cast (he.1.trans (he.2.1.trans_le (min_le_left _ _))).le
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  filter_upwards [(Real.tendsto_exp_atTop.comp (hN.const_mul_atTop ha)).eventually_ge_atTop
    (reach e)] with n hn i hi I t ht
  simp only [Function.comp_apply] at hn
  obtain ⟨k, rfl, -, h1, h2, -⟩ := P509.candidate_iff _ _ _ _ ht
  have hT := P509.T_pos (s n)
  have hr : 0 < levelTime c (s n) i := mul_pos hT (Real.exp_pos _)
  have hi1 := Int.ceil_le.1 (Finset.mem_Icc.1 hi).1
  rw [div_le_iff₀ hg] at hi1
  have hle : reach e * levelTime c (s n) i ≤
      (s n).T * Real.exp (-c.exponents.a * (s n).N) := by
    calc reach e * levelTime c (s n) i
        ≤ Real.exp ((c.aPlus - c.exponents.a) * (s n).N) *
          ((s n).T * Real.exp (-(c.aPlus * (s n).N))) := by
          unfold levelTime S20.tangentTime
          refine mul_le_mul hn (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hT.le)
            (by positivity) (by positivity)
          linarith
      _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hf : ∀ f, ((outerCut e (levelTime c (s n) i) f : ℕ) : ℝ) ≤
      (s n).T * Real.exp (-c.exponents.a * (s n).N) := fun f =>
    ((Nat.cast_le.2 (outerCut_le e hr.le f)).trans
      (Nat.floor_le (mul_nonneg hB hr.le))).trans hle
  rw [Int.toNat_natCast]
  constructor
  · exact_mod_cast (hf false).trans h1.le
  · have h3 : ((k + outerCut e (levelTime c (s n) i) true : ℕ) : ℝ) ≤
        (F14.segmentBudget (s n).p : ℝ) := by
      push_cast
      have h4 := hf true
      have h5 : (s n).T = F14.segmentBudget (s n).p := rfl
      rw [← h5]; linarith
    exact_mod_cast h3

end CriticalFK.P1397
