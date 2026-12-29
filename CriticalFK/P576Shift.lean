import CriticalFK.P576Abs
import CriticalFK.P398Scales

/-! An aperture which is far away is the same at the next larger scale; the readings of one
run at two scales. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-- Where the search for the aperture starts. -/
def startAt (past : Bool) (b : ℕ) (r : ℝ) : ℕ := if past then b - ⌈r⌉₊ else b + ⌈r⌉₊

lemma aperture_stable (T : SegmentTrace) (H : ℤ) (past : Bool) (b : ℕ) {r r' : ℝ} (hr : r ≤ r')
    (hk : (T.aperture H past (startAt past b r)).kind ≠ .none)
    (hfar : r' + 1 < |(b : ℝ) - (T.aperture H past (startAt past b r)).step|) :
    T.aperture H past (startAt past b r') = T.aperture H past (startAt past b r) := by
  have hcc : ⌈r⌉₊ ≤ ⌈r'⌉₊ := Nat.ceil_le_ceil hr
  by_cases h0 : 0 ≤ r'
  swap
  · have h1 : ⌈r'⌉₊ = 0 := Nat.ceil_eq_zero.mpr (not_le.mp h0).le
    have h2 : ⌈r⌉₊ = 0 := by omega
    simp only [startAt, h1, h2]
  have hce : (⌈r'⌉₊ : ℝ) < r' + 1 := Nat.ceil_lt_add_one h0
  set u := startAt past b r with hu
  set u' := startAt past b r' with hu'
  by_cases hin : ¬ T.Inside H u ∨ T.steps.length < u
  · exact absurd (by simp only [SegmentTrace.aperture, hin, ite_true]) hk
  have hin' := hin
  rw [not_or, not_not, not_lt] at hin'
  cases past with
  | true =>
    have hub : u = b - ⌈r⌉₊ := rfl
    have hub' : u' = b - ⌈r'⌉₊ := rfl
    have huu : u' ≤ u := by omega
    set S := (Finset.range u).filter fun v => ¬ T.Inside H v with hS
    set S' := (Finset.range u').filter fun v => ¬ T.Inside H v with hS'
    have hA : T.aperture H true u = if h : S.Nonempty then ⟨.positive, S.max' h⟩
        else ⟨.initialWall,0⟩ := by
      simp only [SegmentTrace.aperture, hin, ite_true, ite_false]; rfl
    -- every state between the crossing and `u` is inside
    have hstep : ∀ v < u, (T.aperture H true u).step < v → T.Inside H v := by
      intro v hv hlt
      by_contra hc
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv,hc⟩
      have hne : S.Nonempty := ⟨v,hvS⟩
      rw [hA] at hlt
      simp only [hne, dite_true] at hlt
      exact absurd (S.le_max' v hvS) (not_le.mpr hlt)
    have hlt : (T.aperture H true u).step < u' := by
      have hle : (T.aperture H true u).step ≤ u := by
        rw [hA]
        split_ifs with h
        · exact (Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem h)).1).le
        · exact Nat.zero_le _
      have h1 : ((T.aperture H true u).step : ℝ) ≤ b := by exact_mod_cast hle.trans (by omega)
      rw [abs_of_nonneg (by linarith)] at hfar
      have h2 : ((T.aperture H true u).step + ⌈r'⌉₊ : ℕ) < (b : ℝ) := by push_cast; linarith
      have h3 : (T.aperture H true u).step + ⌈r'⌉₊ < b := by exact_mod_cast h2
      omega
    have hinu' : T.Inside H u' := by
      rcases huu.lt_or_eq with h | h
      · exact hstep u' h hlt
      · rw [h]; exact hin'.1
    have hin2 : ¬ (¬ T.Inside H u' ∨ T.steps.length < u') := by
      rw [not_or, not_not, not_lt]; exact ⟨hinu',huu.trans hin'.2⟩
    have hA' : T.aperture H true u' = if h : S'.Nonempty then ⟨.positive, S'.max' h⟩
        else ⟨.initialWall,0⟩ := by
      simp only [SegmentTrace.aperture, hin2, ite_true, ite_false]; rfl
    have hSS : S' = S := by
      refine Finset.Subset.antisymm (Finset.filter_subset_filter _
        (Finset.range_subset_range.mpr huu)) fun v hv => ?_
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,h2⟩
      by_contra hc
      exact h2 (hstep v (Finset.mem_range.mp h1) (hlt.trans_le (not_lt.mp hc)))
    rw [hA, hA']
    simp only [hSS]
  | false =>
    have hub : u = b + ⌈r⌉₊ := rfl
    have hub' : u' = b + ⌈r'⌉₊ := rfl
    have huu : u ≤ u' := by omega
    set S := (Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v with hS
    set S' := (Finset.Ioc u' T.steps.length).filter fun v => ¬ T.Inside H v with hS'
    have hA : T.aperture H false u = if h : S.Nonempty then ⟨.negative, S.min' h - 1⟩
        else ⟨.survivor,T.steps.length⟩ := by
      simp only [SegmentTrace.aperture, hin, ite_false, Bool.false_eq_true]; rfl
    have hstep : ∀ v, u < v → v ≤ T.steps.length → v ≤ (T.aperture H false u).step →
        T.Inside H v := by
      intro v hv hvT hle
      by_contra hc
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hv,hvT⟩,hc⟩
      have hne : S.Nonempty := ⟨v,hvS⟩
      rw [hA] at hle
      simp only [hne, dite_true] at hle
      have := S.min'_le v hvS
      omega
    have hge : u ≤ (T.aperture H false u).step ∧ (T.aperture H false u).step ≤ T.steps.length := by
      rw [hA]
      split_ifs with h
      · have := Finset.mem_Ioc.mp (Finset.mem_filter.mp (S.min'_mem h)).1
        dsimp only; omega
      · exact ⟨hin'.2,le_rfl⟩
    have hle : u' ≤ (T.aperture H false u).step := by
      have h1 : (b : ℝ) ≤ (T.aperture H false u).step := by exact_mod_cast (by omega : b ≤ u).trans hge.1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hfar
      have h2 : ((b + ⌈r'⌉₊ : ℕ) : ℝ) < (T.aperture H false u).step := by push_cast; linarith
      have h3 : b + ⌈r'⌉₊ < (T.aperture H false u).step := by exact_mod_cast h2
      omega
    have hinu' : T.Inside H u' := by
      rcases huu.lt_or_eq with h | h
      · exact hstep u' h (hle.trans hge.2) hle
      · rw [← h]; exact hin'.1
    have hin2 : ¬ (¬ T.Inside H u' ∨ T.steps.length < u') := by
      rw [not_or, not_not, not_lt]; exact ⟨hinu',hle.trans hge.2⟩
    have hA' : T.aperture H false u' = if h : S'.Nonempty then ⟨.negative, S'.min' h - 1⟩
        else ⟨.survivor,T.steps.length⟩ := by
      simp only [SegmentTrace.aperture, hin2, ite_false, Bool.false_eq_true]; rfl
    have hSS : S' = S := by
      refine Finset.Subset.antisymm (Finset.filter_subset_filter _
        (Finset.Ioc_subset_Ioc_left huu)) fun v hv => ?_
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
      obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,h4⟩,h2⟩
      by_contra hc
      exact h2 (hstep v h3 h4 ((not_lt.mp hc).trans hle))
    rw [hA, hA']
    simp only [hSS]

/-- The run which is read depends on the scale only through the aperture. -/
lemma charge_stable {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) {r r' : ℝ} (a : Fin d)
    (coordinate : Fin 2) (past : Bool) (k : ℕ)
    (h : z.trace.aperture (z.trace.label (t a).toNat coordinate) past
        (startAt past (t a).toNat r') =
      z.trace.aperture (z.trace.label (t a).toNat coordinate) past
        (startAt past (t a).toNat r)) :
    chargeAt z t r' a coordinate past k = chargeAt z t r a coordinate past k := by
  unfold startAt at h
  unfold chargeAt
  dsimp only
  rw [h]

/-- Both readings of the same run: the record is zero in both, or it is the same path. -/
lemma reading_stable {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) {r r' P P' : ℝ} (a : Fin d)
    (coordinate : Fin 2) (past : Bool) (k : ℕ)
    (h : z.trace.aperture (z.trace.label (t a).toNat coordinate) past
        (startAt past (t a).toNat r') =
      z.trace.aperture (z.trace.label (t a).toNat coordinate) past
        (startAt past (t a).toNat r)) :
    ((helperReading z t r P a coordinate past k).record = S20.zeroTangent ∧
      (helperReading z t r' P' a coordinate past k).record = S20.zeroTangent) ∨
    ∃ X : S20.IntegerPath,
      (helperReading z t r P a coordinate past k).record = S20.observeTangent X 0 r P ∧
      (helperReading z t r' P' a coordinate past k).record = S20.observeTangent X 0 r' P' := by
  have hc := charge_stable z t a coordinate past k h
  unfold startAt at h
  unfold helperReading
  dsimp only
  rw [h, hc]
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · cases chargeAt z t r a coordinate past k with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some q => exact Or.inr ⟨q.run.path q.tail,rfl,rfl⟩

/-- The oscillation of one path at two scales. -/
lemma osc_scale (X : S20.IntegerPath) (t : ℤ) {r P P' : ℝ} {R : ℕ} (hR : 0 < R) (hP : 0 < P)
    (hP' : 0 < P') (j : ℕ) :
    (S20.observeTangent X t (r/R) P').oscillation j =
      ENNReal.ofReal (P/P') * (S20.observeTangent X t r P).oscillation (R*(j+1)-1) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hw : S20.windowInner (R*(j+1)-1) * r = S20.windowInner j * (r/R) := by
    have h1 : 1 ≤ R*(j+1) := Nat.mul_pos hR (Nat.succ_pos j)
    unfold S20.windowInner
    rw [Nat.cast_sub h1]; push_cast; field_simp; ring
  simp only [S20.observeTangent, hw]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end CriticalFK.P576
