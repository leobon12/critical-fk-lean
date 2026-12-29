import CriticalFK.P2016Defs
import CriticalFK.P2090

/-! P2016. Along a `Duel` without `IsProper` all numbers are positive and all cuts stay in their windows from some index on (the proofs of `P2090Seq`). -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2016
open I01 P1402 P1893 P1987 P2090
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (outerOf durOf sweepSet pieceOf isCut ringId spotAt timeAt spots Mark useI useA useB use_spec oS dS)
open P1921 (St)

variable {c : FiniteChartCode}

/-! ## The sequence -/

/-- Outer numbers of slices have limits > 0. -/
theorem outer_pos {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J J' : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}
    {K : ℕ → RawChartKey c} (hP : ∀ j, 1 < P j) (hs : Generic c s) (H : Duel c bound P ok s J M X J' K) (hn : c.key.schema.first.Nodup) {j : ℕ}
    {r : MosaicRequest} (h : (requests c)[j]? = some r) (hr : r.isChunk = true) : 0 < oS c s j := by
  have h0 : oS c s j ≠ 0 := by
    have := outer_free hs (S := {j}) (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact ⟨r, h, hr⟩) (fun _ => 1) (Finset.mem_singleton_self j) one_ne_zero
    simpa using this
  refine lt_of_le_of_ne (not_lt.1 fun hl => ?_) h0.symm
  obtain ⟨i, hi⟩ := ((((P1752.oS_continuous j).tendsto s).comp H.chart.near).eventually_lt_const hl).exists
  have hp0 : 0 < P (J i) := by linarith [hP (J i)]
  have h1 := outer_scale hn hp0 (keyOf c (P (J i)) (M i) (X i)) h hr
  rw [max_eq_right (show oS c (keyScales c (P (J i)) (keyOf c (P (J i)) (M i) (X i))) j ≤ 0 from hi.le),
    div_eq_zero_iff, or_iff_left hp0.ne', Nat.cast_eq_zero, outer_own h hr] at h1
  have G := P1921.st_of ((H.chart.good i).2.1.whole (H.code i))
  have h2 : (pieceOf c (X i) (P (J i)) (M i) j r).outerStart < (pieceOf c (X i) (P (J i)) (M i) j r).outerStop := by
    by_cases hc : isCut r = true
    · exact (P1752.slice_facts G.real h hc).1
    · have hr' : P865.isRing r = true := by cases r <;> simp_all [isCut, MosaicRequest.isChunk, P865.isRing]
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, h3, -⟩ := P865.ring_read hr' (G.adm.valid j r h)
      exact h3
  rw [loAt_eq h, hiAt_eq h] at h1
  omega

theorem outer_ev {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J J' : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}
    {K : ℕ → RawChartKey c} (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) (hs : Generic c s) (H : Duel c bound P ok s J M X J' K) (hn : c.key.schema.first.Nodup) :
    ∀ᶠ i in atTop, ∀ j ∈ Finset.range (requests c).length, ∀ r, (requests c)[j]? = some r → r.isChunk = true → 0 < outerOf c (K i) j := by
  have tQ := hlim.comp H.chart.late
  have tQ' := hlim.comp H.late
  refine (Filter.eventually_all_finset _).2 fun j _ => ?_
  by_cases h : ∃ r, (requests c)[j]? = some r ∧ r.isChunk = true
  · obtain ⟨r, h1, h2⟩ := h
    have h3 := outer_pos hP hs H hn h1 h2
    have h4 := outer_tends hn (fun i => hP (J' i)) H.near h1 h2
    rw [max_eq_left h3.le] at h4
    filter_upwards [h4.eventually_const_lt h3] with i h5 _ _ _
    exact Nat.pos_of_ne_zero fun h6 => by rw [h6] at h5; simp at h5
  · exact .of_forall fun i r h1 h2 => (h ⟨r, h1, h2⟩).elim

theorem dur_ev {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J J' : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}
    {K : ℕ → RawChartKey c} (_ : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) (hs : Generic c s) (H : Duel c bound P ok s J M X J' K) (_ : c.key.schema.first.Nodup) :
    ∀ᶠ i in atTop, ∀ j ∈ sweepSet c, 0 < durOf c (K i) j := by
  have tQ := hlim.comp H.chart.late
  have tQ' := hlim.comp H.late
  refine (Filter.eventually_all_finset _).2 fun j hj => ?_
  filter_upwards [(dur_tends H.near hj).eventually_const_lt (dur_pos hs hj)] with i h5
  exact Nat.pos_of_ne_zero fun h6 => by rw [h6] at h5; simp at h5

theorem clock_ev {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J J' : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}
    {K : ℕ → RawChartKey c} (_ : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) (hs : Generic c s) (H : Duel c bound P ok s J M X J' K) (_ : c.key.schema.first.Nodup) :
    ∀ᶠ i in atTop, ∀ j ∈ Finset.range (requests c).length, ∀ b : Bool, ∀ T ∈ (sweepSet c).powerset, ∀ g ∈ Finset.range ((requests c).length + 1),
      ∀ r lo hi n, (requests c)[j]? = some r → timeAt r b = some (.mark lo hi n) → 0 ≤ (lo:ℝ) → lo < hi →
      ∀ t : ℝ, (lo:ℝ) < t → t < hi → ((∑ j ∈ T, durOf c (keyOf c (P (J i)) (M i) (X i)) j + g : ℕ) : ℝ) ≤ F05.peelingTime (P (J i)) * t →
      F05.peelingTime (P (J i)) * t < ((∑ j ∈ T, durOf c (keyOf c (P (J i)) (M i) (X i)) j + g : ℕ) : ℝ) + 1 →
      (lo:ℝ) < (((∑ j ∈ T, durOf c (K i) j + g : ℕ) : ℝ) + 1/2) / F05.peelingTime (P (J' i)) ∧
        (((∑ j ∈ T, durOf c (K i) j + g : ℕ) : ℝ) + 1/2) / F05.peelingTime (P (J' i)) < hi := by
  have tQ := hlim.comp H.chart.late
  have tQ' := hlim.comp H.late
  refine (Filter.eventually_all_finset _).2 fun j _ => Filter.eventually_all.2 fun b => (Filter.eventually_all_finset _).2 fun T hT =>
    (Filter.eventually_all_finset _).2 fun g _ => ?_
  by_cases h : ∃ r lo hi n, (requests c)[j]? = some r ∧ timeAt r b = some (.mark lo hi n) ∧ 0 ≤ (lo:ℝ) ∧ lo < hi
  · obtain ⟨r, lo, hi, n, h1, h2, h3, h4⟩ := h
    filter_upwards [clock_win hs tQ tQ' H.chart.near H.near (Finset.mem_powerset.1 hT) g lo hi h3 h4] with i h5 r' lo' hi' n' g1 g2 _ _
    rw [h1] at g1; cases g1
    rw [h2] at g2; cases g2
    exact h5
  · exact .of_forall fun i r lo hi n h1 h2 h3 h4 => (h ⟨r, lo, hi, n, h1, h2, h3, h4⟩).elim

theorem ring_ev {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J J' : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}
    {K : ℕ → RawChartKey c} (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) (hs : Generic c s) (H : Duel c bound P ok s J M X J' K) (hn : c.key.schema.first.Nodup) :
    ∀ᶠ i in atTop, ∀ j ∈ Finset.range (requests c).length, ∀ b : Bool, ∀ S ∈ (Finset.range (requests c).length).powerset, ∀ T ∈ S.powerset,
      ∀ r lo hi n, (requests c)[j]? = some r → timeAt r b = some (.mark lo hi n) → 0 ≤ (lo:ℝ) → lo < hi → Slices c S → T ≠ S →
      ∀ t : ℝ, (lo:ℝ) < t → t < hi → ((∑ j ∈ T, outerOf c (keyOf c (P (J i)) (M i) (X i)) j : ℕ) : ℝ) ≤
        ((∑ j ∈ S, outerOf c (keyOf c (P (J i)) (M i) (X i)) j : ℕ) : ℝ) * t →
      ((∑ j ∈ S, outerOf c (keyOf c (P (J i)) (M i) (X i)) j : ℕ) : ℝ) * t < ((∑ j ∈ T, outerOf c (keyOf c (P (J i)) (M i) (X i)) j : ℕ) : ℝ) + 1 →
      (lo:ℝ) < (((∑ j ∈ T, outerOf c (K i) j : ℕ) : ℝ) + 1/2) / ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) ∧
        (((∑ j ∈ T, outerOf c (K i) j : ℕ) : ℝ) + 1/2) / ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) < hi := by
  have tQ := hlim.comp H.chart.late
  have tQ' := hlim.comp H.late
  refine (Filter.eventually_all_finset _).2 fun j _ => Filter.eventually_all.2 fun b => (Filter.eventually_all_finset _).2 fun S _ =>
    (Filter.eventually_all_finset _).2 fun T hT => ?_
  by_cases h : ∃ r lo hi n, (requests c)[j]? = some r ∧ timeAt r b = some (.mark lo hi n) ∧ 0 ≤ (lo:ℝ) ∧ lo < hi ∧ Slices c S ∧ T ≠ S
  · obtain ⟨r, lo, hi, n, h1, h2, h3, h4, h6, h7⟩ := h
    filter_upwards [ring_win hs hn (fun i => hP (J i)) (fun i => hP (J' i)) tQ tQ' H.chart.near H.near h6
      (fun j hj => by obtain ⟨r', g1, g2⟩ := h6 j hj; exact outer_pos hP hs H hn g1 g2) (Finset.mem_powerset.1 hT) h7 lo hi h3 h4]
      with i h5 r' lo' hi' n' g1 g2 _ _ _ _
    rw [h1] at g1; cases g1
    rw [h2] at g2; cases g2
    exact h5
  · exact .of_forall fun i r lo hi n h1 h2 h3 h4 h5 h6 => (h ⟨r, lo, hi, n, h1, h2, h3, h4, h5, h6⟩).elim

end CriticalFK.P2016
