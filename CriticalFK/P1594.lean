import CriticalFK.P1302Plan
import CriticalFK.P1594Pair
import CriticalFK.P1594Pieces
import CriticalFK.P1594Central
import CriticalFK.P1115
import CriticalFK.P873Small

/-! P1594: `P1302.Gap2`, the discrepancies of the charts are tight (no hypotheses). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open I01 S48 P1302

/-- What may be wrong with one piece. -/
def PieceBad {x : PalmSample} (X P : ℝ) (p : MosaicPiece x) : Prop :=
  (p.request.isChunk = true ∧ X * Real.sqrt P < |(p.innerCount : ℝ) - (p.outerCount : ℝ)|) ∨
    (p.request.isSweep = true ∧ ∀ e ∈ p.events, e.child.filling.1 = 0)

/-- The piece of number `i` is bad in a chart of the tube. -/
def BadAt (c : FiniteChartCode) (K X P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : Set PalmSample :=
  {x | c.Realized x P m ∧ SizesOk c K P x m ∧
    readMosaicPiece x P (mosaicRequests c.key.requests) m i r ∈ finiteMosaicPieces x P c.key.requests m ∧
      PieceBad X P (readMosaicPiece x P (mosaicRequests c.key.requests) m i r)}

variable {c : FiniteChartCode} {K : ℝ}

theorem sizes_piece {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : SizesOk c K P x m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) :
    ∀ n ∈ P1302.pieceSizes p, P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P := fun n hn =>
  h.1 n (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hn⟩)))

theorem sweep_long {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : SizesOk c K P x m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) (hs : p.request.isSweep = true) :
    F05.peelingTime P / K ≤ ((p.last - p.first : ℕ) : ℝ) := by
  obtain ⟨n, hn, hpn⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨hp, hs⟩ :
    p ∈ (finiteMosaicPieces x P c.key.requests m).filter fun p => p.request.isSweep)
  have hlen : ((finiteMosaicPieces x P c.key.requests m).filter (fun p => p.request.isSweep)).length =
    c.key.schema.sweeps := sweep_number c x P m
  have h1 := (h.2.2.1 ⟨n, hlen ▸ hn⟩).1
  have e : (chartCoordinates c.key x P m).elapsed ⟨n, hlen ▸ hn⟩ = p.last - p.first := by
    change ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) n).map (fun p => p.last-p.first)).getD 0 = _
    rw [pieceWithSweep, List.getElem?_eq_getElem hn, hpn]; rfl
  rwa [e] at h1

theorem jump_case (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) {r : MosaicRequest} {a : S12.Address} {cut : ℚ}
    (hr : r = .face a cut ∨ ∃ t u, r = .chunk a cut t u) : ∃ X₀ P₀ : ℝ, ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ m,
      pairLaw P (BadAt c K X P m i r) ≤ ENNReal.ofReal δ := by
  have hns : r.isSweep = false := by rcases hr with rfl | ⟨t, u, rfl⟩ <;> rfl
  have key : ∀ P X m x, x ∈ BadAt c K X P m i r → (0 < cut ∧ ∀ n, (sliceOf m r).1 n ≤ (sliceOf m r).2 n ∧ (sliceOf m r).2 n ≤ n) ∧
      P1664.word x a ∈ JumpSet K X P (m.2[i]?.getD 0) cut (sliceOf m r).1 (sliceOf m r).2 := by
    rintro P X m x ⟨h1, h2, h3, h4⟩
    rcases h4 with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact jump_word h1.1 hr h3 (sizes_piece h2 h3) h4
    · rw [P562.readMosaicPiece_request, hns] at h4; exact absurd h4 (by simp)
  by_cases hc : 0 < cut
  · obtain ⟨X₀, P₀, hX₀, h⟩ := jumpSet_le (cut := cut) hK (by exact_mod_cast hc) hδ
    refine ⟨X₀, max P₀ 1, fun P hP X hX m => ?_⟩
    by_cases hl : ∀ n, (sliceOf m r).1 n ≤ (sliceOf m r).2 n ∧ (sliceOf m r).2 n ≤ n
    · refine (measure_mono fun x hx => (key P X m x hx).2).trans
        (address_word (jumpSet_nil _ _ _ _ _ _ _) (h P ((le_max_left _ _).trans hP) X hX _ _ _ hl) ?_ a)
      linarith [(le_max_right P₀ 1).trans hP]
    · rw [eq_empty_of_forall_notMem fun x hx => hl (key P X m x hx).1.2, measure_empty]; exact zero_le
  · refine ⟨0, 0, fun P _ X _ m => ?_⟩
    rw [eq_empty_of_forall_notMem fun x hx => hc (key P X m x hx).1.1, measure_empty]; exact zero_le

theorem sweep_case (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) (a : S12.Address) (t u : MosaicTime) :
    ∃ X₀ P₀ : ℝ, ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ m,
      pairLaw P (BadAt c K X P m i (.sweep a t u)) ≤ ENNReal.ofReal δ := by
  obtain ⟨L₀, hL⟩ := deadSet_le hδ
  set L := max L₀ 1
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 (P873.peelingTime_atTop.eventually_ge_atTop (K * (L + 1)))
  refine ⟨0, max P₀ 1, fun P hP X _ m => ?_⟩
  refine (measure_mono (t := {x | P1664.word x a ∈ DeadSet P (mosaicRequests c.key.requests) m a t L}) ?_).trans
    (address_word (deadSet_nil (by omega)) (hL L (le_max_left _ _) _ _ _ _ _) (by linarith [(le_max_right P₀ 1).trans hP]) a)
  rintro x ⟨h1, h2, h3, h4⟩
  have hs : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).request.isSweep = true := by
    rw [P562.readMosaicPiece_request]; rfl
  have h5 := sweep_long h2 h3 hs
  have h6 := hP₀ P ((le_max_left _ _).trans hP)
  rw [div_le_iff₀ (by linarith)] at h5
  refine sweep_word h1.1 h3 ?_ ?_
  · have h7 : ((L + 1 : ℕ) : ℝ) * K ≤ ((_ : ℕ) : ℝ) * K := le_trans (by push_cast; linarith) h5
    exact_mod_cast le_of_mul_le_mul_right h7 (by linarith)
  · rcases h4 with ⟨h4, -⟩ | ⟨-, h4⟩
    · rw [P562.readMosaicPiece_request] at h4; exact absurd h4 (by simp [MosaicRequest.isChunk])
    · exact h4

theorem central_case (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) (t u : MosaicTime) :
    ∃ X₀ P₀ : ℝ, ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ m,
      pairLaw P (BadAt c K X P m i (.central t u)) ≤ ENNReal.ofReal δ := by
  obtain ⟨X₀, P₀, -, h1, h⟩ := central_slices hK hδ
  refine ⟨X₀, P₀, fun P hP X hX m => ?_⟩
  set r : MosaicRequest := .central t u with hr
  have key : ∀ x ∈ BadAt c K X P m i r, (∀ n, (sliceOf m r).1 n ≤ (sliceOf m r).2 n ∧ (sliceOf m r).2 n ≤ n) ∧
      (x.2.2.2 = false → centralRuns x ∈ RunsBad K X P (sliceOf m r).1 (sliceOf m r).2) := by
    rintro x ⟨h2, h3, h4, h5⟩
    have hq : (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).request = .central t u :=
      P562.readMosaicPiece_request ..
    have hv := (h2.1.2.1 _ h4).2.2.2
    rw [hq] at hv
    obtain ⟨-, -, -, -, h6, h7, h8, h9⟩ := hv
    have hl := floors_ok h6 h7 h8
    refine ⟨hl, fun hb => ?_⟩
    have hlen : (centralRuns x).length = palmBlue x := by simp [centralRuns]
    refine ⟨?_, ?_⟩
    · rw [hlen]
      exact (h3.1 _ (List.mem_append_right _ (by simp))).2
    · rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
      · rw [inner_form hb hq h8.le h9] at h5
        rw [hlen]
        exact h5
      · rw [hq] at h5; exact absurd h5 (by simp [MosaicRequest.isSweep])
  by_cases hl : ∀ n, (sliceOf m r).1 n ≤ (sliceOf m r).2 n ∧ (sliceOf m r).2 n ≤ n
  · refine (measure_mono_ae ?_).trans (h P hP X hX _ _ hl)
    filter_upwards [P1596.bit_ae P] with x hb hx
    exact (key x hx).2 hb
  · rw [eq_empty_of_forall_notMem fun x hx => hl (key x hx).1, measure_empty]; exact zero_le

/-- **One request.** -/
theorem piece_case (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) (r : MosaicRequest) : ∃ X₀ P₀ : ℝ,
    ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ m, pairLaw P (BadAt c K X P m i r) ≤ ENNReal.ofReal δ := by
  have none : r.isChunk = false → r.isSweep = false → ∃ X₀ P₀ : ℝ,
      ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ m, pairLaw P (BadAt c K X P m i r) ≤ ENNReal.ofReal δ := fun h1 h2 =>
    ⟨0, 0, fun P _ X _ m => by
      have e : BadAt c K X P m i r = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        rcases hx.2.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [P562.readMosaicPiece_request] at h
        · rw [h1] at h; exact absurd h (by simp)
        · rw [h2] at h; exact absurd h (by simp)
      rw [e, measure_empty]; exact zero_le⟩
  cases r with
  | fresh a => exact none rfl rfl
  | bridge a ε => exact none rfl rfl
  | terminal a t => exact none rfl rfl
  | sweep a t u => exact sweep_case hK hδ i a t u
  | face a ε => exact jump_case hK hδ i (.inl rfl)
  | chunk a ε t u => exact jump_case hK hδ i (.inr ⟨t, u, rfl⟩)
  | central t u => exact central_case hK hδ i t u

/-- A chart with a wrong discrepancy has a bad piece or a long first run. -/
theorem bad_somewhere {X P : ℝ} (hX : 0 ≤ X) {x : PalmSample} {m : MosaicMarks} (h1 : c.Realized x P m)
    (h2 : SizesOk c K P x m) (h : ¬ DiscOk c X P x m) :
    X < (centralHead x : ℝ) ∨ ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧ x ∈ BadAt c K X P m i r := by
  have piece : ∀ p ∈ finiteMosaicPieces x P c.key.requests m, PieceBad X P p →
      ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧ x ∈ BadAt c K X P m i r := by
    intro p hp hb
    obtain ⟨i, hi, he⟩ := piece_read hp
    refine ⟨i, p.request, hi, h1, h2, ?_, ?_⟩
    · rw [← he]; exact hp
    · rw [← he]; exact hb
  by_contra hn
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hn3 : ∀ p ∈ finiteMosaicPieces x P c.key.requests m, ¬ PieceBad X P p := fun p hp hb => by
    obtain ⟨i, r, h3, h4⟩ := piece p hp hb
    exact hn2 i r h3 h4
  refine h ⟨fun j => ?_, hn1, fun p hp hs => ?_⟩
  · cases hj : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j with
    | none =>
      have e : (chartCoordinates c.key x P m).e j = 0 := by
        change mosaicInner x P c.key.requests m j - mosaicOuter x P c.key.requests m j = 0
        unfold mosaicInner mosaicOuter; rw [hj]; rfl
      rw [e]; simp only [Int.cast_zero, abs_zero]; positivity
    | some p =>
      have e : (chartCoordinates c.key x P m).e j = (p.innerCount : ℤ) - (p.outerCount : ℤ) := by
        change mosaicInner x P c.key.requests m j - mosaicOuter x P c.key.requests m j = _
        unfold mosaicInner mosaicOuter; rw [hj]; rfl
      have hp := List.mem_filter.1 (List.mem_of_getElem? hj)
      by_contra hlt
      refine hn3 p hp.1 (.inl ⟨hp.2, ?_⟩)
      rw [e] at hlt
      push_cast at hlt
      exact not_le.1 hlt
  · by_contra hd
    push Not at hd
    exact hn3 p hp (.inr ⟨hs, fun e he => Nat.le_zero.1 (hd e he)⟩)

theorem discOk_measurable (c : FiniteChartCode) (K P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => DiscOk c K P z.1 z.2 := by
  refine Measurable.and ?_ (Measurable.and ?_ (live_measurable c P))
  · exact Measurable.forall fun j => (measurable_of_countable (fun n : ℤ => |(n : ℝ)| ≤ K * Real.sqrt P)).comp
      ((coordinates_measurable c P).2 j)
  · exact (measurable_of_countable (fun n : ℕ => (n : ℝ) ≤ K)).comp (centralHead_measurable.comp measurable_fst)

theorem head_le_of {δ : ℝ} (hδ : 0 < δ) : ∃ X₀ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ X ≥ X₀,
    pairLaw P {x | X < (centralHead x : ℝ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨X₀, P₀, -, h1, h⟩ := central_first hδ
  refine ⟨X₀, P₀, h1, fun P hP X hX => (measure_mono_ae ?_).trans (h P hP X hX)⟩
  have hb : ∀ᵐ x ∂pairLaw P, 0 < palmBlue x := by
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
    exact Filter.Eventually.of_forall fun x hx => (P659.weight_support hx).2.1
  filter_upwards [P1596.bit_ae P, hb] with x hx hk hX'
  have hX' : X < (centralHead x : ℝ) := hX'
  rw [head_form hx hk] at hX'
  exact_mod_cast hX'

/-- **`P1302.Gap2`.** -/
theorem Gap2_of : CriticalFK.P1302.Gap2 := by
  intro c _ bound K hK ε hε
  set q := mosaicRequests c.key.requests with hq
  set S : Set MosaicMarks := {m | boundedChartMarks c bound m} with hS
  have hSf : mosaicMarkLaw S ≠ ∞ := (boundedMarks_finite c bound).ne
  set F := (mosaicMarkLaw S).toReal
  set δ : ℝ := ε / ((q.length + 1) * (F + 1)) with hδ'
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, P₁, hP₁, h1⟩ := head_le_of hδ
  have h2 : ∀ i, ∃ X₀ P₀ : ℝ, ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ m r, q[i]? = some r →
      pairLaw P (BadAt c K X P m i r) ≤ ENNReal.ofReal δ := by
    intro i
    cases hr : q[i]? with
    | none => exact ⟨0, 0, fun P _ X _ m r h => by cases h⟩
    | some r =>
      obtain ⟨X₀, P₀, h⟩ := piece_case (c := c) hK hδ i r
      exact ⟨X₀, P₀, fun P hP X hX m r' h' => by obtain rfl := Option.some.inj h'; exact h P hP X hX m⟩
  choose X₀ P₀ h2 using h2
  obtain ⟨X₂, hX₂⟩ := Finset.exists_le ((Finset.range q.length).image X₀)
  obtain ⟨P₂, hP₂⟩ := Finset.exists_le ((Finset.range q.length).image P₀)
  refine ⟨max 1 (max X₁ X₂), max P₁ P₂, le_max_left _ _, fun P hP => ?_⟩
  set X := max 1 (max X₁ X₂)
  have hX1 : 1 ≤ X := le_max_left _ _
  have hP1 : P₁ ≤ P := (le_max_left _ _).trans hP
  have hP0 : 0 < P := by linarith
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP0
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hSm : MeasurableSet S := measurableSet_setOfPred.2 (P1115.bounded_measurable c bound)
  have hE : MeasurableSet {z : PalmSample × MosaicMarks | boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2 ∧
      SizesOk c K P z.1 z.2 ∧ ¬ DiscOk c X P z.1 z.2} :=
    measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and
      ((P1115.realized_measurable c P).and ((sizesOk_measurable c K P).and (discOk_measurable c X P).not)))
  have h3 : ∀ m, pairLaw P {x | c.Realized x P m ∧ SizesOk c K P x m ∧ ¬ DiscOk c X P x m} ≤
      ENNReal.ofReal ((q.length + 1) * δ) := by
    intro m
    let B : ℕ → Set PalmSample := fun i => match q[i]? with | none => ∅ | some r => BadAt c K X P m i r
    have hB : ∀ i ∈ Finset.range q.length, pairLaw P (B i) ≤ ENNReal.ofReal δ := by
      intro i hi
      simp only [B]
      cases hr : q[i]? with
      | none => simp
      | some r =>
        exact h2 i P (((hP₂ _ (Finset.mem_image_of_mem _ hi)).trans (le_max_right _ _)).trans hP) X
          (((hX₂ _ (Finset.mem_image_of_mem _ hi)).trans (le_max_right _ _)).trans (le_max_right _ _)) m r hr
    have hsub : {x | c.Realized x P m ∧ SizesOk c K P x m ∧ ¬ DiscOk c X P x m} ⊆
        {x | X < (centralHead x : ℝ)} ∪ ⋃ i ∈ Finset.range q.length, B i := by
      rintro x ⟨g1, g2, g3⟩
      rcases bad_somewhere (by linarith) g1 g2 g3 with h | ⟨i, r, h4, h5⟩
      · exact .inl h
      · refine .inr (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h4).1, ?_⟩)
        have h4 : q[i]? = some r := h4
        simp only [B, h4]
        exact h5
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    calc _ ≤ ENNReal.ofReal δ + ∑ i ∈ Finset.range q.length, ENNReal.ofReal δ :=
          add_le_add (h1 P hP1 X ((le_max_left _ _).trans (le_max_right _ _)))
            ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hB))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hδ.le (by positivity)]
          congr 1; ring
  rw [Measure.prod_apply_symm hE]
  calc _ ≤ ∫⁻ m, S.indicator (fun _ => ENNReal.ofReal ((q.length + 1) * δ)) m ∂mosaicMarkLaw := by
        refine lintegral_mono fun m => ?_
        by_cases hm : m ∈ S
        · rw [indicator_of_mem hm]
          exact (measure_mono fun x hx => hx.2).trans (h3 m)
        · rw [indicator_of_notMem hm]
          exact (measure_mono_null (t := ∅) (fun x hx => hm hx.1) measure_empty).le
    _ = ENNReal.ofReal ((q.length + 1) * δ) * ENNReal.ofReal F := by
        rw [lintegral_indicator_const hSm, ENNReal.ofReal_toReal hSf]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hδ', show ((q.length : ℝ) + 1) * (ε / ((q.length + 1) * (F + 1))) * F = ε * (F / (F + 1)) by field_simp]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

end CriticalFK.P1594

#print axioms CriticalFK.P1594.Gap2_of
