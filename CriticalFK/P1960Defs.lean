import CriticalFK.P1923Plan
import CriticalFK.P878Tips
import CriticalFK.P865Nest

/-! P1960: values of the linear forms at the scales of the key of a chart, and the forms which are not 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1960
open I01 P1402 P1923

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem lin_sub (c : FiniteChartCode) (v w : Fin c.firsts → ℝ) (s : ChartScales) :
    lin c (v - w) s = lin c v s - lin c w s := by
  simp [lin, sub_mul, Finset.sum_sub_distrib]
theorem lin_smul (c : FiniteChartCode) (r : ℝ) (w : Fin c.firsts → ℝ) (s : ChartScales) :
    lin c (r • w) s = r * lin c w s := by
  simp [lin, Finset.mul_sum, mul_assoc]
theorem lin_sum (c : FiniteChartCode) {ι : Type} (A : Finset ι) (w : ι → Fin c.firsts → ℝ) (s : ChartScales) :
    lin c (∑ i ∈ A, w i) s = ∑ i ∈ A, lin c (w i) s := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [lin]
  | insert a A ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add, ih]

theorem keyForm_one {K : S12.CoordinateKey} (h : K ∈ c.key.schema.first) : ∃ q : Fin c.firsts, c.key.schema.first[q] = K := by
  obtain ⟨n, hn, h⟩ := List.getElem_of_mem h
  exact ⟨⟨n, hn⟩, h⟩

/-- A coordinate form reads the integer of its key. -/
theorem lin_key (hx : c.Realized x P m) {K : S12.CoordinateKey} (h : K ∈ c.key.schema.first) (hf : ∀ b n, K ≠ .freshMark b n) :
    lin c (keyForm c K) (keyScales c P (rawChartKey c x P m)) = mosaicFirstValue x P c.key.requests m K / P := by
  obtain ⟨q, hq⟩ := keyForm_one h
  have hn := P878.keys_nodup hx
  unfold lin
  rw [Finset.sum_eq_single q]
  · have h1 : (keyScales c P (rawChartKey c x P m)).1 q = ((rawChartKey c x P m).2.2.1 q : ℝ) / P := by
      simp [keyScales]
    rw [h1]
    have h2 : (rawChartKey c x P m).2.2.1 q = mosaicFirstValue x P c.key.requests m K := by
      simp only [rawChartKey, chartCoordinates]
      rw [hq]
      cases K <;> first | rfl | exact absurd rfl (hf _ _)
    rw [h2]
    simp [keyForm, hq]
  · intro r _ hr
    have : c.key.schema.first[r] ≠ K := fun h' => hr (Fin.ext ((List.Nodup.getElem_inj_iff hn).1 (h'.trans hq.symm)))
    rw [show keyForm c K r = 0 from ite_eq_right this, zero_mul]
  · simp

theorem outer_mem' {i r} (h : (P1752.reqs c)[i]? = some r) (hr : r.isChunk = true) :
    S12.CoordinateKey.outer (chunkRank (P1752.reqs c) i) ∈ c.key.schema.first :=
  P881.key_mem h (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)
theorem bridge_mem {i a ε} (h : (P1752.reqs c)[i]? = some (.bridge a ε)) : S12.CoordinateKey.bridge i ∈ c.key.schema.first :=
  P881.key_mem h (by simp [requestCoordinates]) (by simp)

/-- A slice form reads the outer count. -/
theorem lin_outer (hx : c.Realized x P m) {i r} (h : (P1752.reqs c)[i]? = some r) (hr : r.isChunk = true) :
    lin c (outerForm c i) (keyScales c P (rawChartKey c x P m)) = (P1752.pieceOf c x P m i r).outerCount / P := by
  rw [outerForm, lin_key hx (outer_mem' h hr) (by simp)]
  simp [mosaicFirstValue, P865.outer_value (x := x) (P := P) (m := m) h hr]

theorem central_chunk {i} (h : i ∈ P865.centrals (P1752.reqs c)) : ∃ t u, (P1752.reqs c)[i]? = some (.central t u) := by
  obtain ⟨-, r, hr, t, u, rfl⟩ := Finset.mem_filter.mp h
  exact ⟨t, u, hr⟩

theorem root_cut (hx : c.Realized x P m) : ∃ pair, embeddedCut (markedLoop x) = some pair := by
  have A := P865.adm_of hx.1
  obtain ⟨i, r, hi, -⟩ := A.cover (P865.centreOf x (Classical.arbitrary _))
  have hv := A.valid i r hi
  by_cases hr : P874.IsCentral r
  · obtain ⟨t, u, rfl⟩ := hr
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
    have h1 : mosaicState x [] 0 = some z := hz
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.1 h1
    exact P865.cut_of hd
  · obtain ⟨d, hd⟩ := P865.caller_of hv hr
    exact P865.cut_of hd

/-- **The central form is the length of the central ring.** -/
theorem lin_central (hx : c.Realized x P m) :
    lin c (centralForm c) (keyScales c P (rawChartKey c x P m)) = palmBlue x / P := by
  obtain ⟨pair, hp⟩ := root_cut hx
  have h0 : (palmBlue x : ℝ) = ((∑ i ∈ P865.centrals (P1752.reqs c), P865.outerAt x P m (P1752.reqs c) i : ℤ) : ℝ) := by
    rw [(P865.central_lengths (P865.adm_of hx.1) hp).1]; rfl
  rw [h0, centralForm, lin_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨t, u, h⟩ := central_chunk hi
  rw [lin_outer hx h rfl]
  simp [P865.outerAt, P865.pieceAt, h]

theorem blue_pos (hx : c.Realized x P m) : 0 < palmBlue x := by
  have A := P865.adm_of hx.1
  obtain ⟨pair, hp⟩ := root_cut hx
  obtain ⟨j, hj, h⟩ := P865.central_full A hp ⟨0, (P865.central_panel hp).1⟩
  exact (Nat.zero_le _).trans_lt (P865.central_bound A hj h)

/-- The size which decides whether the jump of request number j is large. -/
def sizeForm (c : FiniteChartCode) (j : ℕ) : Fin c.firsts → ℝ := match (P1752.reqs c)[j]? with
  | some (.bridge _ _) => keyForm c (.bridge j)
  | some (.face _ _) => outerForm c j
  | some (.chunk _ _ _ _) => ∑ i ∈ P1752.ringOf (P1752.reqs c) j, outerForm c i
  | _ => 0

def cutForm (c : FiniteChartCode) (j : ℕ) (κ : ℚ) : Fin c.firsts → ℝ := sizeForm c j - (κ : ℝ) • centralForm c

theorem outer_apply {i r} (h : (P1752.reqs c)[i]? = some r) (hr : r.isChunk = true) {q : Fin c.firsts} {j r'}
    (hj : (P1752.reqs c)[j]? = some r') (hr' : r'.isChunk = true)
    (hq : c.key.schema.first[q] = .outer (chunkRank (P1752.reqs c) j)) : outerForm c i q = if i = j then 1 else 0 := by
  have : (c.key.schema.first[q] = .outer (chunkRank (P1752.reqs c) i)) ↔ i = j := by
    rw [hq, S12.CoordinateKey.outer.injEq]
    exact ⟨fun h1 => P881.rank_inj _ _ h hr hj hr' h1.symm, fun h1 => by rw [h1]⟩
  simp only [outerForm, keyForm, this]

theorem central_ne (hx : c.Realized x P m) : centralForm c ≠ 0 := by
  intro h
  have h1 := lin_central hx
  rw [h, lin_zero] at h1
  have h2 : (0:ℝ) < palmBlue x := by exact_mod_cast blue_pos hx
  have h3 : 0 < P := by
    obtain ⟨i, r, hi, -⟩ := (P865.adm_of hx.1).cover (P865.centreOf x (Classical.arbitrary _))
    exact ((P865.adm_of hx.1).valid i r hi).1
  exact (div_pos h2 h3).ne h1

theorem central_apply {q : Fin c.firsts} {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true)
    (hq : c.key.schema.first[q] ∈ requestCoordinates (P1752.reqs c) j r) : centralForm c q = 0 := by
  rw [centralForm, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨t, u, h⟩ := central_chunk hi
  by_cases hc : r.isChunk = true
  · have hq' : c.key.schema.first[q] = .outer (chunkRank (P1752.reqs c) j) := by
      cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]
    rw [outer_apply h rfl hj hc hq']
    refine ite_eq_right ?_
    rintro rfl
    rw [h] at hj; cases hj; cases hr
  · have : c.key.schema.first[q] = .bridge j := by
      cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates, MosaicRequest.isJump]
    simp [outerForm, keyForm, this]

theorem cut_ne {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) (κ : ℚ) : cutForm c j κ ≠ 0 := by
  obtain ⟨K, hK, hf, hs⟩ : ∃ K ∈ requestCoordinates (P1752.reqs c) j r, (∀ b n, K ≠ .freshMark b n) ∧
      ∀ q : Fin c.firsts, c.key.schema.first[q] = K → sizeForm c j q = 1 := by
    cases r with
    | bridge a ε => exact ⟨.bridge j, by simp [requestCoordinates], by simp, fun q hq => by simp only [sizeForm, hj, keyForm, hq, ite_true]⟩
    | face a ε =>
      refine ⟨.outer (chunkRank (P1752.reqs c) j), by simp [requestCoordinates], by simp, fun q hq => ?_⟩
      simp only [sizeForm, hj]
      rw [outer_apply hj rfl hj rfl hq]; simp
    | chunk a ε t u =>
      refine ⟨.outer (chunkRank (P1752.reqs c) j), by simp [requestCoordinates], by simp, fun q hq => ?_⟩
      simp only [sizeForm, hj, Finset.sum_apply]
      have hm : j ∈ P1752.ringOf (P1752.reqs c) j := Finset.mem_filter.2
        ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1, ⟨_, hj, rfl⟩, j, .refl, .refl⟩
      rw [Finset.sum_eq_single_of_mem j hm]
      · rw [outer_apply hj rfl hj rfl hq]; simp
      · intro i hi hij
        obtain ⟨-, ⟨b, hb, hb'⟩, -⟩ := Finset.mem_filter.1 hi
        rw [outer_apply hb (P1752.cut_chunk hb') hj rfl hq]; simp [hij]
    | _ => cases hr
  obtain ⟨q, hq⟩ := keyForm_one (P881.key_mem hj hK hf)
  intro h
  have h1 := congrFun h q
  simp only [cutForm, Pi.sub_apply, Pi.smul_apply, central_apply hj hr (hq ▸ hK), hs q hq, Pi.zero_apply] at h1
  simp at h1

theorem bridges_ne {i j a ε} (hi : (P1752.reqs c)[i]? = some (.bridge a ε)) (hij : i ≠ j) : keyForm c (.bridge i) - keyForm c (.bridge j) ≠ 0 := by
  obtain ⟨q, hq⟩ := keyForm_one (bridge_mem hi)
  intro h
  have h1 := congrFun h q
  simp [keyForm, hq, hij] at h1

/-- What a designated jump reads. -/
theorem jump_get (hx : c.Realized x P m) {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) :
    ∃ e, (P1752.pieceOf c x P m j r).events = [e] ∧ (P1752.pieceOf c x P m j r).last = (P1752.pieceOf c x P m j r).first + 1 ∧
      (mosaicTrace x r.address)[(P1752.pieceOf c x P m j r).first]? = some e ∧
      (if isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k) := by
  have hv := (P865.adm_of hx.1).valid j r hj
  have key : ∀ ε, (∃ e, mosaicJump x r.address P ε (isUp r) (m.2[j]?.getD 0) =
      some ((P1752.pieceOf c x P m j r).first, e) ∧ (P1752.pieceOf c x P m j r).events = [e] ∧
      (P1752.pieceOf c x P m j r).last = (P1752.pieceOf c x P m j r).first + 1) →
      ∃ e, (P1752.pieceOf c x P m j r).events = [e] ∧ (P1752.pieceOf c x P m j r).last = (P1752.pieceOf c x P m j r).first + 1 ∧
      (mosaicTrace x r.address)[(P1752.pieceOf c x P m j r).first]? = some e ∧
      (if isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k) := by
    rintro ε ⟨e, h1, h2, h3⟩
    refine ⟨e, h2, h3, (P1302.jump_read h1).1, ?_⟩
    simp only [mosaicJump, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨i', hi, e', he, h4, rfl⟩ := h1
    have h5 := (List.mem_filter.1 (List.mem_of_getElem? hi)).2
    rw [he] at h5
    simp only [Option.map_some] at h5
    rcases hs : e'.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> rw [hs] at h5 <;> simp at h5
    · rw [h5.1]; simp
    · rw [h5.1]; simp
  have hl := hv.2.2.2
  rw [P562.readMosaicPiece_request] at hl
  cases r with
  | bridge a ε =>
    refine key ε ?_
    have hl := hl.2
    rcases hj' : mosaicJump x a P ε false (m.2[j]?.getD 0) with _ | ⟨n, e⟩
    · simp [readMosaicPiece, MosaicRequest.address, hj'] at hl
    · exact ⟨e, by simp [readMosaicPiece, MosaicRequest.address, hj', isUp]⟩
  | face a ε =>
    refine key ε ?_
    have hl := hl.2
    rcases hj' : mosaicJump x a P ε true (m.2[j]?.getD 0) with _ | ⟨n, e⟩
    · simp [readMosaicPiece, MosaicRequest.address, hj'] at hl
    · exact ⟨e, by simp [readMosaicPiece, MosaicRequest.address, hj', isUp]⟩
  | chunk a ε t u =>
    refine key ε ?_
    have hl := hl.2.2.2.2.2.2.2.2.1
    rcases hj' : mosaicJump x a P ε true (m.2[j]?.getD 0) with _ | ⟨n, e⟩
    · simp [readMosaicPiece, MosaicRequest.address, hj'] at hl
    · exact ⟨e, by simp [readMosaicPiece, MosaicRequest.address, hj', isUp]⟩
  | _ => cases hr

end CriticalFK.P1960
