import CriticalFK.P1682Final
import CriticalFK.P1674Limit
import CriticalFK.P1676
import CriticalFK.P1678Final

/-! P1682: the discrepancies of the chunks are of smaller order than the scale, for both kinds of extraction; what holds at almost every sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680 P1681

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks} {n : S12.Address}

theorem disc_small (S : Spot p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hc : r.isChunk = true) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, |((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).innerCount : ℝ) -
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerCount| ≤ η * p.scale j := by
  have ring : ∀ {n ε}, P1311.asks r = some (n, ε, true) → r.address = n →
      (∀ᶠ j in atTop, ∀ k e s runs, mosaicJump (p.finite j ω) n (p.scale j) ε true (m.2[i]?.getD 0) = some (k, e) → e.step = .face s runs →
        ∃ lo hi, lo ≤ hi ∧ hi ≤ runs.length ∧ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerCount = hi - lo ∧
          (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).innerCount = ((runs.drop lo).take (hi - lo)).sum) →
      (∀ᶠ j in atTop, ∀ k e s l, mosaicJump (p.finite j ω) n (p.scale j) ε true (m.2[i]?.getD 0) = some (k, e) → e.step = .bridge s l →
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerCount = 0 ∧
          (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).innerCount = 0) →
      ∀ᶠ j in atTop, |((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).innerCount : ℝ) -
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerCount| ≤ η * p.scale j := by
    intro n ε ha hn h1 h2
    obtain ⟨A, v, hv, hf⟩ := follow S.site.ready.base n (hn ▸ here_req S hr)
    filter_upwards [S.legal.at hr, hf, (S.slice η hη).2 A, S.site.ready.base.scale.eventually_gt_atTop 0, h1, h2] with j a1 a2 a3 a4 a5 a6
    obtain ⟨⟨k, e⟩, hq⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece ha a1)
    have he : e ∈ requestTrace (p.finite j ω) A := by
      obtain ⟨k', -, h8⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨e', h8, h9⟩ := Option.bind_eq_some_iff.1 h8
      cases h9
      rw [P1374.trace_same a2] at h8
      exact List.mem_of_getElem? h8
    cases hs : e.step with
    | bridge s l =>
      obtain ⟨b1, b2⟩ := a6 k e s l hq hs
      rw [b1, b2]; simpa using (mul_pos hη a4).le
    | face s runs =>
      obtain ⟨lo, hi, b1, b2, b3, b4⟩ := a5 k e s runs hq hs
      rw [b3, b4, Nat.cast_sub b1]
      exact (a3 e he s runs hs lo hi b1 b2).le
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u =>
    filter_upwards [S.legal.at hr, (S.slice η hη).1] with j hj h1
    obtain ⟨-, -, -, -, -, -, -, -, -, h2, h3⟩ := hj
    set q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.central t u) with hq
    have h4 := h1 q.outerStart q.outerStop h2.le h3
    have e1 : q.innerCount = ((List.finRange (centralPanel (p.finite j ω)).length).filter fun i =>
          q.outerStart ≤ (centralPanel (p.finite j ω)).baseIndex i ∧
            (centralPanel (p.finite j ω)).baseIndex i < q.outerStop).length - q.outerCount := rfl
    rw [e1]
    set N := ((List.finRange (centralPanel (p.finite j ω)).length).filter fun i =>
          q.outerStart ≤ (centralPanel (p.finite j ω)).baseIndex i ∧
            (centralPanel (p.finite j ω)).baseIndex i < q.outerStop).length
    have e2 : (q.outerCount : ℝ) = (q.outerStop : ℝ) - q.outerStart := by
      unfold MosaicPiece.outerCount; rw [Nat.cast_sub h2.le]
    rw [← e2] at h4
    have h5 := abs_lt.mp h4
    have hηP : 0 < η * p.scale j := (abs_nonneg _).trans_lt h4
    rcases le_total q.outerCount N with h6 | h6
    · rw [Nat.cast_sub h6, abs_le]; constructor <;> linarith
    · have h7 : (N : ℝ) ≤ q.outerCount := by exact_mod_cast h6
      rw [Nat.sub_eq_zero_of_le h6, abs_le]; push_cast; constructor <;> linarith [(Nat.cast_nonneg q.outerCount : (0:ℝ) ≤ _)]
  | face n ε =>
    refine ring rfl rfl (.of_forall fun j k e s runs hq hs => ⟨0, runs.length, Nat.zero_le _, le_rfl, ?_⟩) (.of_forall fun j k e s l hq hs => ?_) <;>
      simp [readMosaicPiece, MosaicRequest.address, hq, hs, MosaicPiece.outerCount, MosaicPiece.innerCount]
  | chunk n ε t u =>
    refine ring rfl rfl ((S.legal.at hr).mono fun j hj k e s runs hq hs => ?_) (.of_forall fun j k e s l hq hs => ?_)
    · replace hj := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj
      obtain ⟨-, -, -, -, -, -, -, h5, -, e', he', s', v, h6, h7⟩ := hj
      simp only [readMosaicPiece, MosaicRequest.address, hq, hs, List.mem_singleton] at h5 he' h7
      subst he'
      cases hs.symm.trans h6
      refine ⟨_, _, h5.le, h7, ?_, ?_⟩ <;>
      simp [readMosaicPiece, MosaicRequest.address, hq, hs, MosaicPiece.outerCount, MosaicPiece.innerCount]
    · simp [readMosaicPiece, MosaicRequest.address, hq, hs, MosaicPiece.outerCount, MosaicPiece.innerCount]

/-- The discrepancies of a chart vanish in the unit of the scale. -/
theorem disc_lim {c : FiniteChartCode} {z : Ω × MosaicMarks} (S : Spot p z.1 c.key.requests z.2) (i : Fin c.key.schema.chunks) :
    Tendsto (fun j => (P881.coordE p c z j i : ℝ) / p.scale j) atTop (𝓝 0) := by
  have e : ∀ j, P881.coordE p c z j i = mosaicInner (p.finite j z.1) (p.scale j) c.key.requests z.2 i -
      mosaicOuter (p.finite j z.1) (p.scale j) c.key.requests z.2 i := fun j => rfl
  simp only [e]
  rcases P1311.ranked c.key.requests MosaicRequest.isChunk i with h1 | ⟨k, r, hr, hc, h1⟩
  · have e1 : ∀ x P m, pieceWithChunk (finiteMosaicPieces x P c.key.requests m) i = none := h1
    simp [mosaicInner, mosaicOuter, e1]
  · have e1 : ∀ x P m, pieceWithChunk (finiteMosaicPieces x P c.key.requests m) i = some (readMosaicPiece x P (mosaicRequests c.key.requests) m k r) := h1
    refine P1311.tendsto_of_close fun η hη => ?_
    filter_upwards [disc_small S hr hc hη, S.site.ready.base.scale.eventually_gt_atTop 0] with j h2 hP
    simp only [mosaicInner, mosaicOuter, e1, Option.map_some, Option.getD_some]
    push_cast
    rwa [sub_zero, abs_div, abs_of_pos hP, div_le_iff₀ hP]

theorem extraction_of {p : PrimaryData Ω} (hp : P1630.Extr p) : Extraction p := by
  rcases hp with hp | ⟨n, hp, -⟩
  exacts [.inl hp.1, .inr ⟨n, hp⟩]

/-- Almost every sample is good, for almost all marks. -/
theorem spot_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : P1630.Extr p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Spot p z.1 h z.2 := by
  have pp := hp.prob
  have hL : LowsConverge := P1674.Gap1_of hT hF
  have hM : LowMeasurable := P1675.Gap2_of
  have hP : PathGeneric := P1677.Gap4_of P1676.Gap3_of hM
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hs : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (hp.mesh.mono fun ω h => h.2.2.2.2)
  filter_upwards [P1680.site_ae hT hF hL (equal_of hT hF hL) hP hC hM (extraction_of hp) hp.limits h, hs, P1681.generic_ae p hp.meas h] with z h1 h2 h3 ha
  exact ⟨h1 ha, h2, h3⟩

end CriticalFK.P1682
#print axioms CriticalFK.P1682.spot_ae
#print axioms CriticalFK.P1682.disc_lim
