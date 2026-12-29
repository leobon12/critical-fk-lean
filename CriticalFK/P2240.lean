import CriticalFK.P2240Count
import CriticalFK.P2133Plan
import CriticalFK.P2130Stage

/-! P2240: `P2133.Gap3`, rings are fine. Two places of one rim of a ring at distance at most ρ P lie in one slice of the ring with few outer bases (`P2240Count.gap`; for the inner rim
with `SliceBalance`), and such a slice is small by `RingMesh`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2240
open I01 P1856 P2051 P2133 P2129 S03
open P865 (isRing)

/-- The rim of a ring is one of its two interfaces. -/
theorem rim_ring {S : Scene} {k i : ℕ} {q : MosaicRequest} (H : Num S k i q) (hq : isRing q = true) {y : ℕ} {e : ℕ × ℕ} (h : e ∈ rim S k y) :
    e ∈ (pc S i q).panel.interface (pc S i q).outerStart (pc S i q).outerStop (decide (y = 0)) := by
  rw [rim_eq, H.piece] at h
  simp only [Option.map_some, Option.getD_some, rimOf] at h
  rw [P865.request_eq] at h
  cases q <;> simp only [isRing, Bool.false_eq_true] at hq
  all_goals
    rcases y with _ | _ | y
    · simpa using h
    · simpa using h
    · simp at h

/-- **One scene.** Two places of one rim lie in one slice; b, b' are the base numbers. -/
theorem places {S : Scene} (hF : S.Fit) {k i : ℕ} {q : MosaicRequest} (H : Num S k i q) (hq : isRing q = true) : ∃ z e s runs,
    (mosaicTrace S.real.sample q.address)[(pc S i q).first]? = some e ∧ mosaicState S.real.sample q.address (pc S i q).first = some z ∧ e.step = .face s runs ∧
    ∀ {a a' : Spot} {y p p' : ℕ}, a.1 = k → a'.1 = k → Rim S a y p → Rim S a' y p' → ∃ t t' lo hi, S.flag a = some t ∧ S.flag a' = some t' ∧
      t ∈ (facePanel S.real.sample.2.1 z e).sliceFlags lo (hi + 1) ∧ t' ∈ (facePanel S.real.sample.2.1 z e).sliceFlags lo (hi + 1) ∧ lo ≤ hi ∧ hi < runs.length ∧
      (hi ≤ lo + 1 + ((p' - p) + (p - p')) ∨
        (lo + 1 ≤ hi ∧ (((runs.drop (lo + 1)).take (hi - (lo + 1))).sum ≤ (p' - p) + (p - p')))) := by
  obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF hq
  refine ⟨z, e, s, runs, L.trace, L.state, L.face, fun {a a' y p p'} ha ha' h h' => ?_⟩
  obtain ⟨T, f, g, R⟩ := P1343.face_tidy L.valid L.face
  have hE := P1343.event_face L.valid L.face
  have hk : 0 < runs.length := hE.1
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨t', h1', h2'⟩ := h'
  rw [ha] at h2
  rw [ha'] at h2'
  have h3 := rim_ring H hq h2
  have h3' := rim_ring H hq h2'
  rw [L.panel] at h3 h3'
  obtain ⟨j, j', l1, l2, hg⟩ := gap R T hk h3 h3'
  have hin : ∀ (j : Fin (facePanel S.real.sample.2.1 z e).length) (t : Fl S), (facePanel S.real.sample.2.1 z e).label j = some (label S t) → ∀ lo hi, lo ≤ (facePanel S.real.sample.2.1 z e).baseIndex j → (facePanel S.real.sample.2.1 z e).baseIndex j < hi → t ∈ (facePanel S.real.sample.2.1 z e).sliceFlags lo hi := by
    intro j t hl lo hi h4 h5
    obtain ⟨b, hb⟩ := L.ringed.flag j
    refine ⟨j, h4, h5, _, hb, ?_⟩
    have h6 := P656.sideNumber_injective (Option.some.inj (hl.symm.trans (L.ringed.label j b)))
    exact Sum.inr.inj h6
  have hlt : ∀ j, (facePanel S.real.sample.2.1 z e).baseIndex j < runs.length := by
    obtain ⟨_, _, -, -, -, -, hb, -⟩ := R.ex
    exact fun j => hb j hk
  refine ⟨t, t', min ((facePanel S.real.sample.2.1 z e).baseIndex j) ((facePanel S.real.sample.2.1 z e).baseIndex j'), max ((facePanel S.real.sample.2.1 z e).baseIndex j) ((facePanel S.real.sample.2.1 z e).baseIndex j'), h1, h1', hin j t l1 _ _ (min_le_left _ _) (by omega),
    hin j' t' l2 _ _ (min_le_right _ _) (by omega), by omega, max_lt (hlt j) (hlt j'), ?_⟩
  have m1 := hlt j
  have m2 := hlt j'
  generalize (facePanel S.real.sample.2.1 z e).baseIndex j = b at *
  generalize (facePanel S.real.sample.2.1 z e).baseIndex j' = b' at *
  by_cases hy : y = 0
  · left
    simp only [hy, decide_true, ite_true] at hg
    omega
  · simp only [hy, decide_false, Bool.false_eq_true, ite_false] at hg
    by_cases hb : min b b' + 1 ≤ max b b'
    swap
    · left; omega
    right
    refine ⟨hb, ?_⟩
    have hf : ∃ f, FacePanelIdentification S.real.sample.2.1 z s runs e.child e.after.disk f := by
      obtain ⟨-, -, -, f, h1, h2, h3, -⟩ := hE
      exact ⟨f, h1, h2, h3⟩
    have e1 : P965.innerBefore (facePanel S.real.sample.2.1 z e) (max b b') = _ := P1681.inner_face L.face hf (max_lt m1 m2).le
    have e2 : P965.innerBefore (facePanel S.real.sample.2.1 z e) (min b b' + 1) = _ := P1681.inner_face L.face hf (hb.trans (max_lt m1 m2).le)
    rw [e1, e2] at hg
    have e3 : (runs.take (max b b')).sum = (runs.take (min b b' + 1)).sum + ((runs.drop (min b b' + 1)).take (max b b' - (min b b' + 1))).sum := by
      rw [← List.sum_append, ← List.take_add, Nat.add_sub_cancel' hb]
    omega

/-- What is used at almost every sample. -/
theorem good_ae (hB : Base) (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
    P1374.Base C.x.primary s.1 ∧ RingMesh C.x.primary s.1 ∧ SliceBalance C.x.primary s.1 ∧ ∀ᶠ j in atTop, (C.scene j s).Fit := by
  obtain ⟨X, -, -⟩ := P1468.kind_ae hB.1 hB.2.1 (P599.marked_of_surface C.kind C.x C.blocks.1)
  have := P599.Cut.markLaw_sfinite
  have h1 : ∀ᵐ ω ∂C.x.primary.law, P1374.Base C.x.primary ω ∧ RingMesh C.x.primary ω ∧ SliceBalance C.x.primary ω := by
    filter_upwards [P964.base_ae X, X.mesh] with ω a1 a2 using ⟨a1, a2.2.2.1, a2.2.2.2.2⟩
  refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
  have hS := P2046.case_stable C bound
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h1), P2127.stage_bit C _, ae_restrict_mem₀ hS.null] with s a1 a2 a3
  refine ⟨a1.1, a1.2.1, a1.2.2, ?_⟩
  filter_upwards [a3] with j hj using ⟨⟨C.sep, a2 j⟩, hj.2⟩

/-- **`P2133.Gap3`.** No hypotheses. -/
theorem Gap3_of : CriticalFK.P2133.Gap3 := by
  intro hB C k hk κ hκ
  filter_upwards [good_ae hB C] with s ⟨g, hR, hS, hfit⟩
  obtain ⟨i, q, hq, hN⟩ : ∃ i q, isRing q = true ∧ ∀ j, Num (C.scene j s) k i q := by
    have key : ∀ q, asked C k = some q → isRing q = true → ∃ i q, isRing q = true ∧ ∀ j, Num (C.scene j s) k i q := fun q h h' => by
      obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨i, q, h', fun j => ⟨h1, h2⟩⟩
    rcases hk with ⟨b, ε, h⟩ | ⟨b, ε, t, u, h⟩
    · exact key _ h rfl
    · exact key _ h rfl
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2044.view C s.1).continuous) κ hκ
  -- the limit address of the caller
  obtain ⟨b, v, -, hf⟩ := P1374.follow g q.address (hfit.mono fun j hF => by
    obtain ⟨z, e, _, _, -, h, -⟩ := places hF (hN j) hq
    exact P1118.caller_of_state h)
  obtain ⟨c, hc, hsmall⟩ := (hR δ hδ).2 b
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [hfit, hf, hsmall, (hS (c / 4) (by positivity)).2 b, g.scale.eventually_ge_atTop (4 / c)] with j hF hj h1 h2 h3
  obtain ⟨z, e, sd, runs, he, hz, hs, hp⟩ := places hF (hN j) hq
  intro a a' y p p' ha ha' r r' hpp x hx x' hx'
  obtain ⟨t, t', lo, hi, f1, f2, m1, m2, hle, hlt, hd⟩ := hp ha ha' r r'
  have he' : (requestTrace (C.x.primary.finite j s.1) b)[_]? = some e := P1374.trace_same hj ▸ he
  have hz' : requestState (C.x.primary.finite j s.1) b _ = some z := P873.state_same hj _ ▸ hz
  have hP : (C.scene j s).real.scale = C.x.primary.scale j := rfl
  rw [hP] at hpp
  have hc4 : 4 ≤ C.x.primary.scale j * c := (div_le_iff₀ hc).1 h3
  have hdist : (((p' - p) + (p - p') : ℕ) : ℝ) ≤ c / 4 * C.x.primary.scale j := by
    refine le_trans (le_of_eq ?_) hpp
    rcases le_total p p' with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  have hshort : ((hi + 1 : ℕ) : ℝ) - lo ≤ c * C.x.primary.scale j := by
    push_cast
    rcases hd with hd | ⟨h4, h5⟩
    · have : (hi : ℝ) ≤ lo + 1 + (((p' - p) + (p - p') : ℕ) : ℝ) := by exact_mod_cast hd
      linarith
    · have h6 := (abs_lt.1 (h2 e (List.mem_of_getElem? he') sd runs hs (lo + 1) hi h4 hlt.le)).1
      have h7 : (((runs.drop (lo + 1)).take (hi - (lo + 1))).sum : ℝ) ≤ (((p' - p) + (p - p') : ℕ) : ℝ) := by exact_mod_cast h5
      push_cast at h6 h7 hdist
      linarith
  have hsl := h1 _ z e hz' he' lo (hi + 1) hshort
  have key : ∀ (a : Spot) t, (C.scene j s).flag a = some t → t ∈ (facePanel (C.x.primary.finite j s.1).2.1 z e).sliceFlags lo (hi + 1) → ∀ x ∈ (C.scene j s).spot a,
      ∃ w ∈ C.x.primary.placement s.1 j '' (facePanel (C.x.primary.finite j s.1).2.1 z e).slice lo (hi + 1), P2044.view C s.1 w = x := by
    intro a t hfl hm x hx
    unfold Scene.spot at hx
    rw [hfl] at hx
    have hx2 := (P2044.drawing_image C j s.1 _).subset hx
    obtain ⟨w, hw, rfl⟩ := hx2
    exact ⟨w, image_mono (subset_iUnion₂_of_subset t hm subset_rfl) hw, rfl⟩
  obtain ⟨w, hw, rfl⟩ := key a t f1 m1 x hx
  obtain ⟨w', hw', rfl⟩ := key a' t' f2 m2 x' hx'
  exact (hu (hsl w hw w' hw')).le

end CriticalFK.P2240
#check (CriticalFK.P2240.Gap3_of : CriticalFK.P2133.Gap3)
#print axioms CriticalFK.P2240.Gap3_of
