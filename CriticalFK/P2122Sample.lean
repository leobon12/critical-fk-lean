import CriticalFK.P2122Fair
import CriticalFK.P1879Stop

/-! P2122: at almost every sample the slots near a marked slot have one fate in each moving piece, from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2122
open I01 S08 P965 P1192 P1879 P1691 S48

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- **Every label which is not the target goes on a detached disk** together with the slots near it. -/
theorem twin_ev (H : Calm p ω) (s : Bool) (a : List ℕ) (k : ℕ) (hk : ∃! K, Goes (lim p ω s) (a ++ [K]) ∧ Here (lim p ω s) (a ++ [K]) k) :
    ∃ r : ℕ, ∀ᶠ j in atTop, ∀ d v, finiteCaller (p.finite j ω) (sideAddress s a) = some d → d.targetAt (p.finite j ω).2.1 k = some v →
      v ∈ d.originalRim ∧ p.scale j / ((r : ℝ) + 1) ≤ d.originalRim.idxOf v ∧ (d.originalRim.idxOf v : ℝ) + p.scale j / ((r : ℝ) + 1) ≤ d.originalRim.length ∧
      ∃ (q : ℕ) (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)), (callerTrace (p.finite j ω).2.1 d)[q]? = some e ∧ ∀ u ∈ d.originalRim,
        |(d.originalRim.idxOf u : ℝ) - d.originalRim.idxOf v| ≤ p.scale j / ((r : ℝ) + 1) → u ∈ e.child.boundary := by
  have T := H.typ
  obtain ⟨K, ⟨hG, hH⟩, -⟩ := hk
  obtain ⟨b, hb⟩ := exists_born H s a
  obtain ⟨r₁, h1⟩ := P2123.node_far H (sideAddress s b) k
  obtain ⟨r₂, h2⟩ := node_apart H (sideAddress s (a ++ [K])) k
  obtain ⟨v₀, hv₀, -⟩ := P964.present T.conv.good (sideAddress s a)
  obtain ⟨I, τ, -, -, h3⟩ := P1483.kid_step T.base (full_of T) hv₀ K
  rw [show P873.child (sideAddress s a) K = sideAddress s (a ++ [K]) from childAddress_side s _ K] at h3
  refine ⟨max r₁ r₂, ?_⟩
  filter_upwards [h1, h2, h3, here_ev T s (a ++ [K]) k, fresh_ev T s (a ++ [K]), kin_ev T hb, T.base.scale.eventually_gt_atTop 0, here_ev T s a k]
    with j h1 h2 ⟨e, d', e1, e2, e3⟩ h4 h5 ⟨c, g, g1, g2, g3⟩ h0 h6 d v hd hv
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans e2)
  obtain rfl : d = c := Option.some.inj (hd.symm.trans g1)
  have w1 := scale_le h0.le (le_max_left r₁ r₂)
  have w2 := scale_le h0.le (le_max_right r₁ r₂)
  have hvr : v ∈ d.originalRim := by
    obtain ⟨u, u1, u2, -⟩ := h6 d hd
    obtain rfl : v = u := Option.some.inj (hv.symm.trans u1)
    exact u2
  -- the birth rim
  obtain ⟨⟨t, t1, -, t2, -⟩, -⟩ := h1 g g2
  rw [← same_target g3.key g3.rim] at t1
  obtain rfl : v = t := Option.some.inj (hv.symm.trans t1)
  obtain ⟨t3, t4⟩ := t2 g3.fresh
  rw [← g3.rim] at t3 t4
  refine ⟨hvr, w1.trans t3, by linarith, I j, e, by simpa [requestTrace, hd] using e1, fun u hu huv => ?_⟩
  -- the detached disk
  have hf := (h5 _ e3).2 hG
  obtain ⟨u', q1, q2, q3⟩ := h4 _ e3
  have hh := h2 _ e3 hf u' q1
  rcases P957.detached_shape (p.finite j ω).2.1 d e with ⟨pos, h⟩ | ⟨-, h⟩
  · rw [h] at hf; cases hf
  · rw [h] at q1 q3 hh
    have q1' : d.targetAt (p.finite j ω).2.1 k = some u' := q1
    obtain rfl : v = u' := Option.some.inj (hv.symm.trans q1')
    exact (hh u hu (huv.trans w2)).2.2 (q3.2 hH)

/-- **One fate** near each label of each moving piece. -/
theorem fair_ev (H : Calm p ω) (S : P1644.Set3 p ω m) {c : FiniteChartCode} (hx : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    {t : ℕ} (ht : Moves c t) (k : ℕ) : ∃ n : ℕ, ∀ᶠ j in atTop, Fair c t k (p.scale j / ((n : ℝ) + 1)) (p.finite j ω) (p.scale j) m := by
  have T := H.typ
  obtain ⟨r, hr, hm⟩ := ht
  -- the caller, and its steps
  have hq : ∀ {x P}, c.Realized x P m → ∃ q, (finiteMosaicPieces x P c.key.requests m)[t]? = some q ∧ q.request = r := fun {x P} h => by
    have hg := P1192.pieces_get c x P m t
    rw [hr] at hg
    exact Option.map_eq_some_iff.1 hg
  have hcal : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) r.address = some d := hx.mono fun j h => by
    obtain ⟨q, q1, q2⟩ := hq h
    obtain ⟨d, _, _, -, -, h1, -⟩ := piece_steps h hr hm q1 q2
    exact ⟨d, h1⟩
  obtain ⟨A, v₀, hv₀, hA⟩ := P1374.follow T.base r.address hcal
  obtain ⟨s, a, rfl⟩ := exists_side A
  obtain ⟨i₀, i1, i2, -, i4⟩ := (H.neat s).labels.target a
  by_cases hk : Here (lim p ω s) a k
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [hx, hA, here_ev T s a k] with j e1 e2 e3 r' q y y' d v h1 h2 h3 h4 h5 h6 h7
    cases hr.symm.trans h1
    obtain ⟨q', q1, q2⟩ := hq e1
    cases h2.symm.trans q1
    obtain ⟨d', z, z', b1, b2, b3, b4, b5, b6, b7⟩ := piece_steps e1 hr hm h2 q2
    cases b1.symm.trans h3
    obtain ⟨u, u1, u2, u3⟩ := e3 d (e2 ▸ h5)
    cases u1.symm.trans h6
    obtain ⟨α, hα, hαu⟩ := dart_of (mem_pointed.1 h7)
    exact absurd (u3.1 (rim_slot h5 le_rfl b6 b6 u2 hα hαu).2) hk
  by_cases hki : k = i₀
  · -- the target
    subst hki
    obtain ⟨τ, τ', c1, c2, c3⟩ := piece_cuts hr hm
    have hV : ∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m, q.Valid (p.scale j) (mosaicRequests c.key.requests) m :=
      hx.mono fun j h => h.1.2.1
    obtain ⟨f, x, C, e⟩ := P1644.cut_all S hv₀ hA hcal hV c1
    obtain ⟨f', y, C', e'⟩ := P1644.cut_all S hv₀ hA hcal hV c2
    have hle : ∀ᶠ j in atTop, f j ≤ f' j := by
      filter_upwards [hx, e, e'] with j h1 h2 h3
      obtain ⟨q, q1, q2⟩ := hq h1
      obtain ⟨_, _, _, -, -, -, b, -⟩ := piece_steps h1 hr hm q1 q2
      obtain ⟨p1, p2⟩ := c3 _ _ _ h1 q q1
      rw [p1, p2, h2.1, h3.1] at b
      exact b.le
    have W : P1644.Win p ω (sideAddress s a) v₀ f f' x y := ⟨C, C', hle⟩
    have g := S.ready.base
    obtain ⟨m0, m1, m2⟩ := P1644.mn_limit g hv₀ (S.fine _ _ hv₀) W 0
    obtain ⟨m0', m1', m2'⟩ := P1644.mn_limit g hv₀ (S.fine _ _ hv₀) W 1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min m1 m1')
    refine ⟨n, ?_⟩
    filter_upwards [hx, hA, target_ev T i1 i2, e, e', m2.eventually_const_lt (hn.trans_le (min_le_left _ _)), m2'.eventually_const_lt (hn.trans_le (min_le_right _ _)),
      T.base.scale.eventually_gt_atTop 0] with j e1 e2 e3 e4 e5 e6 e7 e8 r' q z z' d v h1 h2 h3 h4 h5 h6 h7
    left
    cases hr.symm.trans h1
    obtain ⟨q', q1, q2⟩ := hq e1
    cases h2.symm.trans q1
    obtain ⟨d', z₁, z₁', b1, b2, b3, b4, b5, b6, b7⟩ := piece_steps e1 hr hm h2 q2
    cases b1.symm.trans h3
    cases b2.symm.trans h4
    obtain ⟨p1, p2⟩ := c3 _ _ _ e1 q h2
    refine safe_target h5 b4 b5 b6 b7 ((e3 d (e2 ▸ h5)).trans h6) fun σ => ?_
    rw [p1, p2, e4.1, e5.1, P1644.low_mn h5 e2 e5.2]
    rw [lt_div_iff₀ e8] at e6 e7
    rw [show p.scale j / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) * p.scale j by ring]
    cases σ
    · exact e6.le
    · exact e7.le
  · obtain ⟨n, hn⟩ := twin_ev H s a k (i4 k hki hk)
    refine ⟨n, ?_⟩
    filter_upwards [hx, hA, hn, T.base.scale.eventually_gt_atTop 0] with j e1 e2 e3 e4 r' q z z' d v h1 h2 h3 h4 h5 h6 h7
    right
    cases hr.symm.trans h1
    obtain ⟨q', q1, q2⟩ := hq e1
    cases h2.symm.trans q1
    obtain ⟨d', z₁, z₁', b1, b2, b3, b4, b5, b6, b7⟩ := piece_steps e1 hr hm h2 q2
    cases b1.symm.trans h3
    cases b2.symm.trans h4
    obtain ⟨g1, g2, g3, i, ev, g4, g5⟩ := e3 d v (e2 ▸ h5) h6
    exact twin_child h5 b6 b7 (q := i) (e := ev) (by simpa [mosaicTrace, h5] using g4) (by positivity) g1 h7 g2 g3 g5

/-- **Almost every sample.** -/
theorem fair_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound, ∀ t, Moves c t → ∀ k, ∃ n : ℕ, ∀ᶠ j in atTop,
      Fair c t k (p.scale j / ((n : ℝ) + 1)) (p.finite j z.1) (p.scale j) z.2 := by
  have hcalm : ∀ᵐ ω ∂p.law, (∀ s, Neat (lim p ω s)) ∧ P1291.Upright p ω :=
    (neat_ae h1 h3 hp).and ((P1291.limit_nodes h1 h3 hp).mono fun _ h => h.1)
  have sM : SFinite mosaicMarkLaw := by
    have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hcalm),
    ae_restrict_of_ae (P1644.set3_ae h1 h3 (.inl hp.1) hp.2)] with z g ⟨hN, hU⟩ S t ht k
  exact fair_ev ⟨g.typ, hN, hU, g.good⟩ S g.real ht k

end CriticalFK.P2122
