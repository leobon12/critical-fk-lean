import CriticalFK.P2122Sample
import CriticalFK.P2122Converge
import CriticalFK.P2123Tie

/-! P2122: for almost all limit scales no marked label tends to an end of the survivors of a moving piece. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2122
open I01 S08 P564 P965 P1192 F14
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

/-- What `Fair` reads from the list of the pieces, for the slot v and the rim R. -/
def FairIn (t : ℕ) (δ : ℝ) (v : ℕ) (R : List ℕ) (x : PalmSample) (l : List (MosaicPiece x)) : Prop :=
  ∀ q y y', l[t]? = some q → q.before = some y → q.after = some y' → v ∈ pointed y →
    Safe δ (pointed y) (pointed y') v ∨ Twin δ R (pointed y) (pointed y') v

theorem fairIn_measurable (c : FiniteChartCode) (P : ℝ) (t : ℕ) (δ : ℝ) (v : ℕ) (R : List ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => FairIn t δ v R z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine P1302.pieces_reader c P (fun x l => FairIn t δ v R x l) fun M f u w l => ?_
  refine propext ⟨fun h q y y' h1 h2 h3 h4 => ?_, fun h q y y' h1 h2 h3 h4 => ?_⟩
  · exact h (P564.conv u w q) y y' (by rw [List.getElem?_map, h1]; rfl) h2 h3 h4
  · rw [List.getElem?_map] at h1
    obtain ⟨q', q1, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact h q' y y' q1 h2 h3 h4

theorem fair_iff {c : FiniteChartCode} {t : ℕ} {r} (hr : requestAt c t = some r) (k : ℕ) (δ : ℝ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Fair c t k δ x P m ↔ ∀ v R, (mosaicCaller x r.address).bind (·.targetAt x.2.1 k) = some v → ((mosaicCaller x r.address).map (·.originalRim)) = some R →
      FairIn t δ v R x (finiteMosaicPieces x P c.key.requests m) := by
  constructor
  · intro h v R h1 h2 q y y' h3 h4 h5 h6
    obtain ⟨d, hd, h7⟩ := Option.bind_eq_some_iff.1 h1
    rw [hd] at h2
    obtain rfl : d.originalRim = R := Option.some.inj h2
    exact h r q y y' d v hr h3 h4 h5 hd h7 h6
  · intro h r' q y y' d v h1 h2 h3 h4 h5 h6 h7
    cases hr.symm.trans h1
    exact h v d.originalRim (by rw [h5]; exact h6) (by rw [h5]; rfl) q y y' h2 h3 h4 h7

theorem fair_measurable (c : FiniteChartCode) (P : ℝ) (t k : ℕ) (δ : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Fair c t k δ z.1 P z.2 := by
  cases hr : requestAt c t with
  | none =>
    have : (fun z : PalmSample × MosaicMarks => Fair c t k δ z.1 P z.2) = fun _ => True := by
      funext z; exact propext ⟨fun _ => trivial, fun _ r _ _ _ _ _ h => by rw [hr] at h; cases h⟩
    rw [this]; exact measurable_const
  | some r =>
    simp only [fair_iff hr]
    refine .forall fun v => .forall fun R => ?_
    have m1 : Measurable fun x : PalmSample => (mosaicCaller x r.address).bind (·.targetAt x.2.1 k) = some v :=
      measurableSet_setOfPred.1 ((P2123.target_measurable r.address k) (measurableSet_singleton (some v)))
    have m2 : Measurable fun x : PalmSample => (mosaicCaller x r.address).map (·.originalRim) = some R :=
      P1302.caller_reader r.address fun _ M _ o => o.map (·.originalRim) = some R
    exact (m1.comp measurable_fst).imp ((m2.comp measurable_fst).imp (fairIn_measurable c P t δ v R))

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}

/-- The good samples. -/
def Even (p : PrimaryData Ω) (c : FiniteChartCode) (r j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | ∀ t < (P865.reqs c).length, Moves c t → ∀ o ∈ c.key.marks, ∀ k, o.2 = k + 1 → Fair c t k (|p.scale j| / ((r : ℝ) + 1)) (p.finite j z.1) (p.scale j) z.2}

theorem even_measurable (hp : ∀ j, Measurable (p.finite j)) (r j : ℕ) : MeasurableSet (Even p c r j) := by
  have hf : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1, z.2) := ((hp j).comp measurable_fst).prodMk measurable_snd
  refine measurableSet_setOfPred.2 (.forall fun t => measurable_const.imp (measurable_const.imp (.forall fun o => measurable_const.imp (.forall fun k => measurable_const.imp ?_))))
  exact (fair_measurable c (p.scale j) t k _).comp hf

theorem even_mono (r r' j : ℕ) (h : r ≤ r') : Even p c r j ⊆ Even p c r' j := fun _ hz t h1 h2 o h3 k h4 =>
  (hz t h1 h2 o h3 k h4).mono (P1879.scale_le (abs_nonneg _) h)

theorem even_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ z ∂limitChartMeasure p c bound, ∃ r, ∀ᶠ j in atTop, z ∈ Even p c r j := by
  have hP : Tendsto p.scale atTop atTop := hp.1.1
  filter_upwards [fair_ae h1 h3 hp c bound] with z hz
  obtain ⟨r, hr⟩ := P1879.common (ι := Fin (P865.reqs c).length × {o // o ∈ c.key.marks})
    (Q := fun i n j => Moves c i.1 → ∀ k, i.2.1.2 = k + 1 → Fair c i.1 k (p.scale j / ((n : ℝ) + 1)) (p.finite j z.1) (p.scale j) z.2)
    (fun i n n' j h0 h1 h2 h3 k h4 => (h2 h3 k h4).mono (P1879.scale_le h0.le h1)) hP fun ⟨t, o⟩ => by
      by_cases ht : Moves c t
      · obtain ⟨n, hn⟩ := hz t ht (o.1.2 - 1)
        exact ⟨n, hn.mono fun j hj _ k hk => by rw [hk] at hj; exact hj⟩
      · exact ⟨0, .of_forall fun j h => absurd h ht⟩
  refine ⟨r, ?_⟩
  filter_upwards [hr, hP.eventually_gt_atTop 0] with j h1 h2 t ht hm o ho k hk
  rw [abs_of_pos h2]
  exact h1 (⟨t, ht⟩, ⟨o, ho⟩) hm k hk

/-- **No marked label tends to an end of the survivors.** -/
theorem apart_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), (∃ κ, AlongKeys p c bound s κ) →
      ∀ t, Moves c t → PointConverges p c bound s (beforePoint c t) → Apart p c bound s t := by
  have hm : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  filter_upwards [P2123.tie h hc (even_measurable hm) even_mono (even_ae (c := c) (bound := bound) h1 h3 h.1)] with s hs hκ t ht ⟨g, _, _, hg⟩ σ
  obtain ⟨r, hr⟩ := hs hκ
  refine ⟨1 / (2 * ((r : ℝ) + 1)), by positivity, fun hA => ?_⟩
  obtain ⟨j, ⟨z, hz1, hz2, ⟨⟨v, hv, -, -, -, hpool, lo, n, st, a1, a2, a3, a4, -⟩, k, b, hk, hgap⟩⟩, hj⟩ :=
    ((hr _ ((hg 1 one_pos).and hA)).and_eventually (h.1.1.1.eventually_ge_atTop (10 * ((r : ℝ) + 1)))).exists
  have hx : c.Realized (p.finite j z.1) (p.scale j) z.2 := hz1.2
  have hP : 0 < p.scale j := lt_of_lt_of_le (by positivity) hj
  obtain ⟨d, B, B', T, W⟩ := piece_window hx ht
  cases W.before.symm.trans hv
  have A : ArcAt (p.finite j z.1) g.pool d B lo n st := ⟨hpool, a1, a2, a3, a4⟩
  obtain ⟨u, hu, hm⟩ := ht
  have hlen : t < (P865.reqs c).length := (List.getElem?_eq_some_iff.1 (show (P865.reqs c)[t]? = some u from hu)).1
  have hfair := hz2 t hlen ⟨u, hu, hm⟩ _ hk k rfl
  rw [abs_of_pos hP] at hfair
  -- the piece
  have hgt := P1192.pieces_get c (p.finite j z.1) (p.scale j) z.2 t
  rw [hu] at hgt
  obtain ⟨q, q1, q2⟩ := Option.map_eq_some_iff.1 hgt
  obtain ⟨d', y, y', b1, b2, b3, -, -, b6, -⟩ := piece_steps hx hu hm q1 q2
  have e1 : d' = d ∧ pointed y = B := by
    have := W.before
    simp only [beforePoint, q1, Option.bind_eq_bind, Option.bind_some, b1, q2, b3] at this
    exact Prod.mk.inj (Option.some.inj this)
  have e2 : pointed y' = B' := by
    have := W.after
    simp only [afterPoint, q1, Option.bind_eq_bind, Option.bind_some, b2, q2, b3] at this
    exact (Prod.mk.inj (Option.some.inj this)).2
  obtain ⟨rfl, rfl⟩ := e1
  subst e2
  have hδ : 10 ≤ p.scale j / ((r : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; exact hj
  have hsmall : 1 / (2 * ((r : ℝ) + 1)) ≤ min 1 (p.scale j / ((r : ℝ) + 1) / 2 / p.scale j) := by
    have : p.scale j / ((r : ℝ) + 1) / 2 / p.scale j = 1 / (2 * ((r : ℝ) + 1)) := by field_simp
    rw [this]
    refine le_min ?_ le_rfl
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  cases hv' : d'.targetAt (p.finite j z.1).2.1 k with
  | none =>
    have : gapAt c t k σ (p.finite j z.1) (p.scale j) z.2 = 1 := by simp [gapAt, spotAt, W.before, hv']
    rw [this] at hgap
    exact absurd (hsmall.trans (min_le_left _ _)) (not_le.2 hgap)
  | some w =>
    have := gap_large W (P964.clear_mosaic _ b3) A hv' hδ hP (fun hw => hfair u q y y' d' w hu q1 b1 b2 b3 hv' hw)
      (fun a ha hab => by
        obtain ⟨α, hα, hαu⟩ := dart_of (mem_pointed.1 hab)
        exact (rim_slot b3 le_rfl b6 b6 ha hα hαu).2) σ
    exact absurd (hsmall.trans this) (not_le.2 hgap)

end

end CriticalFK.P2122
