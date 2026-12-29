import CriticalFK.P2124Place
import CriticalFK.P2126Defs
import CriticalFK.P2118Modes
import CriticalFK.P1335Final

/-! P2168: the coin of an entry which stands at one jump of a sweep. A jump down is a bridge: false. A jump up is a ring, and the coin is the
side on which the limit path jumps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal Classical ENNReal
namespace CriticalFK.P2168
open I01 S08 P564 P1153 P1192 P1693 P2124 P2126

/-- The mode shows the direction of the caller. -/
theorem mode_coin {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) : (callerMode x d).2.1.2 = callerDirection x d := by
  unfold callerMode
  split_ifs <;> rfl

theorem coin_bridge {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) {e : PeelEvent (ST1.representative x.1.1)} {s j}
    (hs : e.step = .bridge s j) : callerDirection x (detachedCaller x d e) = false := by
  have : (detachedCaller x d e).positive = false := by
    simp only [detachedCaller, hs]; split_ifs <;> rfl
  simp [callerDirection, this]

/-- **The coin of a ring is its side.** -/
theorem coin_face {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hb : x.2.2.2 = false) {t : ℕ} {q : MosaicPiece x}
    (hq : (finiteMosaicPieces x P c.key.requests m)[t]? = some q) {a u v} (hr : requestAt c t = some (.sweep a u v)) {d}
    (hd : mosaicCaller x q.request.address = some d) {n : ℕ} {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : q.events[n]? = some e) {s runs} (hs : e.step = .face s runs)
    (hp : 0 < e.child.filling.1) : callerDirection x.2.1 (detachedCaller x.2.1 d e) = decide (s = .right) := by
  obtain ⟨r1, -, r3⟩ := sweep_parts hq hr
  rw [r1] at hd
  change mosaicCaller x a = some d at hd
  rw [r3, List.getElem?_take] at he
  split_ifs at he with h4
  rw [List.getElem?_drop] at he
  obtain ⟨z, z1, z2⟩ := P2118.event_at hb hd he
  have h5 := P659.event_face_direction z1 z2 hs hp
  have h6 : callerDirection x.2.1 (detachedCaller x.2.1 d e) = physicalDirection x.2.1 e.child.outerFlag := by
    simp only [detachedCaller, hs, freshCaller, callerDirection, Bool.true_and]
  rw [h6, h5]
  cases physicalDirection x.2.1 e.child.outerFlag <;> simp

/-- The side on which a path jumps at θ. -/
def jumpSide (w : S12.SidePath) (θ : ℝ≥0) : F14.Side :=
  if sideV w .left θ - Function.leftLim (sideV w .left) θ ≠ 0 then .left else .right

/-- The time of a jump of size r. -/
def jumpTime (w : S12.SidePath) (r : ℝ) : ℝ≥0 := if h : ∃ θ, |G w θ| = r then h.choose else 0

/-- **The side of a ring** of a size close to r is the side of the only jump of size r. -/
theorem ring_side {W : ℕ → List RawMove} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {w : S12.SidePath}
    (h : Tendsto (fun j => stepWordPath (P j) (W j)) atTop (𝓝 w)) {K : ℝ≥0} (hK : ∀ᶠ j in atTop, ((W j).length : ℝ≥0) * P163.clockMesh (P j) ≤ K)
    {r : ℝ} (hr : 0 < r) (hone : ∀ θ θ', |G w θ| = r → |G w θ'| = r → θ = θ') :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ (n : ℕ) (z : RawMove), (W j)[n]? = some z → abs (|(z.2 : ℝ) / P j| - r) < η → z.1 = jumpSide w (jumpTime w r) := by
  have hfin : {θ | θ ≤ K + 1 ∧ r / 2 ≤ |G w θ|}.Finite := finite_big _ _ (half_pos hr)
  obtain ⟨δ, d0, d1⟩ := P1159.finset_gap hfin.toFinset fun θ => |G w θ| - r
  set Δ := sideV w .left (jumpTime w r) - Function.leftLim (sideV w .left) (jumpTime w r) with hΔ
  obtain ⟨μ, m0, m1⟩ : ∃ μ : ℝ, 0 < μ ∧ (Δ ≠ 0 → μ ≤ |Δ|) := by
    by_cases h : Δ = 0
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · exact ⟨|Δ|, abs_pos.2 h, fun _ => le_rfl⟩
  set η : ℝ := min (min (δ / 4) (r / 8)) (μ / 8) with hη
  have e1 : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ r / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η ≤ μ / 8 := min_le_right _ _
  have e0 : 0 < η := by positivity
  refine ⟨η, e0, ?_⟩
  filter_upwards [matching hP h hK e0] with j ⟨τ, t1, t2, t3, t4, t5⟩ n z hz hn
  have hlt := (List.getElem?_eq_some_iff.1 hz).1
  have a1 := t3 n z hz
  have a2 := (abs_abs_sub_abs_le ((z.2 : ℝ) / P j) (G w (τ n))).trans a1
  obtain ⟨b1, b2⟩ := abs_le.1 a2
  obtain ⟨b3, b4⟩ := abs_lt.1 hn
  have hsz : |G w (τ n)| = r := by
    by_contra hne
    have := d1 (τ n) (hfin.mem_toFinset.2 ⟨(t2 n hlt).2, by linarith⟩) (sub_ne_zero.2 hne)
    have h5 : abs (|G w (τ n)| - r) ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
    linarith
  have hτ : τ n = jumpTime w r := by
    have he : ∃ θ, |G w θ| = r := ⟨_, hsz⟩
    have : jumpTime w r = he.choose := dite_eq_left he
    rw [this]; exact hone _ _ hsz he.choose_spec
  obtain ⟨p1, p2, -⟩ := t5 n hlt .left
  rw [val_succ (W j) n .left hz, hτ] at p1
  rw [hτ] at p2
  obtain ⟨c1, c2⟩ := abs_le.1 p1
  obtain ⟨c3, c4⟩ := abs_le.1 p2
  rw [Int.cast_add, add_div] at c1 c2
  unfold jumpSide
  cases hs : z.1 with
  | left =>
    rw [ite_eq_left]
    intro h0
    rw [ite_eq_left hs] at c1 c2
    have h6 : |(z.2 : ℝ) / P j| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
    linarith
  | right =>
    rw [ite_eq_right]
    rw [ite_eq_right (by rw [hs]; simp), Int.cast_zero, zero_div, add_zero] at c1 c2
    intro h0
    have h5 : |Δ| ≤ 2 * η := by rw [abs_le, hΔ]; constructor <;> linarith
    linarith [m1 h0]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}
  {s : ChartScales}

/-- **The coin of an entry which stands at one jump is fixed.** -/
theorem located_coin (h : IsBlockExtraction p F L) (hc : c.Separable) (hs : Regular c s) {R : EntryRead} {sp : Spot} (hL : Located p c bound s R sp)
    (hbal : Surely p c bound s fun j z => SweepsBalanced c (p.finite j z.1) (p.scale j) z.2) : ∃ v, CoinFixed p c bound s R v := by
  have coin : ∀ {x : PalmSample} {P : ℝ} {m : MosaicMarks} {d e} {y : Option ℕ}, R x P m = (callerMode x.2.1 (detachedCaller x.2.1 d e), y) →
      readCoin R x P m = callerDirection x.2.1 (detachedCaller x.2.1 d e) := fun hR => by
    unfold readCoin; rw [hR]; exact mode_coin _ _
  by_cases hup : sp.up = true
  swap
  · refine ⟨some false, (hL.near 1 one_pos).mono ?_⟩
    rintro j w ⟨q, d, z, n, e, -, -, -, -, h5, -, h7⟩
    rw [coin h5]
    cases hst : e.step with
    | bridge s k => exact coin_bridge _ _ hst
    | face s r => rw [hst] at h7; exact absurd h7 hup
  obtain ⟨a, u, v, hi⟩ := hL.sweep
  set k := sweepRank (mosaicRequests c.key.requests) sp.piece with hk
  have hrank : IsRank c k := ⟨sp.piece, a, u, v, hi, rfl⟩
  have hsize := hL.size
  refine ⟨some (decide (jumpSide (s.2.2 k) (jumpTime (s.2.2 k) sp.size) = .right)), ?_⟩
  obtain ⟨U, hU⟩ := (𝓝 s).exists_antitone_basis
  have pos : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 1) := fun N => Nat.one_div_pos_of_nat
  have hbit : Surely p c bound s fun j z => (p.finite j z.1).2.2.2 = false := by
    have : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
    have := P551.seeds_probability
    have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
    exact surely_of_ae fun j => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae ((P1335.bit_ae h.1).mono fun ω hω => hω j))
  let B : ℕ → ℕ → Ω × MosaicMarks → Prop := fun N j z =>
    ((c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ KeyTypical c (p.scale j) (rawChartKey c (p.finite j z.1) (p.scale j) z.2) ∧
      finiteScales c (p.finite j z.1) (p.scale j) z.2 ∈ U N ∧ (N : ℝ) < p.scale j) ∧ SweepsBalanced c (p.finite j z.1) (p.scale j) z.2) ∧
      (p.finite j z.1).2.2.2 = false ∧ Hits c (p.finite j z.1) (p.scale j) z.2 (R (p.finite j z.1) (p.scale j) z.2) (1 / ((N : ℝ) + 1)) sp
  have hB : ∀ N, Surely p c bound s (B N) := fun N => ((P2123.surely_near h hc (hU.mem N) N).and hbal).and (hbit.and (hL.near _ (pos N)))
  refine surely_of_seq hB fun Q z hQ hz => ?_
  have hP : Tendsto (fun n => p.scale (Q n)) atTop atTop := h.1.1.1.comp (tendsto_atTop_mono hQ tendsto_id)
  have hlim : Tendsto (fun n => finiteScales c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2) atTop (𝓝 s) :=
    hU.tendsto fun n => (hz n).1.1.2.2.1
  have hpath : Tendsto (fun n => stepWordPath (p.scale (Q n)) (wordOf c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2 k)) atTop (𝓝 (s.2.2 k)) :=
    tendsto_pi_nhds.1 (hlim.snd_nhds.snd_nhds) k
  have hel : Tendsto (fun n => (finiteScales c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2).2.1 k) atTop (𝓝 (s.2.1 k)) :=
    tendsto_pi_nhds.1 (hlim.snd_nhds.fst_nhds) k
  have hlen : ∀ᶠ n in atTop, ((wordOf c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2 k).length : ℝ≥0) * P163.clockMesh (p.scale (Q n)) ≤
      Real.toNNReal (s.2.1 k + 1) := by
    filter_upwards [hel.eventually_lt_const (lt_add_one _), hP.eventually_gt_atTop 1] with n h1 h2
    obtain ⟨q, d, y, q1, q2, -, -, -, q3, q4, -⟩ := entry_data (hz n).1.1.1 hi
    have hlt : sweepRank (mosaicRequests c.key.requests) sp.piece < c.key.schema.sweeps := P1693.sweepRank_lt hi rfl
    have h3 : (finiteScales c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2).2.1 k = ((q.last - q.first : ℕ) : ℝ) / F05.peelingTime (p.scale (Q n)) := by
      simp only [finiteScales, dite_eq_left hlt, chartCoordinates, mosaicCoordinates, q2, hk, Option.map_some, Option.getD_some]
    have hc := P163.clock_pos h2
    have hm : (P163.clockMesh (p.scale (Q n)) : ℝ) = 1 / F05.peelingTime (p.scale (Q n)) := Real.coe_toNNReal _ (by positivity)
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hm, q3, List.length_map, List.length_map, mul_one_div]
    refine le_trans ?_ ((h3 ▸ h1.le).trans (Real.le_coe_toNNReal _))
    gcongr
  obtain ⟨η, n0, hη⟩ := ring_side hP hpath hlen hsize fun θ θ' e1 e2 =>
    (hs.apart k k θ θ' hrank hrank (fun h0 => by rw [h0, abs_zero] at e1; exact hsize.ne e1) (e1.trans e2.symm)).2
  have hsmall : ∀ᶠ n in atTop, (p.scale (Q n) ^ (3/4 : ℝ) + 2) / p.scale (Q n) < η / 2 := by
    have h1 : Tendsto (fun P : ℝ => P ^ (3/4 : ℝ) / P + 2 / P) atTop (𝓝 (0 + 0)) := by
      refine Tendsto.add ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      refine ((tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with P hP
      rw [eq_div_iff hP.ne', ← Real.rpow_add_one hP.ne']; norm_num
    rw [add_zero] at h1
    filter_upwards [(h1.comp hP).eventually_lt_const (half_pos n0)] with n hn
    rw [add_div]; exact hn
  have hδ : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < min (η / 2) sp.size :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (lt_min (half_pos n0) hsize)
  obtain ⟨n, f1, f2, f3, f4⟩ := (hη.and (hsmall.and (hδ.and (hP.eventually_gt_atTop 1)))).exists
  refine ⟨n, ?_⟩
  obtain ⟨⟨⟨z1, -, -, -⟩, z2⟩, z3, q, d, y, i, e, h1, h2, h3, h4, h5, h6, h7⟩ := hz n
  have hP0 : 0 < p.scale (Q n) := by linarith
  rw [coin h5]
  cases hst : e.step with
  | bridge s k => rw [hst] at h7; exact absurd (hup.symm.trans h7.1) (by simp)
  | face σ runs =>
    obtain ⟨g1, g2⟩ := abs_lt.1 (h6.trans f3)
    have hchild : 0 < e.child.filling.1 := by
      have : 0 < (e.child.filling.1 : ℝ) / p.scale (Q n) := by linarith [min_le_right (η / 2) sp.size]
      have := (div_pos_iff_of_pos_right hP0).1 this
      exact_mod_cast this
    rw [coin_face z3 h1 hi h2 h4 hst hchild]
    obtain ⟨q', d', y', q1, q2, -, -, -, q6, -, -, q8⟩ := entry_data z1 hi
    obtain rfl := Option.some.inj (h1.symm.trans q1)
    have hmem := List.mem_of_getElem? h4
    have hreq : q.request.isSweep = true := by rw [(sweep_parts h1 hi).1]; rfl
    have y1 := size_close (q8 e hmem).1 (q8 e hmem).2 (fun s runs h => z2 q (List.mem_of_getElem? h1) hreq e hmem s runs h) (by positivity)
    have y2 : abs ((e.child.filling.1 : ℝ) / p.scale (Q n) - |((forgetStep e.step).2 : ℝ) / p.scale (Q n)|) ≤
        (p.scale (Q n) ^ (3/4 : ℝ) + 2) / p.scale (Q n) := by
      rw [abs_div ((forgetStep e.step).2 : ℝ), abs_of_pos hP0, ← sub_div, abs_div, abs_of_pos hP0]; exact div_le_div_of_nonneg_right y1 hP0.le
    obtain ⟨y3, y4⟩ := abs_le.1 y2
    have h8 := f1 i (forgetStep e.step) (by rw [q6, List.getElem?_map, List.getElem?_map, h4]; rfl) (by
      rw [abs_lt]; constructor <;> linarith [min_le_left (η / 2) sp.size])
    have h9 : (forgetStep e.step).1 = σ := by rw [hst]; rfl
    rw [← h8, h9]; rfl

end CriticalFK.P2168
#print axioms CriticalFK.P2168.located_coin
