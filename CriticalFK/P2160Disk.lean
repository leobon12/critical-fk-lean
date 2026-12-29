import CriticalFK.P2037Stay
import CriticalFK.P472Trunk
import CriticalFK.P2038Curve
import CriticalFK.P222Prefix
import IGBlueprint.Lib.N4_5B

/-! P2160, part 1 (deterministic): **two branches of one disk which pass through one point are there at the same time, not later than their separation** (`once_disk`).
After the separation both trunks are in the closures of two disjoint components, so a common arc would lie on the circle or on the trace up to the separation, that is on the real line or on
countably many loops; but the times at which a trunk is there are closed sets without inner points (`no_arc`, Baire). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2160
open S05 (rawCut quantumClock completeAt duration MarkedD Geometry PinchDisk bornRegion birthTime targetComponent rationalPoint parentTrace)
open P472 (Smp)
open P2037 (Fan Cut Split gm)
open S10 (MarkSample heightGap)
open P1862 (br)

/-! ### One branch -/
section one
variable {h : HField} {d : MarkedD} {g : Geometry}

/-- **No arc of the trunk lies on the circle and the earlier trace.** -/
theorem no_arc (S : Smp h d g) {T s : ℝ≥0} (hTs : T < s) (hs : (s : ℝ≥0∞) < duration 2 d g)
    (H : ∀ v ∈ Ioo T s, ‖parentTrace d g (completeAt 2 d g v)‖ = 1 ∨
      parentTrace d g (completeAt 2 d g v) ∈ parentTrace d g '' Icc 0 (completeAt 2 d g T)) : False := by
  have hT : (T : ℝ≥0∞) < duration 2 d g := lt_trans (by exact_mod_cast hTs) hs
  set u₀ := g.clock (completeAt 2 d g T) with hu₀
  set u₁ := g.clock (completeAt 2 d g s) with hu₁
  have h01 : u₀ < u₁ := S.th_strict hT hs hTs
  let F : Option ℕ → Set ℝ≥0 := fun o => match o with
    | none => {u | (S44.trunkAt h u).im = 0}
    | some n => if S10.CellIndex dWin (S44.loopLayer h) n then {u | S44.trunkAt h u ∈ S44.ring h n} else ∅
  have hF : ∀ o, IsNowhereDense (F o) := by
    rintro (_ | n)
    · have hc : IsClosed {u | (S44.trunkAt h u).im = 0} := isClosed_eq (Complex.continuous_im.comp S.crit.t_cont) continuous_const
      exact hc.isNowhereDense_iff.2 S.crit.t_real
    · show IsNowhereDense (if _ then _ else _)
      split_ifs with hn
      · have hc : IsClosed {u | S44.trunkAt h u ∈ S44.ring h n} := isClosed_frontier.preimage S.crit.t_cont
        exact hc.isNowhereDense_iff.2 (S.crit.thin n hn)
      · exact isNowhereDense_empty
  have hsub : Ioo u₀ u₁ ⊆ ⋃ o, F o := by
    rintro u ⟨hu0, hu1⟩
    obtain ⟨v, hv, rfl⟩ := S.th_onto u
    have hv1 : v ∈ Ioo T s := ⟨(S.th_strict.lt_iff_lt hT hv).1 hu0, (S.th_strict.lt_iff_lt hv hs).1 hu1⟩
    have k := H v hv1
    rw [S.trunk_at hv] at k
    rcases k with k | ⟨r, hr, k⟩
    · refine mem_iUnion.2 ⟨none, ?_⟩
      by_contra h0
      have := (P114.ma_bij S.marks).mapsTo (lt_of_le_of_ne (S.crit.t_half _) (Ne.symm h0))
      rw [mem_ball_zero_iff, k] at this
      exact lt_irrefl _ this
    · rw [P114.ma_trace S.marks S.crit.gen.tame] at k
      have k := P114.ma_inj S.marks (S.crit.tour.full.2 r) (S.crit.t_half _) k
      by_cases ht : S44.InTour g r
      · obtain ⟨j, a, b, e, i⟩ := ht
        obtain ⟨n, hn, T'⟩ := S.crit.tour.tours j a b e
        refine mem_iUnion.2 ⟨some n, ?_⟩
        show g.clock (completeAt 2 d g v) ∈ (if S10.CellIndex dWin (S44.loopLayer h) n then {u | S44.trunkAt h u ∈ S44.ring h n} else ∅)
        rw [ite_eq_left hn.1]
        show S44.trunkAt h (g.clock (completeAt 2 d g v)) ∈ S44.ring h n
        rw [← k, ← T'.onto]
        exact mem_image_of_mem _ (Ioo_subset_Icc_self i)
      · rw [(S.crit.tour.off r ht).1, S.crit.tour.trunk] at k
        have := S.crit.t_inj k
        exact absurd (S.crit.tour.clock.2.1 hr.2) (not_le.2 (this ▸ hu0))
  have hm : IsMeagre (Ioo u₀ u₁) := (isMeagre_iUnion fun o => (hF o).isMeagre).mono hsub
  exact not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.2 h01) hm

theorem parent_same {g' : Geometry} (e : P114.Same g g') : parentTrace d g = parentTrace d g' := by
  funext s; unfold S05.parentTrace; rw [e.full]
theorem complete_same {g' : Geometry} (e : P114.Same g g') : completeAt 2 d g = completeAt 2 d g' := by
  funext s; unfold S05.completeAt; rw [P2037.same_clock e]
theorem duration_same {g' : Geometry} (e : P114.Same g g') : duration 2 d g = duration 2 d g' := by
  unfold S05.duration; rw [P2037.same_clock e]
end one

/-! ### Two branches -/
variable {m : MarkSample} {c : ℝ} {J : Fld dWin}

/-- The clock of the other branch at the separation. -/
theorem clock_other (F : Fan m c J) {i k n : ℕ} {x : PinchDisk S05.D} {t T : ℝ≥0} (C : Cut m c J i k n x t T) :
    quantumClock 2 (P1904.mark k m) (gm m c J k) t ≤ T := by
  obtain ⟨φ, hc, hm, h0, ht, hp⟩ := C.same
  obtain ⟨hcut, -, -⟩ := P100.raw_iff.1 C.raw
  have key : ∀ r < x.time, quantumClock 2 (P1904.mark k m) (gm m c J k) (φ r) ≤ T := by
    intro r hrs
    have hc' := hc.mono (Icc_subset_Icc_right hrs.le)
    have hm' := hm.mono (Icc_subset_Icc_right hrs.le)
    have htr : ∀ v ≤ r, parentTrace (P1904.mark k m) (gm m c J k) (φ v) = parentTrace (P1904.mark i m) (gm m c J i) v := fun v hv => (hp v (hv.trans hrs.le)).1
    have hcol : S05.targetCollar (targetComponent (P1904.mark i m) (gm m c J i) r) (P1904.mark k m).2 := by
      refine P982.collar_of_closure (F.marks i) (F.fair i).1 hcut.sub
        (P149.bornRegion_before hcut.2.2.1 (by rw [← P2037.time_eq C.raw]; exact hrs)) C.near (F.marks k).2.1 ?_
      rintro ⟨v, hv, hve⟩
      exact P112.trace_ne (F.marks k) (F.fair k).1 (φ v) ((htr v hv.2).trans hve)
    have P : P474.ClockPrefix (P1904.mark i m) (P1904.mark k m) (gm m c J i) (gm m c J k) r φ :=
      ⟨F.marks i, F.marks k, (F.fair i).1, (F.fair k).1, F.ends i, F.ends k, rfl, hc', hm', h0, htr,
        fun v hv => P474.targets_prefix (F.marks i) (F.fair i).1 (F.marks k) (F.fair k).1 hc' hm' h0 htr hcol hv, fun v hv => (hp v (hv.trans hrs.le)).2⟩
    rw [← P.quantumClock 2, F.time_coe C]
    exact (F.sol i).fine.mono hrs.le
  have hx : 0 < x.time := pos_iff_ne_zero.2 fun e => by
    have h1 := F.time_coe C
    rw [e, P114.clock_zero] at h1
    exact (F.cut_pos C).1.ne' (by exact_mod_cast h1)
  have : (𝓝[<] x.time).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  have hl : Tendsto (fun r => quantumClock 2 (P1904.mark k m) (gm m c J k) (φ r)) (𝓝[<] x.time) (𝓝 (quantumClock 2 (P1904.mark k m) (gm m c J k) (φ x.time))) := by
    refine ((F.sol k).cont.tendsto _).comp (((hc x.time ⟨zero_le, le_rfl⟩).mono_left ?_))
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  rw [ht] at hl
  exact le_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with r hr using key r hr)

/-- After the separation a common point is on the circle or on the trace up to the separation. -/
theorem common_old (F : Fan m c J) {i k n : ℕ} {x : PinchDisk S05.D} {t T : ℝ≥0} (C : Cut m c J i k n x t T) {v v' : ℝ≥0}
    (hv : (v : ℝ≥0∞) < duration 2 (P1904.mark i m) (gm m c J i)) (hv' : (v' : ℝ≥0∞) < duration 2 (P1904.mark k m) (gm m c J k)) (h1 : T ≤ v) (h2 : T ≤ v')
    (e : parentTrace (P1904.mark i m) (gm m c J i) (completeAt 2 (P1904.mark i m) (gm m c J i) v) =
      parentTrace (P1904.mark k m) (gm m c J k) (completeAt 2 (P1904.mark k m) (gm m c J k) v')) :
    ‖parentTrace (P1904.mark i m) (gm m c J i) (completeAt 2 (P1904.mark i m) (gm m c J i) v)‖ = 1 ∨
      parentTrace (P1904.mark i m) (gm m c J i) (completeAt 2 (P1904.mark i m) (gm m c J i) v) ∈ parentTrace (P1904.mark i m) (gm m c J i) '' Icc 0 x.time := by
  set p := parentTrace (P1904.mark i m) (gm m c J i) (completeAt 2 (P1904.mark i m) (gm m c J i) v) with hp
  -- p is near what is left for i
  have a1 : p ∈ closure (targetComponent (P1904.mark i m) (gm m c J i) x.time) :=
    P2037.trunk_after (F.sol i) (by rw [← F.time_coe C]; exact_mod_cast h1) hv
  -- and near what is left for k, which is the disk n
  have hclock := clock_other F C
  have a2 : p ∈ closure (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n)) := by
    rw [C.region, e]
    exact P2037.trunk_after (F.sol k) (hclock.trans (by exact_mod_cast h2)) hv'
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hpD : p ∈ IGBlueprint.D := mem_ball_zero_iff.2 (lt_of_le_of_ne (P100.trace_le (F.fair i) (F.marks i) _) c1)
  have hO : IsOpen (IGBlueprint.D ∩ (parentTrace (P1904.mark i m) (gm m c J i) '' Icc 0 x.time)ᶜ) :=
    Metric.isOpen_ball.inter (P104.trace_closed (F.fair i).1 _).isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO p ⟨hpD, c2⟩
  obtain ⟨-, m1, -, m2, -⟩ := P149.rawCut_component_data C.raw
  have hdis := P149.bornRegion_off_target m1 m2
  have hcomp := P149.bornRegion_component m1
  rw [← P2037.time_eq C.raw] at hdis hcomp
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 a1 ε hε
  obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 a2 ε hε
  have hball := P104.comp_sub hcomp (convex_ball p ε).isPreconnected (fun w hw => ⟨(hb hw).1, (hb hw).2⟩) ⟨z, by rwa [Metric.mem_ball, dist_comm], hz⟩
  exact disjoint_left.1 hdis (hball (by rwa [Metric.mem_ball, dist_comm])) hy

/-! ### Common points of two lines -/

/-- The line as the trunk with another time. -/
theorem line_times {b : S07.CriticalBranch} {p : Curve} (h : P2038.Straight b p) : p.Simple ∧ ∃ θ : unitInterval → ℝ≥0, StrictMono θ ∧
    (∀ u, θ u ≤ b.exploration.lifetime.toNNReal) ∧ (∀ v ≤ b.exploration.lifetime.toNNReal, ∃ u, θ u = v) ∧
    ∀ u : unitInterval, p.run u = pt (S07.completedTrunk b (θ u)) := by
  have hL : 0 < b.exploration.lifetime.toNNReal := ENNReal.toNNReal_pos h.born.ne' h.dies.ne
  have hi := P476.trunkRaw_inj h.trunk h.born h.dies
  refine ⟨by rw [h.raw]; exact Lib.N4_5B.simple_ofRaw hi, ?_⟩
  obtain ⟨φ, -, φm, -, -, φs, hφ⟩ := Lib.N27_3.run_ofRaw_inj hi
  refine ⟨fun u => (φ u : ℝ).toNNReal * b.exploration.lifetime.toNNReal, fun u v huv => ?_, fun u => ?_, fun v hv => ?_, fun u => ?_⟩
  · have h1 : (φ u : ℝ) < φ v := φm huv
    have h2 := (Real.toNNReal_lt_toNNReal_iff_of_nonneg (φ u).2.1).2 h1
    exact mul_lt_mul_of_pos_right h2 hL
  · exact mul_le_of_le_one_left' (by rw [Real.toNNReal_le_one]; exact (φ u).2.2)
  · have hv1 : (v / b.exploration.lifetime.toNNReal : ℝ≥0) ≤ 1 := (div_le_one hL).2 hv
    obtain ⟨u, hu⟩ := φs ⟨(v / b.exploration.lifetime.toNNReal : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast hv1⟩
    refine ⟨u, ?_⟩
    show (φ u : ℝ).toNNReal * _ = v
    rw [hu]
    show Real.toNNReal ((v / b.exploration.lifetime.toNNReal : ℝ≥0) : ℝ) * _ = v
    rw [Real.toNNReal_coe, div_mul_cancel₀ _ hL.ne']
  · rw [h.raw, hφ]; rfl

theorem time_le {b : S07.CriticalBranch} {p : Curve} (h : P2038.Straight b p) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < b.exploration.lifetime) :
    s ≤ b.exploration.lifetime.toNNReal := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h.dies.ne]; exact hs.le

/-- A trunk is simple. -/
theorem trunk_inj {b : S07.CriticalBranch} {p : Curve} (h : P2038.Straight b p) {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < b.exploration.lifetime)
    (ht : (t : ℝ≥0∞) < b.exploration.lifetime) (e : b.exploration.geometry.trunk s = b.exploration.geometry.trunk t) : s = t := by
  refine h.trunk.2 ⟨zero_le, time_le h hs⟩ ⟨zero_le, time_le h ht⟩ ?_
  rw [S07.completedTrunk_before _ s hs, S07.completedTrunk_before _ t ht]; exact e

/-- **Up to a common point the two trunks run through the same points.** -/
theorem prefix_points {b b' : S07.CriticalBranch} {p p' : Curve} (h : P2038.Straight b p) (h' : P2038.Straight b' p') (hm : S10.MeetsOnlyOnCommonPrefix p p')
    {s s' : ℝ≥0} (hs : (s : ℝ≥0∞) < b.exploration.lifetime) (hs' : (s' : ℝ≥0∞) < b'.exploration.lifetime)
    (e : b.exploration.geometry.trunk s = b'.exploration.geometry.trunk s') {v : ℝ≥0} (hv : v ≤ s) :
    ∃ v' ≤ s', b.exploration.geometry.trunk v = b'.exploration.geometry.trunk v' := by
  obtain ⟨hp, θ, θm, -, θo, θr⟩ := line_times h
  obtain ⟨hp', θ', θm', -, θo', θr'⟩ := line_times h'
  obtain ⟨u, hu⟩ := θo s (time_le h hs)
  obtain ⟨u', hu'⟩ := θo' s' (time_le h' hs')
  obtain ⟨w, hw⟩ := θo v (hv.trans (time_le h hs))
  have hwu : w ≤ u := θm.le_iff_le.1 (by rw [hw, hu]; exact hv)
  have hwu' : (w : ℝ) ≤ u := hwu
  have e1 : p.run u = p'.run u' := by
    rw [θr, θr', hu, hu', S07.completedTrunk_before _ s hs, S07.completedTrunk_before _ s' hs', e]
  have hpart := P222.common_prefix_eq hp hp' hm u.2 u'.2 e1
  have ha : (w / u : ℝ) ∈ unitInterval := ⟨div_nonneg w.2.1 u.2.1, div_le_one_of_le₀ hwu' u.2.1⟩
  have hua : (u : ℝ) * (w / u) = w := by
    rcases eq_or_ne (u : ℝ) 0 with h0 | h0
    · rw [h0, zero_mul]; exact le_antisymm w.2.1 (h0 ▸ hwu')
    · exact mul_div_cancel₀ _ h0
  let z : unitInterval := u' * ⟨(w / u : ℝ), ha⟩
  have hz : z ≤ u' := unitInterval.mul_le_left
  have e2 : p.run w = p'.run z := by
    have h1 := Lib.N1_1.part_run p u.2 ha
    have h2 := Lib.N1_1.part_run p' u'.2 ha
    rw [hpart, h2, hua] at h1
    exact h1.symm
  have hz' : θ' z ≤ s' := hu' ▸ θm'.monotone hz
  refine ⟨θ' z, hz', ?_⟩
  rw [θr, θr', hw, S07.completedTrunk_before _ v (lt_of_le_of_lt (by exact_mod_cast hv) hs),
    S07.completedTrunk_before _ _ (lt_of_le_of_lt (by exact_mod_cast hz') hs')] at e2
  exact P202.pt_inj e2

/-- What is used of the branches of one disk. -/
structure Lines (m : MarkSample) (c : ℝ) (J : Fld dWin) : Prop where
  fan : Fan m c J
  smp : ∀ j, ∃ H g, P114.Same (gm m c J j) g ∧ Smp H (P1904.mark j m) g
  line : ∀ j, P2038.Straight (br m c J j) (S10.branch dWin c (pt m.2.1) (pt (m.2.2 j)) J)
  meet : ∀ i j, S10.MeetsOnlyOnCommonPrefix (S10.branch dWin c (pt m.2.1) (pt (m.2.2 i)) J) (S10.branch dWin c (pt m.2.1) (pt (m.2.2 j)) J)

/-- **One disk: two branches through one point are there at the same time, and agree before.** -/
theorem once_disk (L : Lines m c J) {i k : ℕ} {s s' : ℝ≥0} (hs : (s : ℝ≥0∞) < (br m c J i).exploration.lifetime)
    (hs' : (s' : ℝ≥0∞) < (br m c J k).exploration.lifetime)
    (e : (br m c J i).exploration.geometry.trunk s = (br m c J k).exploration.geometry.trunk s') :
    s = s' ∧ (i = k ∨ ∀ q < s, P2037.AgreeB (br m c J i) (br m c J k) q) := by
  have F := L.fan
  by_cases hik : i = k
  · subst hik; exact ⟨trunk_inj (L.line i) hs hs' e, .inl rfl⟩
  obtain ⟨n, x, t, T, C⟩ := F.exists_cut hik
  obtain ⟨n', x', t', T', C'⟩ := F.exists_cut (Ne.symm hik)
  obtain rfl := F.cut_symm C C'
  have hT := F.cut_pos C
  have hT' := (F.cut_pos C').2
  -- the trunks agree up to T, by continuity also at T
  have at_T : (br m c J i).exploration.geometry.trunk T = (br m c J k).exploration.geometry.trunk T := by
    have hc : ∀ j, (T : ℝ≥0∞) < duration 2 (P1904.mark j m) (gm m c J j) →
        Tendsto (br m c J j).exploration.geometry.trunk (𝓝[<] T) (𝓝 ((br m c J j).exploration.geometry.trunk T)) := fun j hj => by
      obtain ⟨H, g, hg, S⟩ := L.smp j
      have := S.trunk_cont (t := T) (by rw [← duration_same hg]; exact hj)
      rw [← parent_same hg, ← complete_same hg] at this
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT.1⟩
    refine tendsto_nhds_unique (hc i hT.2) ((hc k hT').congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact ((F.before C hq).2 q le_rfl).1.symm
  have upto : ∀ q ≤ T, (br m c J i).exploration.geometry.trunk q = (br m c J k).exploration.geometry.trunk q := fun q hq => by
    rcases hq.lt_or_eq with h | rfl
    · exact ((F.before C h).2 q le_rfl).1
    · exact at_T
  have short : ∀ {q : ℝ≥0}, q ≤ T → (q : ℝ≥0∞) < (br m c J i).exploration.lifetime ∧ (q : ℝ≥0∞) < (br m c J k).exploration.lifetime := fun hq =>
    ⟨lt_of_le_of_lt (by exact_mod_cast hq) hT.2, lt_of_le_of_lt (by exact_mod_cast hq) hT'⟩
  rcases le_or_gt s T with h1 | h1
  · exact ⟨trunk_inj (L.line k) (short h1).2 hs' ((upto s h1).symm.trans e), .inr fun q hq => (F.before C (hq.trans_le h1)).2⟩
  rcases le_or_gt s' T with h2 | h2
  · have := trunk_inj (L.line i) hs (short h2).1 (e.trans (upto s' h2).symm)
    exact absurd h1 (not_lt.2 (this ▸ h2))
  exfalso
  obtain ⟨H, g, hg, S⟩ := L.smp i
  have hx : completeAt 2 (P1904.mark i m) (gm m c J i) T = x.time := by rw [← C.time]; exact (F.sol i).back n x C.raw
  refine no_arc S h1 (by rw [← duration_same hg]; exact hs) fun v hv => ?_
  rw [← parent_same hg, ← complete_same hg, hx]
  have hvi : (v : ℝ≥0∞) < (br m c J i).exploration.lifetime := lt_trans (by exact_mod_cast hv.2) hs
  obtain ⟨v', hv', ev⟩ := prefix_points (L.line i) (L.line k) (L.meet i k) hs hs' e hv.2.le
  have hvk : (v' : ℝ≥0∞) < (br m c J k).exploration.lifetime := lt_of_le_of_lt (by exact_mod_cast hv') hs'
  refine common_old F C hvi hvk hv.1.le (le_of_not_gt fun hlt => ?_) ev
  have := trunk_inj (L.line i) hvi (short hlt.le).1 (ev.trans (upto v' hlt.le).symm)
  exact absurd hv.1 (not_lt.2 (this ▸ hlt.le))

end CriticalFK.P2160
#print axioms CriticalFK.P2160.once_disk
