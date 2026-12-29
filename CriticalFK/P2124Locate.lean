import CriticalFK.P2124Data
import CriticalFK.P2124Defs
import CriticalFK.P2123Limit

/-! P2124: **the entry with rank r of some sweeps stands at one jump**, along all keys whose scales tend to s. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal Classical ENNReal
namespace CriticalFK.P2124
open I01 S08 P564 P1153 P1192 P1693

/-- The jump θ of the path w as a spot of the piece t. -/
def jumpSpot (t : ℕ) (w : S12.SidePath) (θ : ℝ≥0) : Spot :=
  let σ : F14.Side := if sideV w .left θ - Function.leftLim (sideV w .left) θ ≠ 0 then .left else .right
  ⟨t, σ, decide (0 < G w θ), |G w θ|, - valley w σ θ, - sideV w σ θ⟩

/-- The two sides of the rings of some sweeps are equal up to P^(3/4). -/
def Bal (c : FiniteChartCode) (ss : List ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ k ∈ ss, ∀ q, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) k = some q → ∀ e ∈ q.events, ∀ s runs, e.step = .face s runs →
    |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

theorem valley_nonpos {P : ℕ → ℝ} {W : ℕ → List RawMove} (hP : Tendsto P atTop atTop) {w : S12.SidePath}
    (h : Tendsto (fun j => stepWordPath (P j) (W j)) atTop (𝓝 w)) (s : F14.Side) {θ : ℝ≥0} (hθ : 0 < θ) : valley w s θ ≤ 0 := by
  have near := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h
  have hz : ∀ j, 1 < P j → sideV (stepWordPath (P j) (W j)) s 0 = 0 := fun j hj => by
    rw [word_side hj]; simp [val]
  have h0 : sideV w s 0 = 0 := by
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    obtain ⟨j, ⟨l, -, l2⟩, hj⟩ := ((near ε hε 0).and (hP.eventually_gt_atTop 1)).exists
    have h1 := (sideV_dist (stepWordPath (P j) (W j)) w s (l 0) 0).trans (l2 0 le_rfl)
    rw [show l 0 = 0 from l.map_bot, hz j hj, zero_sub, abs_neg] at h1
    linarith
  have hb : BddBelow (sideV w s '' {u | u < θ}) := by
    obtain ⟨B, -, hB⟩ := w.exists_bound θ
    refine ⟨-B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h2 := hB u (le_of_lt hu)
    have h3 : |sideV w s u| ≤ ‖w u‖ := by
      cases s
      · change |w u 0| ≤ _; simpa using PiLp.norm_apply_le (w u) 0
      · change |w u 1| ≤ _; simpa using PiLp.norm_apply_le (w u) 1
    linarith [(abs_le.1 (h3.trans h2)).1]
  exact (csInf_le hb ⟨0, hθ, rfl⟩).trans h0.le

/-- **The numbers of the entry with rank r**, along any sequence of samples whose scales converge. -/
theorem located_seq {s : ChartScales} {ss : List ℕ} (hss : ∀ k ∈ ss, IsRank c k) {r : ℕ} {K : ℝ≥0} {κ δ : ℝ} {J : ℕ → Finset ℝ≥0} {k : ℕ} {θ : ℝ≥0}
    (hT : ∀ k ∈ ss, s.2.1 k + 1 ≤ K) (hκ : 0 < κ) (hδ : 0 < δ) (hJ : ∀ k θ, θ ∈ J k ↔ θ ≤ K + 1 ∧ κ < |G (s.2.2 k) θ|)
    (g1 : ∀ k ∈ ss, ∀ θ ≤ K + 1, δ ≤ abs (|G (s.2.2 k) θ| - κ))
    (g2 : ∀ k ∈ ss, ∀ θ ∈ J k, ∀ k' ∈ ss, ∀ θ' ∈ J k', (k, θ) ≠ (k', θ') → δ ≤ abs (|G (s.2.2 k) θ| - |G (s.2.2 k') θ'|))
    (hr : (jumpList s.2.2 ss J)[r]? = some (k, θ)) {i : ℕ} {a u v} (hi : requestAt c i = some (.sweep a u v))
    (hik : sweepRank (mosaicRequests c.key.requests) i = k)
    {x : ℕ → PalmSample} {P : ℕ → ℝ} {m : ℕ → MosaicMarks} (hP : Tendsto P atTop atTop) (hR : ∀ n, c.Realized (x n) (P n) (m n))
    (hB : ∀ n, Bal c ss (x n) (P n) (m n)) (hs : Tendsto (fun n => finiteScales c (x n) (P n) (m n)) atTop (𝓝 s)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (d : FanCaller (ST1.representative (x n).2.1.1.1)) (j : ℕ), (sorted c (x n) (P n) (m n) ss)[r]? = some (some d) ∧ d.disk.filling.1 = j ∧
      Hits c (x n) (P n) (m n) (callerMode (x n).2.1 d, some j) ε (jumpSpot i (s.2.2 k) θ) := by
  obtain ⟨hk, hθ⟩ := mem_jumpList.1 (List.mem_of_getElem? hr)
  have hg : κ < |G (s.2.2 k) θ| := ((hJ k θ).1 hθ).2
  have hg0 : 0 < |G (s.2.2 k) θ| := hκ.trans hg
  have hθK := ((hJ k θ).1 hθ).1
  set w := s.2.2 k with hw
  set Δ := sideV w .left θ - Function.leftLim (sideV w .left) θ with hΔ
  obtain ⟨η, hη, hηΔ⟩ : ∃ η : ℝ, 0 < η ∧ (Δ ≠ 0 → η ≤ |Δ|) := by
    by_cases h : Δ = 0
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · exact ⟨|Δ|, abs_pos.2 h, fun _ => le_rfl⟩
  set e : ℝ := min (min (δ / 8) (κ / 8)) (min (η / 8) (ε / 8)) with he
  have he0 : 0 < e := by positivity
  have e1 : e ≤ δ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ κ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : e ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : e ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hpath : ∀ k, Tendsto (fun n => stepWordPath (P n) (wordOf c (x n) (P n) (m n) k)) atTop (𝓝 (s.2.2 k)) := fun k =>
    tendsto_pi_nhds.1 (hs.snd_nhds.snd_nhds) k
  have hel : ∀ k, Tendsto (fun n => (finiteScales c (x n) (P n) (m n)).2.1 k) atTop (𝓝 (s.2.1 k)) := fun k => tendsto_pi_nhds.1 (hs.snd_nhds.fst_nhds) k
  have hlen : ∀ k ∈ ss, ∀ᶠ n in atTop, ((wordOf c (x n) (P n) (m n) k).length : ℝ≥0) * P163.clockMesh (P n) ≤ K := fun k hk => by
    obtain ⟨i, a, u, v, hi, rfl⟩ := hss k hk
    filter_upwards [(hel _).eventually_lt_const (lt_add_one _), hP.eventually_gt_atTop 1] with n h1 h2
    obtain ⟨q, d, z, q1, q2, -, -, -, q3, q4, -⟩ := entry_data (hR n) hi
    have hlt : sweepRank (mosaicRequests c.key.requests) i < c.key.schema.sweeps := P1693.sweepRank_lt hi rfl
    have h3 : (finiteScales c (x n) (P n) (m n)).2.1 (sweepRank (mosaicRequests c.key.requests) i) =
        ((q.last - q.first : ℕ) : ℝ) / F05.peelingTime (P n) := by
      simp only [finiteScales, dite_eq_left hlt, chartCoordinates, mosaicCoordinates, q2, Option.map_some, Option.getD_some]
    have hc := P163.clock_pos h2
    have hm : (P163.clockMesh (P n) : ℝ) = 1 / F05.peelingTime (P n) := Real.coe_toNNReal _ (by positivity)
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hm, q3, List.length_map, List.length_map, mul_one_div]
    refine le_trans ?_ ((h3 ▸ h1.le).trans (hT _ hk))
    gcongr
  have hmatch : ∀ᶠ n in atTop, ∀ k ∈ ss.toFinset, _ := (Filter.eventually_all_finset _).2 fun k hk =>
    matching hP (hpath k) (hlen k (List.mem_toFinset.1 hk)) he0
  have hsmall : ∀ᶠ n in atTop, (P n ^ (3/4 : ℝ) + 2) / P n < e := by
    have h1 : Tendsto (fun P : ℝ => P ^ (3/4 : ℝ) / P + 2 / P) atTop (𝓝 (0 + 0)) := by
      refine Tendsto.add ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      refine ((tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with P hP
      rw [eq_div_iff hP.ne', ← Real.rpow_add_one hP.ne']; norm_num
    rw [add_zero] at h1
    filter_upwards [(h1.comp hP).eventually_lt_const he0] with n hn
    rw [add_div]; exact hn
  filter_upwards [hmatch, hsmall, hP.eventually_gt_atTop 1] with n h1 h2 h3
  have hP0 : 0 < P n := by linarith
  have h1' : ∀ k ∈ ss, _ := fun k hk => h1 k (List.mem_toFinset.2 hk)
  choose! τ t1 t2 t3 t4 t5 using h1'
  have hsz : ∀ k ∈ ss, ∀ b o, (entries (x n) (P n) c.key.requests (m n) k)[b]? = some o → ∃ z : RawMove, (wordOf c (x n) (P n) (m n) k)[b]? = some z ∧
      abs ((osz o : ℝ) - |(z.2 : ℝ)|) ≤ P n ^ (3/4 : ℝ) + 2 := fun k hk b o ho => by
    obtain ⟨i, a, u, v, hi, rfl⟩ := hss k hk
    obtain ⟨q, d, z, q1, q2, -, -, q5, q6, -, -, q7⟩ := entry_data (hR n) hi
    rw [q5, List.getElem?_map] at ho
    obtain ⟨ev, he', rfl⟩ := Option.map_eq_some_iff.1 ho
    refine ⟨forgetStep ev.step, by rw [q6, List.getElem?_map, List.getElem?_map, he']; rfl, ?_⟩
    have hmem := List.mem_of_getElem? he'
    rw [osz_kid]
    exact size_close (q7 ev hmem).1 (q7 ev hmem).2 (fun s runs h => hB n _ hk q q2 ev hmem s runs h) (by positivity)
  have hl : ∀ k ∈ ss, (entries (x n) (P n) c.key.requests (m n) k).length = (wordOf c (x n) (P n) (m n) k).length := fun k hk => by
    obtain ⟨i, a, u, v, hi, rfl⟩ := hss k hk
    obtain ⟨q, d, z, -, -, -, -, q5, q6, -⟩ := entry_data (hR n) hi
    rw [q5, q6]; simp
  obtain ⟨b, o, o1, o2, o3⟩ := rank_one (osz (x := x n)) hP0 (fun k => entries (x n) (P n) c.key.requests (m n) k) hJ g1 g2 τ t1
    (fun k hk b hb => (t2 k hk b (hl k hk ▸ hb)).2) (fun k hk b o ho => by
      obtain ⟨z, z1, z2⟩ := hsz k hk b o ho
      have z3 := t3 k hk b z z1
      have z4 : abs ((osz o : ℝ) / P n - |(z.2 : ℝ) / P n|) ≤ (P n ^ (3/4 : ℝ) + 2) / P n := by
        rw [abs_div (z.2 : ℝ), abs_of_pos hP0, ← sub_div, abs_div, abs_of_pos hP0]; exact div_le_div_of_nonneg_right z2 hP0.le
      have z5 := (abs_abs_sub_abs_le ((z.2 : ℝ) / P n) (G (s.2.2 k) (τ k b))).trans z3
      have := abs_sub_le ((osz o : ℝ) / P n) |(z.2 : ℝ) / P n| |G (s.2.2 k) (τ k b)|
      linarith) (fun k hk θ hθ => by
      obtain ⟨b, b1, b2⟩ := t4 k hk θ ((hJ k θ).1 hθ).1 (by linarith [((hJ k θ).1 hθ).2])
      exact ⟨b, by rw [hl k hk]; exact b1, b2⟩) hr
  -- the entry
  obtain ⟨z, z1, z2⟩ := hsz k hk b o o1
  have z3 := t3 k hk b z z1
  have hb := (List.getElem?_eq_some_iff.1 z1).1
  have z4 := t5 k hk b hb
  rw [o2] at z3 z4
  subst hik
  obtain ⟨q, d, y, q1, q2, q3, q4, q5, q6, -, q7, q8⟩ := entry_data (hR n) hi
  rw [q5, List.getElem?_map] at o1
  obtain ⟨ev, hev, rfl⟩ := Option.map_eq_some_iff.1 o1
  have hbq := (List.getElem?_eq_some_iff.1 hev).1
  have hstep : (q.events.map (·.step))[b]? = some ev.step := by rw [List.getElem?_map, hev]; rfl
  obtain rfl : forgetStep ev.step = z := by
    rw [q6, List.getElem?_map, hstep] at z1; exact Option.some.inj z1
  refine ⟨_, _, o3, P505.detachedCaller_disk _ _ _ ▸ rfl, q, d, y, b, ev, q1, q3, q4, hev, rfl, ?_, ?_⟩
  · -- size
    rw [osz_kid] at z2
    have y4 : abs ((ev.child.filling.1 : ℝ) / P n - |((forgetStep ev.step).2 : ℝ) / P n|) ≤ (P n ^ (3/4 : ℝ) + 2) / P n := by
      rw [abs_div ((forgetStep ev.step).2 : ℝ), abs_of_pos hP0, ← sub_div, abs_div, abs_of_pos hP0]; exact div_le_div_of_nonneg_right z2 hP0.le
    have y5 := (abs_abs_sub_abs_le (((forgetStep ev.step).2 : ℝ) / P n) (G w θ)).trans z3
    have := abs_sub_le ((ev.child.filling.1 : ℝ) / P n) |((forgetStep ev.step).2 : ℝ) / P n| |G w θ|
    change abs ((ev.child.filling.1 : ℝ) / P n - |G w θ|) < ε
    linarith
  · obtain ⟨z6, z7⟩ := abs_le.1 z3
    have h2P : 2 / P n < e := lt_of_le_of_lt (by gcongr; linarith [Real.rpow_nonneg hP0.le (3/4 : ℝ)]) h2
    cases hst : ev.step with
    | face σ runs =>
      simp only
      rw [hst] at z6 z7
      simp only [forgetStep, F14.Step.increment] at z6 z7
      change decide (0 < G w θ) = true
      rw [decide_eq_true_eq]
      by_contra hn
      rw [abs_of_nonpos (not_lt.1 hn)] at hg
      have : (-2 : ℝ) / P n ≤ (((runs.length : ℤ) - 2 : ℤ) : ℝ) / P n := by
        gcongr; push_cast; linarith [(Nat.cast_nonneg runs.length : (0 : ℝ) ≤ _)]
      rw [neg_div] at this
      linarith
    | bridge σ j =>
      simp only
      rw [hst] at z6 z7 hstep
      simp only [forgetStep, F14.Step.increment] at z6 z7
      have hneg : ((-(j : ℤ) - 2 : ℤ) : ℝ) / P n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ _)]) hP0.le
      have hG : ¬ 0 < G w θ := fun h => by rw [abs_of_pos h] at hg; linarith
      have hvs : ∀ σ', val (wordOf c (x n) (P n) (m n) (sweepRank (mosaicRequests c.key.requests) i)) (b + 1) σ' =
          val (wordOf c (x n) (P n) (m n) (sweepRank (mosaicRequests c.key.requests) i)) b σ' + if σ = σ' then -(j : ℤ) - 2 else 0 := fun σ' => by
        have := val_succ (wordOf c (x n) (P n) (m n) (sweepRank (mosaicRequests c.key.requests) i)) b σ' (z := forgetStep (.bridge σ j)) (by
          rw [q6, List.getElem?_map, hstep]; rfl)
        rw [this]
        by_cases h : σ = σ'
        · rw [ite_eq_left h, ite_eq_left (show (forgetStep (.bridge σ j)).1 = σ' from h)]; rfl
        · rw [ite_eq_right h, ite_eq_right (show ¬ (forgetStep (.bridge σ j)).1 = σ' from h)]
      have hside : (jumpSpot i w θ).side = σ := by
        change (if Δ ≠ 0 then F14.Side.left else .right) = σ
        obtain ⟨p1, p2, -⟩ := z4 .left
        have p3 := hvs .left
        rw [p3] at p1
        obtain ⟨a1, a2⟩ := abs_le.1 p1
        obtain ⟨a3, a4⟩ := abs_le.1 p2
        cases σ with
        | left =>
          rw [ite_eq_left]
          intro h0
          rw [ite_eq_left rfl] at a1 a2
          rw [Int.cast_add, add_div] at a1 a2
          rw [abs_of_nonpos (not_lt.1 hG)] at hg
          linarith
        | right =>
          rw [ite_eq_right]
          rw [ite_eq_right (by simp)] at a1 a2
          rw [add_zero] at a1 a2
          intro h0
          have h5 : |Δ| ≤ 2 * e := by rw [abs_le, hΔ]; constructor <;> linarith
          linarith [hηΔ h0]
      have hq7 := q7 b hbq
      refine ⟨?_, hside.symm, ?_, ?_⟩
      · change decide (0 < G w θ) = false
        simpa using hG
      · have p1 : (jumpSpot i w θ).low = - valley w σ θ := by rw [← hside]; rfl
        have p2 := (z4 σ).2.2
        have p3 := low_deep hq7 σ
        rw [← q6] at p3
        have p4 : (lowOf y.frame.lengths (q.events.map (·.step)) b σ : ℝ) = - (deep (wordOf c (x n) (P n) (m n) (sweepRank (mosaicRequests c.key.requests) i)) b σ : ℝ) := by
          exact_mod_cast p3
        rw [p1, p4, neg_div, neg_sub_neg, abs_sub_comm]
        linarith
      · have p1 : (jumpSpot i w θ).land = - sideV w σ θ := by rw [← hside]; rfl
        have p2 := (z4 σ).1
        have p3 := land_val hq7 hstep
        rw [← q6] at p3
        rw [p1, p3]
        push_cast
        obtain ⟨a1, a2⟩ := abs_le.1 p2
        have h2P0 : 0 < 2 / P n := by positivity
        rw [sub_div, neg_div, abs_lt]; constructor <;> linarith

end CriticalFK.P2124
