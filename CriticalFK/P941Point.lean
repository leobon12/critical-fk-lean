import CriticalFK.P941Count
import CriticalFK.P941Value

/-! P941, part 8: the weights. A weight selects at most one loop of every surface: the one with `m` larger loops and area in `[a, b]` outside. The sum over the
loops around 0 is then one mean over the roots (`sum_eq`, `sum_none`); it is at most `cap a b (total area)` (`sum_le`), and it converges along the disks
(`sum_tendsto`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

variable {W : Window} {ρ : Sph}

/-- The weight. -/
def wt (N : Rim → ℝ≥0∞) (a b : ℝ) (m : ℕ) (O : Rim) : ℝ≥0∞ :=
  if ENNReal.ofReal a ≤ rimArea O ∧ rimArea O ≤ ENNReal.ofReal b ∧ N O = (m : ℝ≥0∞) then 1 else 0

theorem wt_le (N : Rim → ℝ≥0∞) (a b : ℝ) (m : ℕ) (O : Rim) : wt N a b m O ≤ 1 := by
  unfold wt; split_ifs <;> simp

theorem wt_meas {N : Rim → ℝ≥0∞} (hr : Measurable rimArea) (hN : Measurable N) (a b : ℝ) (m : ℕ) : Measurable (wt N a b m) :=
  Measurable.ite ((measurableSet_le measurable_const hr).inter ((measurableSet_le hr measurable_const).inter (hN (measurableSet_singleton _))))
    measurable_const measurable_const

/-- The loop which the weight selects. -/
def Sel (a b : ℝ) (m : ℕ) (x : Fld W × LoopCollection) (L : Loop) : Prop :=
  ENNReal.ofReal a ≤ ar x.1 L ∧ ar x.1 L ≤ ENNReal.ofReal b ∧ (Big a x.1 x.2 L).encard = m

/-- `N` is the number of larger loops with area at least `a` outside. -/
def Reads (a : ℝ) (N : Rim → ℝ≥0∞) : Prop := ∀ (W : Window) (ρ : Sph), Kind W ρ →
  ∀ (h : Fld W) (Γ : LoopCollection) (L : Loop) (p : ℂ) (O : Rim) (I : Core), LoopHole W ρ h Γ L p O I → Γ.IsSimpleDisjoint →
    rimArea O = S41.area 2 h (outside W L) ∧ N O = (bigger a W h Γ L : ℝ≥0∞)

variable {N : Rim → ℝ≥0∞} {a b : ℝ} {m : ℕ}

theorem wt_eq (hW : Kind W ρ) (hN : Reads a N) {x : Fld W × LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core}
    (H : LoopHole W ρ x.1 x.2 L p O I) (hx : x.2.IsSimpleDisjoint) : wt N a b m O = if Sel a b m x L then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hN W ρ hW _ _ _ _ _ _ H hx
  unfold wt Sel
  rw [h1, h2, bigger_eq hx]
  have key : (((Big a x.1 x.2 L).encard : ℝ≥0∞) = (m : ℝ≥0∞)) ↔ (Big a x.1 x.2 L).encard = m := by
    rw [← ENat.toENNReal_coe, ENat.toENNReal_inj]
  by_cases h : ENNReal.ofReal a ≤ ar x.1 L ∧ ar x.1 L ≤ ENNReal.ofReal b ∧ (Big a x.1 x.2 L).encard = m
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, key.2 h.2.2⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1, key.1 h'.2.2⟩]

theorem val_bound {Φ : Rim × Core → ℝ≥0∞} {x : Fld W × LoopCollection} {L : Loop} {v C : ℝ≥0∞} (hv : Val ρ Φ (x, L) v)
    (h : ∀ z O I, LoopHole W ρ x.1 x.2 L z O I → Φ (O, I) ≤ C) : v ≤ C := by
  obtain ⟨r, g, B, -, -, -, -, -, hB, hae, rfl⟩ := hv
  calc _ ≤ ∫⁻ _, C ∂unitLaw := lintegral_mono_ae (hae.mono fun t ht => by
          obtain ⟨O, I, H, e⟩ := hB _ ht
          exact e.le.trans (h _ O I H))
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

theorem val_mem {Φ : Rim × Core → ℝ≥0∞} {x : Fld W × LoopCollection} {L : Loop} {v : ℝ≥0∞} (hv : Val ρ Φ (x, L) v)
    (h : ∃ i : Occurrence x.2, occurrenceLoop i = L) : L ∈ Lp W x.2 := by
  obtain ⟨r, -, -, e, H, -⟩ := hv
  have H' : LoopHole W ρ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core := H
  rw [e] at H'
  exact ⟨h, H'.around, H'.sub⟩

variable {Φ : Probe} {Θ : Core → ℝ≥0∞} {x : Fld W × LoopCollection} {v : Loop → ℝ≥0∞}

theorem val_zero (hW : Kind W ρ) (hN : Reads a N) (hx : x.2.IsSimpleDisjoint) {L : Loop} {u : ℝ≥0∞} (hv : Val ρ (tst (wt N a b m) Φ Θ) (x, L) u)
    (h : ¬ Sel a b m x L) : u = 0 := by
  refine le_zero_iff.1 (val_bound hv fun z O I H => ?_)
  rw [tst, wt_eq hW hN H hx, if_neg h, zero_mul, zero_mul]

theorem sum_eq (hW : Kind W ρ) (hN : Reads a N) (hx : x.2.IsSimpleDisjoint)
    (hv : ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → Val ρ (tst (wt N a b m) Φ Θ) (x, occurrenceLoop i) (v (occurrenceLoop i)))
    {L : Loop} (hL : L ∈ Lp W x.2) (hs : Sel a b m x L) : around0 x.2 v = v L := by
  obtain ⟨⟨i, rfl⟩, h0, h1⟩ := hL
  rw [around0, tsum_eq_single i, if_pos h0]
  intro j hj
  split_ifs with h
  · refine val_zero hW hN hx (hv j h) fun hs' => hj ?_
    exact occ_inj hx (Big.unique hx (val_mem (hv j h) ⟨j, rfl⟩) ⟨⟨i, rfl⟩, h0, h1⟩ hs'.1 hs.1 hs'.2.2 hs.2.2)
  · rfl

theorem sum_none (hW : Kind W ρ) (hN : Reads a N) (hx : x.2.IsSimpleDisjoint)
    (hv : ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → Val ρ (tst (wt N a b m) Φ Θ) (x, occurrenceLoop i) (v (occurrenceLoop i)))
    (h : ∀ L ∈ Lp W x.2, ¬ Sel a b m x L) : around0 x.2 v = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  split_ifs with h0
  · exact val_zero hW hN hx (hv j h0) (h _ (val_mem (hv j h0) ⟨j, rfl⟩))
  · rfl

/-- The bound by the total area. -/
def cap (a b : ℝ) (s : ℝ≥0∞) : ℝ≥0∞ := if ENNReal.ofReal a ≤ s then (1 + (s - ENNReal.ofReal b))⁻¹ else 0

theorem cap_le (a b : ℝ) (s : ℝ≥0∞) : cap a b s ≤ 1 := by
  unfold cap
  split_ifs
  · exact ENNReal.inv_le_one.2 le_self_add
  · exact zero_le

theorem cap_meas (a b : ℝ) : Measurable (cap a b) := by
  have h : Measurable fun s : ℝ≥0∞ => (1 + (s - ENNReal.ofReal b))⁻¹ := ((measurable_id.sub_const _).const_add 1).inv
  unfold cap
  exact Measurable.ite measurableSet_Ici h measurable_const

theorem sum_le (hW : Kind W ρ) (hN : Reads a N) (hx : x.2.IsSimpleDisjoint)
    (hv : ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → Val ρ (tst (wt N a b m) Φ Θ) (x, occurrenceLoop i) (v (occurrenceLoop i)))
    (hΘ : ∀ I, Θ I ≤ gauge I.1) (hn : ∀ L ∈ Lp W x.2, S41.area 2 x.1 (flat L.trace) = 0) : around0 x.2 v ≤ cap a b (mass 2 x.1) := by
  by_cases h : ∃ L ∈ Lp W x.2, Sel a b m x L
  · obtain ⟨L, hL, hs⟩ := h
    rw [sum_eq hW hN hx hv hL hs]
    have h1 : ENNReal.ofReal a ≤ mass 2 x.1 := hs.1.trans (measure_mono (subset_univ _))
    obtain ⟨⟨i, rfl⟩, h0, h2⟩ := hL
    refine val_bound (hv i h0) fun z O I H => ?_
    refine ((tst_le (wt_le N a b m) (O, I)).trans (hΘ I)).trans ?_
    rw [cap, if_pos h1]
    show (1 + mass 2 I.1)⁻¹ ≤ _
    refine ENNReal.inv_le_inv.2 (add_le_add le_rfl ?_)
    obtain ⟨β, h3, -, -, h4⟩ := H.inner
    have h5 : mass 2 I.1 = S41.area 2 x.1 (inside (occurrenceLoop i)) := P617.chart_mass (h3.cont.mono ((P615.points_ringWin 0).subset.trans subset_union_left)) h4
    have hW' : W = pWin ∨ W = deletedPlane := hW.imp (fun h => h.1) fun h => h.1
    rw [h5, area_split hW' (hx.1 i) h2 (hn _ ⟨⟨i, rfl⟩, h0, h2⟩)]
    exact tsub_le_iff_left.2 (add_le_add hs.2.1 le_rfl)
  · rw [sum_none hW hN hx hv fun L hL hs => h ⟨L, hL, hs⟩]
    exact zero_le

/-- **The sums converge along the disks.** -/
theorem sum_tendsto (hR : RimLimit) (hN : Reads a N) (ha : 0 < a) {y : Ball} (Y : Fine y) {K : ℕ → ℝ} {c : ℕ → ℂ} {x : ℕ → Core}
    (hK : Tendsto K atTop atTop) (T : ∀ᶠ j in atTop, Track y (K j) (c j) (x j)) (hm : Tendsto (fun j => mass 2 (x j).1) atTop (𝓝 (mass 2 y.1)))
    (hh : ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
      ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 (occurrenceLoop i) p O I)
    (hma : mass 2 y.1 ≠ ENNReal.ofReal a) (hga : ∀ L ∈ Lp deletedPlane y.2, ar y.1 L ≠ ENNReal.ofReal a)
    (hgb : ∀ L ∈ Lp deletedPlane y.2, ar y.1 L ≠ ENNReal.ofReal b) (hΘ : ∀ I, Θ I ≤ 1) {v : Loop → ℝ≥0∞} {v' : ℕ → Loop → ℝ≥0∞}
    (hv : ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
      Val (W := deletedPlane) pole (tst (wt N a b m) Φ Θ) (y, occurrenceLoop i) (v (occurrenceLoop i)))
    (hv' : ∀ᶠ j in atTop, ∀ i : Occurrence (x j).2, S08.surroundsZero (occurrenceLoop i) →
      Val (W := pWin) (pt 1) (tst (wt N a b m) Φ Θ) (x j, occurrenceLoop i) (v' j (occurrenceLoop i))) :
    Tendsto (fun j => around0 (x j).2 (v' j)) atTop (𝓝 (around0 y.2 v)) := by
  have kd : Kind pWin (pt 1) := Or.inl ⟨rfl, rfl⟩
  have kp : Kind deletedPlane pole := Or.inr ⟨rfl, rfl⟩
  have hsel := select Y hK T hm ha hma hga m
  by_cases h : ∃ L ∈ Lp deletedPlane y.2, ENNReal.ofReal a ≤ ar y.1 L ∧ (Big a y.1 y.2 L).encard = m
  · obtain ⟨L, hL, h1, h2⟩ := h
    have hi := image_ev Y hK T hL
    have hA := ar_tendsto Y hK T hm hL
    rcases (hgb L hL).lt_or_gt with h3 | h3
    · have hs : Sel (W := deletedPlane) a b m y L := ⟨h1, h3.le, h2⟩
      have hs' : ∀ᶠ j in atTop, Sel (W := pWin) a b m (x j) (mv (c j) L) := by
        filter_upwards [hA.eventually_const_lt (lt_of_le_of_ne h1 (hga L hL).symm), hA.eventually_lt_const h3, Big_ev Y hK T hm ha hma hga hL] with j p q r
        exact ⟨p.le, q.le, r.trans h2⟩
      rw [sum_eq kp hN Y.simple hv hL hs]
      have hval : ∀ᶠ j in atTop, Val (W := pWin) (pt 1) (tst (wt N a b m) Φ Θ) (x j, mv (c j) L) (v' j (mv (c j) L)) := by
        filter_upwards [hv', hi] with j p q
        obtain ⟨⟨i, e⟩, q2, -⟩ := q
        rw [← e] at q2 ⊢
        exact p i q2
      have hvL : Val (W := deletedPlane) pole (tst (wt N a b m) Φ Θ) (y, L) (v L) := by
        obtain ⟨⟨i, rfl⟩, h0, -⟩ := hL
        exact hv i h0
      have hhL : ∀ p ∈ flat L.trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 L p O I := by
        obtain ⟨⟨i, rfl⟩, h0, -⟩ := hL
        exact hh i h0
      refine (val_tendsto hR Y.simple Y.unb (Lp.simple Y.simple hL) hL.2.1 hhL hK ?_ hΘ hvL hval ?_ ?_).congr' ?_
      · filter_upwards [T, window_ev (Lp.pole hL) hK] with j t w
        exact ⟨t.seen, t.simple, w⟩
      · intro z O I H
        rw [wt_eq kp hN (x := y) H Y.simple, if_pos hs]
      · filter_upwards [T, hs'] with j t s z O I H
        rw [wt_eq kd hN (x := x j) H t.simple, if_pos s]
      · filter_upwards [T, hs', hi, hv'] with j t s q p
        exact (sum_eq kd hN t.simple p q s).symm
    · rw [sum_none kp hN Y.simple hv fun M hM hs => ?_]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [T, hsel, hv', hA.eventually_const_lt h3] with j t p q r
        refine (sum_none kd hN t.simple q fun M hM hs => ?_).symm
        obtain ⟨L', hL', rfl, h4, h5⟩ := p M hM hs.1 hs.2.2
        rw [Big.unique Y.simple hL' hL h4 h1 h5 h2] at hs
        exact hs.2.1.not_gt r
      · rw [Big.unique Y.simple hM hL hs.1 h1 hs.2.2 h2] at hs
        exact hs.2.1.not_gt h3
  · rw [sum_none kp hN Y.simple hv fun M hM hs => h ⟨M, hM, hs.1, hs.2.2⟩]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [T, hsel, hv'] with j t p q
    refine (sum_none kd hN t.simple q fun M hM hs => ?_).symm
    obtain ⟨L', hL', -, h4, h5⟩ := p M hM hs.1 hs.2.2
    exact h ⟨L', hL', h4, h5⟩

end CriticalFK.P941
