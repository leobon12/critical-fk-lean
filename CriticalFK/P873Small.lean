import CriticalFK.P873Read
import CriticalFK.P872Step
import CriticalFK.P368Flags

/-! P873: the explicit chart of one caller is fine (`Gap5` of the plan). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart)

theorem small_mono {ε : ℝ} {S T : Set ST1.Sphere} (h : Small ε T) (hST : S ⊆ T) : Small ε S :=
  fun x hx y hy => h x (hST hx) y (hST hy)

/-- One edge lies in two flags with a common corner. -/
theorem trace_small {n : ℕ+} {M : ST1.Decorated n} (H : ST1.FlagSphere M.1.val → ST1.Sphere) {η : ℝ}
    (hm : ∀ t r r', dist (H (ST1.flagInclusion M.1.val t r)) (H (ST1.flagInclusion M.1.val t r')) < η)
    (s : S03.TutteSide M) : ∃ c, ∀ y ∈ tutteSideTrace M s, dist (H y) c < η := by
  rcases s with t | q
  · refine ⟨H (ST1.flagInclusion M.1.val t (ST1.triangleCorner 1)), ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact hm t _ _
  · refine ⟨H (ST1.flagInclusion M.1.val (S03.triangleFlag M q) (ST1.triangleCorner 1)), ?_⟩
    rintro _ (⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
    · exact hm _ _ _
    · have h : ST1.flagInclusion M.1.val (S03.triangleFlag M q) (ST1.triangleCorner 1) =
          ST1.flagInclusion M.1.val (S03.seam M (S03.triangleFlag M q)) (ST1.triangleCorner 1) := by
        rw [P368.corner_one, P368.corner_one, P872.seam_edge]
      rw [h]
      exact hm _ _ _

theorem active_small {n : ℕ+} {M : ST1.Decorated n} (H : ST1.FlagSphere M.1.val → ST1.Sphere)
    {η δ : ℝ} (hδ : 2 * η ≤ δ)
    (hm : ∀ t r r', dist (H (ST1.flagInclusion M.1.val t r)) (H (ST1.flagInclusion M.1.val t r')) < η)
    (z : PeelState M) : Small δ (H '' activeEdgeTrace z) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  obtain ⟨a, hy⟩ := mem_iUnion.mp hy
  obtain ⟨ha, hy⟩ := mem_iUnion.mp hy
  obtain ⟨a', hy'⟩ := mem_iUnion.mp hy'
  obtain ⟨ha', hy'⟩ := mem_iUnion.mp hy'
  rw [P656.sideNumber_injective (ha'.trans ha.symm)] at hy'
  obtain ⟨c, hc⟩ := trace_small H hm (z.disk.dart a)
  have h1 := hc _ hy
  have h2 := hc _ hy'
  have := dist_triangle_right (H y) (H y') c
  linarith

section reads
variable {x : PalmSample} {P : ℝ} {n a : S12.Address} {u : Seeds} {b : Block}
  (hs : mosaicCaller x n = finiteCaller x a)
include hs

theorem trace_same : mosaicTrace x n = requestTrace x a := by simp only [mosaicTrace, requestTrace, hs]

theorem state_same (l : ℕ) : mosaicState x n l = requestState x a l := by
  simp only [mosaicState, requestState, hs]

/-- A sweep between steps `l` and `r` lies in the explored cell. -/
theorem sweep_cell {i l r : ℕ} {t v : MosaicTime} (hl : requestStep x P b.q (u, b.l) n t = l)
    (hr : requestStep x P b.q (u, b.l) n v = r) :
    (b.piece x P u i (.sweep n t v)).cell ⊆ exploredCell x a l r := by
  subst hl hr
  set l := requestStep x P b.q (u, b.l) n t
  set r := requestStep x P b.q (u, b.l) n v
  have hev : (b.piece x P u i (.sweep n t v)).events = ((requestTrace x a).drop l).take (r - l) := by
    rw [← trace_same hs]; rfl
  have hget : ∀ k (hk : k < (b.piece x P u i (.sweep n t v)).events.length),
      l + k < r ∧ (requestTrace x a)[l + k]? =
        some ((b.piece x P u i (.sweep n t v)).events[k]) := by
    intro k hk
    have h1 : (((requestTrace x a).drop l).take (r - l))[k]? =
        some ((b.piece x P u i (.sweep n t v)).events[k]) := by
      rw [← hev]; exact List.getElem?_eq_getElem hk
    rw [List.getElem?_take] at h1
    split_ifs at h1 with h2
    rw [List.getElem?_drop] at h1
    exact ⟨by omega, h1⟩
  intro z hz
  change z ∈ ⋃ i' : Fin (b.piece x P u i (.sweep n t v)).events.length,
    (b.piece x P u i (.sweep n t v)).events[i'].child.cell ∪
      (((b.piece x P u i (.sweep n t v)).eventBefore i').map (fun z =>
        exposedOperation x.2.1 z (b.piece x P u i (.sweep n t v)).events[i'])).getD ∅ at hz
  obtain ⟨⟨k, hk⟩, hz⟩ := mem_iUnion.mp hz
  obtain ⟨h1, h2⟩ := hget k hk
  refine ⟨l + k, _, Nat.le_add_right _ _, h1, h2, hz.imp id fun hz => ?_⟩
  cases hb : (b.piece x P u i (.sweep n t v)).eventBefore k with
  | none => simp [hb] at hz
  | some y =>
    refine ⟨y, ?_, by simpa [hb] using hz⟩
    unfold MosaicPiece.eventBefore at hb
    split_ifs at hb with h0
    · subst h0
      rw [Nat.add_zero, ← state_same hs]
      exact hb
    · obtain ⟨ev, h3, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨hk', h3⟩ := List.getElem?_eq_some_iff.mp h3
      have h4 := (hget (k - 1) hk').2
      rw [h3] at h4
      cases hc : finiteCaller x a with
      | none => simp [requestTrace, hc] at h4
      | some c =>
        have h5 : l + k - 1 = l + (k - 1) := by omega
        simp only [requestTrace, hc, Option.map_some, Option.getD_some] at h4
        simp only [requestState, hc, h5, h4, Option.bind_some, Option.map_some,
          show l + k ≠ 0 by omega, if_false, Bind.bind]

/-- The final terminal is a late state. -/
theorem terminal_cell {i : ℕ} {t : MosaicTime} {z} (hz : z ∈ (b.piece x P u i (.terminal n t)).cell) :
    ∃ y, requestState x a (requestStep x P b.q (u, b.l) n t) = some y ∧ z ∈ y.disk.cell := by
  change z ∈ ((mosaicState x n (requestStep x P b.q (u, b.l) n t)).map (·.disk.cell)).getD ∅ at hz
  rw [state_same hs] at hz
  cases h : requestState x a (requestStep x P b.q (u, b.l) n t) with
  | none => simp [h] at hz
  | some y => exact ⟨y, rfl, by simpa [h] using hz⟩

omit hs in
/-- A designated bridge is one active edge. -/
theorem bridge_cell {i : ℕ} {κ : ℚ} {z} (hz : z ∈ (b.piece x P u i (.bridge n κ)).cell) :
    ∃ y : PeelState (ST1.representative x.2.1.1.1), z ∈ activeEdgeTrace y ∧
      (b.piece x P u i (.bridge n κ)).cell ⊆ activeEdgeTrace y := by
  have h : (b.piece x P u i (.bridge n κ)).cell =
      ((b.piece x P u i (.bridge n κ)).before.map activeEdgeTrace).getD ∅ := by
    unfold MosaicPiece.cell
    rw [Block.piece, read_request]
  cases hb : (b.piece x P u i (.bridge n κ)).before with
  | none => rw [h, hb] at hz; simp at hz
  | some y =>
    rw [h, hb] at hz ⊢
    exact ⟨y, by simpa using hz, by simp⟩

/-- A slice of a designated ring. -/
theorem chunk_cell {i : ℕ} {κ : ℚ} {t v : MosaicTime} {z}
    (hz : z ∈ (b.piece x P u i (.chunk n κ t v)).cell) :
    ∃ l y ev, requestState x a l = some y ∧ (requestTrace x a)[l]? = some ev ∧
      ∃ runs : List ℕ, (ev.step = .face .left runs ∨ ev.step = .face .right runs) ∧
      (b.piece x P u i (.chunk n κ t v)).cell = (facePanel x.2.1 y ev).slice
        ⌊(runs.length:ℝ) * mosaicTime (u, b.l) t⌋₊ ⌊(runs.length:ℝ) * mosaicTime (u, b.l) v⌋₊ := by
  rcases hj : mosaicJump x n P κ true (b.l[i]?.getD 0) with - | ⟨l, ev⟩
  · exfalso
    simp only [Block.piece, readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.cell,
      MosaicPiece.panel, List.head?_nil, emptyPanel_slice, mem_empty_iff_false] at hz
  · have hj' := hj
    unfold mosaicJump at hj'
    obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.mp hj'
    obtain ⟨ev', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    have hf : ∃ runs : List ℕ, ev'.step = .face .left runs ∨ ev'.step = .face .right runs := by
      have := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
      rw [h3] at this
      cases hst : ev'.step with
      | bridge s j => simp [hst] at this
      | face s runs => exact ⟨runs, by cases s <;> simp⟩
    obtain ⟨runs, hruns⟩ := hf
    have hst : ∃ y, mosaicState x n l' = some y := by
      cases hc : mosaicCaller x n with
      | none => simp [mosaicTrace, hc] at h3
      | some c =>
        have h5 := (List.getElem?_eq_some_iff.mp h3).1
        simp only [mosaicTrace, hc, Option.map_some, Option.getD_some] at h5
        by_cases h0 : l' = 0
        · exact ⟨_, by simp [mosaicState, hc, h0]; rfl⟩
        · have h6 : l' - 1 < (callerTrace x.2.1 c).length := by omega
          refine ⟨((callerTrace x.2.1 c)[l' - 1]'h6).after, ?_⟩
          simp [mosaicState, hc, h0, List.getElem?_eq_getElem h6]
    obtain ⟨y, hy⟩ := hst
    refine ⟨l', y, ev', (state_same hs l') ▸ hy, trace_same hs ▸ h3, runs, hruns, ?_⟩
    simp only [Block.piece, readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.cell,
      MosaicPiece.panel, List.head?_cons, hy]
    rcases hruns with h | h <;> simp only [h]

end reads

theorem ringCut_time {D i : ℕ} (hD : 0 < D) (hi : i ≤ D) {u : Seeds} (hu : InteriorSeeds u)
    (L : List ℕ) : (4 * i - 1 : ℝ) / (4 * D) ≤ mosaicTime (u, L) (ringCut D i) ∧
      mosaicTime (u, L) (ringCut D i) ≤ (4 * i + 1 : ℝ) / (4 * D) := by
  have hD' : (0:ℝ) < 4 * D := by positivity
  unfold ringCut
  split_ifs with h0 h1
  · subst h0
    simp only [mosaicTime, Nat.cast_zero, mul_zero, zero_sub, zero_add]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) hD'.le, by positivity⟩
  · obtain rfl : i = D := le_antisymm hi h1
    simp only [mosaicTime]
    rw [div_le_one hD', one_le_div hD']
    constructor <;> linarith
  · obtain ⟨u0, u1⟩ := hu i
    simp only [mosaicTime]
    push_cast
    have hw : (4 * i + 1 : ℝ) / (4 * D) - (4 * i - 1) / (4 * D) = 2 / (4 * D) := by ring
    have hpos : (0:ℝ) < 2 / (4 * D) := by positivity
    rw [hw]
    constructor
    · nlinarith
    · have : (4 * i + 1 : ℝ) / (4 * D) = (4 * i - 1) / (4 * D) + 2 / (4 * D) := by ring
      nlinarith

theorem peelingTime_atTop : Tendsto F05.peelingTime atTop atTop := by
  have h : Tendsto (fun P : ℝ => P / Real.log P) atTop atTop := by
    have h1 : Tendsto (fun P : ℝ => Real.log P / P) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : ∀ᶠ P : ℝ in atTop, 0 < Real.log P / P := by
      filter_upwards [eventually_gt_atTop 1] with P hP
      exact div_pos (Real.log_pos hP) (by linarith)
    have h3 := (tendsto_nhdsWithin_iff.mpr ⟨h1, h2⟩).inv_tendsto_nhdsGT_zero
    exact h3.congr fun P => by simp [inv_div]
  have h4 := h.const_mul_atTop (show (0:ℝ) < Real.pi ^ 2 / 2 by positivity)
  exact h4.congr fun P => by unfold F05.peelingTime; ring

/-- **The explicit chart is fine.** -/
theorem chartFine_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hP : Tendsto p.scale atTop atTop) (hf : P872.FlagsSmall p ω) (hS : SweepMesh p ω)
    (hE : EndMesh p ω) (hR : RingMesh p ω) (hB : RingBalance p ω) : ChartFine p ω := by
  rintro a ⟨v, hv⟩ δ hδ
  obtain ⟨-, t, ht, htl, hEj⟩ := hE a δ hδ v hv
  obtain ⟨s₁, hs₁, hSj⟩ := hS a δ hδ
  obtain ⟨s₂, hs₂, hRj⟩ := (hR δ hδ).2 a
  refine ⟨t, min s₁ s₂, ht, fun v' hv' => ?_, lt_min hs₁ hs₂, ?_⟩
  · rw [hv] at hv'
    cases hv'
    exact htl
  intro I κ κ' cuts kid B hc
  obtain ⟨hκ, hκs, -, hB0⟩ := hc.pos
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨D, hDB⟩ := exists_nat_gt (3 * B / s₂)
  have hD : 0 < D := by
    have : (0:ℝ) < D := lt_trans (by positivity) hDB
    exact_mod_cast this
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hT : Tendsto (fun j => F05.peelingTime (p.scale j)) atTop atTop := peelingTime_atTop.comp hP
  refine ⟨D, hD, ?_, fun n hn u hu => ?_⟩
  · filter_upwards [hB a (κ / 2) (by positivity), hP.eventually_ge_atTop (16 * D / κ),
      hP.eventually_gt_atTop 0] with j h1 h2 h3 e he side runs hst hlt
    have h4 := abs_lt.mp (h1 e he side runs hst)
    rw [div_le_iff₀ hκ'] at h2
    rw [hst] at hlt
    simp only [stepSize, Nat.cast_max, lt_max_iff] at hlt
    have h5 : (8 * D : ℝ) ≤ runs.length := by
      rcases hlt with h | h <;> nlinarith
    exact_mod_cast h5
  · obtain ⟨lo, hi, hlast, htlo⟩ := hc.last
    filter_upwards [hn, hc.good (pull (ownKeys n 0) u) (fun k => hu _), hSj, hRj, hEj, hf (δ / 2) (by positivity), hc.rings,
      hT.eventually_ge_atTop (1 / (lo - t)), hP.eventually_ge_atTop (2 / s₂),
      hP.eventually_gt_atTop 1] with j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 i r hr
    obtain ⟨b, e, he0, -, hbe⟩ := h2
    have hP0 : 0 < p.scale j := by linarith
    have hs := h1
    rcases keyed_read hD hu (trace_same hs) hc.times he0 (fun m c hm => (hbe m c hm).1) hr with
      ⟨m, hm, t', v', rfl, -, -, hl, hr'⟩ | ⟨m, f, ρ, hm, hrj, -⟩ | ⟨t', rfl, -, hl⟩
    · obtain ⟨-, -, hlen, hsz⟩ := hbe m _ (List.getElem?_eq_getElem hm)
      refine small_mono (h3 (e m) (b (m + 1)) (hlen.trans ?_) fun i' ev h h' hev =>
        (hsz i' ev h h' hev).trans ?_) (image_mono (sweep_cell hs hl hr'))
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (P33.peelingTime_pos h10).le
      · exact mul_le_mul_of_nonneg_right (hκs.trans (min_le_left _ _)) hP0.le
    · rcases mem_jumpAt hrj with ⟨-, k, hk, rfl⟩ | ⟨-, rfl⟩
      rotate_left
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨y, -, hy⟩ := bridge_cell hz
        exact small_mono (active_small (p.placement ω j) (by linarith) h6 y) (image_mono hy) _
          ⟨z, hz, rfl⟩
      · have hw : InteriorSeeds (pull (ownKeys n (m + 1)) u) := fun k => hu _
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨l, y, ev, e1, e2, runs, e3, e4⟩ := chunk_cell hs hz
        have hbd : (runs.length : ℝ) ≤ B * p.scale j := by
          rcases e3 with e3 | e3
          · exact h7 ev (List.mem_of_getElem? e2) _ _ e3
          · exact h7 ev (List.mem_of_getElem? e2) _ _ e3
        refine small_mono (h4 l y ev e1 e2 _ _ ?_) (image_mono e4.subset) _ ⟨z, hz, rfl⟩
        set L := (keyedBlock (ownKeys n) n κ D cuts).l
        rw [mosaicTime_ren (l := L), mosaicTime_ren (l := L)]
        set u := pull (ownKeys n (m + 1)) u
        obtain ⟨q1, -⟩ := ringCut_time hD hk.le hw L
        obtain ⟨-, q2⟩ := ringCut_time hD (Nat.succ_le_of_lt hk) hw L
        have q3 : (0:ℝ) ≤ runs.length := Nat.cast_nonneg _
        have q4 : 0 ≤ mosaicTime (u, L) (ringCut D (k + 1)) := by
          refine le_trans ?_ (ringCut_time hD (Nat.succ_le_of_lt hk) hw L).1
          have : (0:ℝ) ≤ k := Nat.cast_nonneg k
          push_cast
          exact div_nonneg (by linarith) (by positivity)
        have q5 := Nat.floor_le (mul_nonneg q3 q4)
        have q6 := Nat.lt_floor_add_one ((runs.length:ℝ) * mosaicTime (u, L) (ringCut D k))
        have q7 : mosaicTime (u, L) (ringCut D (k + 1)) - mosaicTime (u, L) (ringCut D k) ≤
            3 / (2 * D) := by
          have : (4 * ((k + 1 : ℕ) : ℝ) + 1) / (4 * D) - (4 * k - 1) / (4 * D) = 3 / (2 * D) := by
            push_cast; field_simp; ring
          linarith
        have q8 : (runs.length : ℝ) * (3 / (2 * D)) ≤ s₂ / 2 * p.scale j := by
          have h11 : 3 * B ≤ s₂ * D := by
            have := (div_lt_iff₀ hs₂).mp hDB
            linarith
          have h12 : B * (3 / (2 * D)) ≤ s₂ / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          calc (runs.length : ℝ) * (3 / (2 * D)) ≤ B * p.scale j * (3 / (2 * D)) :=
                mul_le_mul_of_nonneg_right hbd (by positivity)
            _ = B * (3 / (2 * D)) * p.scale j := by ring
            _ ≤ s₂ / 2 * p.scale j := mul_le_mul_of_nonneg_right h12 hP0.le
        have q9 : 1 ≤ s₂ / 2 * p.scale j := by
          rw [div_le_iff₀ hs₂] at h9
          linarith
        have q10 := mul_le_mul_of_nonneg_left q7 q3
        rw [mul_sub] at q10
        linarith
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
      obtain ⟨y, hy, hzy⟩ := terminal_cell hs hz
      obtain ⟨y', hy', hzy'⟩ := terminal_cell hs hz'
      cases hy.symm.trans hy'
      refine h5 _ y ?_ hy _ ⟨z, hzy, rfl⟩ _ ⟨z', hzy', rfl⟩
      -- the last cut is a time after `t`
      have hne : cuts ≠ [] := by rintro rfl; simp at hlast
      have hlen : 0 < cuts.length := List.length_pos_of_ne_nil hne
      have hlast' : cuts[cuts.length - 1]? = some (.time lo hi) := by
        rw [← List.getLast?_eq_getElem?]; exact hlast
      have hst := (hbe _ _ hlast').1
      rw [show cuts.length - 1 + 1 = cuts.length by omega] at hst
      simp only [P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at hst
      rw [show requestStep (p.finite j ω) (p.scale j) (keyedBlock (ownKeys n) n κ D cuts).q
        (u, (keyedBlock (ownKeys n) n κ D cuts).l) n t' = e cuts.length from hl, ← hst.2]
      obtain ⟨u0, u1⟩ := hu (ownKeys n 0 (cuts.length - 1))
      obtain ⟨-, hlt⟩ := hc.times _ (List.mem_of_getElem? hlast') lo hi rfl
      have hlt' : (lo:ℝ) < hi := by exact_mod_cast hlt
      have r1 : (lo:ℝ) ≤ mosaicTime (pull (ownKeys n 0) u, []) (.mark lo hi (cuts.length - 1)) := by
        simp only [mosaicTime, pull]
        nlinarith
      have hT0 := P33.peelingTime_pos h10
      have r2 := Nat.lt_floor_add_one (F05.peelingTime (p.scale j) *
        mosaicTime (pull (ownKeys n 0) u, []) (.mark lo hi (cuts.length - 1)))
      have r3 := mul_le_mul_of_nonneg_left r1 hT0.le
      have r4 : 1 ≤ F05.peelingTime (p.scale j) * (lo - t) := by
        rwa [div_le_iff₀ (by linarith)] at h8
      rw [mul_sub] at r4
      linarith

end CriticalFK.P873
