import CriticalFK.P1867One

/-! P2071: slices of a ring move little with their two ends, at every place of the ends (`RingRun.near`): short slices are small and the labels
are dense. So the limit of a chunk stays away from a compact set if its ends move a little (`ring_away`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2071
open I01 P1823 P1377 P1867 P1819 P1311
open P560 (labelAt)
open P1480 (turnTo finite_net slice_point slice_mono)
open P1481 (FaceLike)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
variable {b : S12.Address} {left : Bool} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)}

theorem run_move (H : RingRun p ω b left ρ R) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (huv : u < v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u' v' : ℝ, |u' - u| < δ → |v' - v| < δ → ∀ᶠ j in atTop,
      ∀ z ∈ p.placement ω j '' (R j).slice ⌊((R j).outer : ℝ) * u'⌋₊ ⌊((R j).outer : ℝ) * v'⌋₊,
        ∃ w ∈ p.placement ω j '' (R j).slice ⌊((R j).outer : ℝ) * u⌋₊ ⌊((R j).outer : ℝ) * v⌋₊, dist z w < ε := by
  have hO := H.outer_top
  have hO0 := hO.eventually_gt_atTop 0
  have fl : ∀ W : ℝ, 0 ≤ W → Tendsto (fun j => (⌊((R j).outer : ℝ) * W⌋₊ : ℝ) / (R j).outer) atTop (𝓝 W) := by
    intro W hW
    have h := P1311.floor_limit hO (y := fun j => ((R j).outer : ℝ) * W) (l := W)
      (tendsto_const_nhds.congr' (hO0.mono fun j hj => by field_simp))
    rwa [max_eq_left hW] at h
  have hlo := fl u hu
  have hhi := fl v (hu.trans huv.le)
  set w := min v 1 with hw
  have huw : u < w := lt_min huv hu1
  have hw1 : w ≤ 1 := min_le_right _ _
  have hwv : w ≤ v := min_le_left _ _
  have inside : ∀ n, turnTo left (labelAt (p.limit ω).tree b n) ∈ Ioo u w → labelAt (p.limit ω).tree b n ∈ Ioo (0 : ℝ) 1 := by
    rintro n ⟨h1, h2⟩
    cases left <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] at h1 h2 <;> constructor <;> linarith
  -- a label inside sits in the slice, near to its place
  have seat : ∀ n, turnTo left (labelAt (p.limit ω).tree b n) ∈ Ioo u w → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ o < (R j).outer,
      |(o : ℝ) / (R j).outer - turnTo left (labelAt (p.limit ω).tree b n)| < δ ∧ ⌊((R j).outer : ℝ) * u⌋₊ ≤ o ∧ o < ⌊((R j).outer : ℝ) * v⌋₊ ∧
      listEdge (p.finite j ω) b n ⊆ (R j).slice o (o + 1) ∧ (listEdge (p.finite j ω) b n).Nonempty := by
    intro n hn δ hδ
    obtain ⟨h1, h2⟩ := hn
    set Y := turnTo left (labelAt (p.limit ω).tree b n)
    have hd : 0 < min δ (min ((Y - u) / 2) ((w - Y) / 2)) := lt_min hδ (lt_min (by linarith) (by linarith))
    filter_upwards [H.entry n (inside n ⟨h1, h2⟩) _ hd, hlo.eventually_lt_const (show u < (u + Y) / 2 by linarith),
      hhi.eventually_const_lt (show (Y + w) / 2 < v by linarith), hO0] with j ⟨o, o1, o2, o3, o4⟩ g1 g2 g3
    obtain ⟨k1, k2⟩ := lt_min_iff.1 o2
    obtain ⟨k2, k3⟩ := lt_min_iff.1 k2
    have k2 := (abs_lt.1 k2).1
    have k3 := (abs_lt.1 k3).2
    refine ⟨o, o1, k1, ?_, ?_, o3, o4⟩
    · have : (⌊((R j).outer : ℝ) * u⌋₊ : ℝ) / (R j).outer < o / (R j).outer := by linarith
      rw [div_lt_div_iff_of_pos_right g3] at this
      exact_mod_cast this.le
    · have : (o : ℝ) / (R j).outer < ⌊((R j).outer : ℝ) * v⌋₊ / (R j).outer := by linarith
      rw [div_lt_div_iff_of_pos_right g3] at this
      exact_mod_cast this
  obtain ⟨s, hs, hm⟩ := H.mesh ε hε
  have hρ := H.pos
  set h := s / (12 * ρ) with hh
  have hhp : 0 < h := by positivity
  obtain ⟨F, hF1, hF2⟩ := finite_net huw hhp (fun n => turnTo left (labelAt (p.limit ω).tree b n)) (fun c d h1 h2 h3 => by
    cases left
    · obtain ⟨n, hn⟩ := H.dense c d (hu.trans h1) h2 (h3.trans hw1)
      exact ⟨n, hn⟩
    · obtain ⟨n, h4, h5⟩ := H.dense (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)
      exact ⟨n, by simp only [turnTo, ite_true]; constructor <;> linarith⟩)
  refine ⟨h / 2, by positivity, fun u' v' hu' hv' => ?_⟩
  filter_upwards [(Finset.eventually_all F).2 fun n hn => seat n (hF1 n hn) h hhp, hm, H.base, hO.eventually_gt_atTop (2 / h), hO0,
      H.outer.eventually_lt_const (show ρ < 2 * ρ by linarith), H.scale.eventually_gt_atTop (4 / s), H.scale.eventually_gt_atTop 0]
      with j g1 g3 g4 g5 g7 g8 g9 g10 z hz
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨o, o1, o2, hzo⟩ := slice_point hz
  have o3 : o < (R j).outer := by
    obtain ⟨t, ⟨i, i1, i2, -⟩, -⟩ := mem_iUnion₂.1 hzo
    have := g4 i; omega
  have g6 : 1 / ((R j).outer : ℝ) < h / 2 := by
    rw [div_lt_iff₀ g7]; rw [div_lt_iff₀ hhp] at g5; linarith
  rw [abs_lt] at hu' hv'
  have c1 : u - h < (o : ℝ) / (R j).outer := by
    have h1 : ((R j).outer : ℝ) * u' < o + 1 := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ o1)
    have h2 : u' < (o : ℝ) / (R j).outer + 1 / (R j).outer := by rw [← add_div, lt_div_iff₀ g7]; linarith
    linarith [hu'.1]
  have c2 : (o : ℝ) / (R j).outer < v + h := by
    have h1 : (o : ℝ) < ((R j).outer : ℝ) * v' := Nat.lt_of_lt_floor o2
    have h2 : (o : ℝ) / (R j).outer < v' := by rw [div_lt_iff₀ g7]; linarith
    linarith [hv'.2]
  have c3 : (o : ℝ) / (R j).outer < 1 := (div_lt_one g7).2 (by exact_mod_cast o3)
  have c4 : (o : ℝ) / (R j).outer < w + h := by
    rcases min_choice v 1 with k | k <;> rw [hw, k] <;> linarith
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ Icc u w, |(o : ℝ) / (R j).outer - c| < h := by
    rcases lt_or_ge ((o : ℝ) / (R j).outer) u with k | k
    · exact ⟨u, ⟨le_rfl, huw.le⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · rcases lt_or_ge w ((o : ℝ) / (R j).outer) with k' | k'
      · exact ⟨w, ⟨huw.le, le_rfl⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨_, ⟨k, k'⟩, by simpa using hhp⟩
  obtain ⟨n, hn, hn'⟩ := hF2 c hc
  obtain ⟨o', p1, p2, p3, p4, p5, y, hy⟩ := g1 n hn
  refine ⟨_, mem_image_of_mem _ (slice_mono p3 (Nat.succ_le_of_lt p4) (p5 hy)), ?_⟩
  have d1 : |(o : ℝ) - o'| < 3 * h * (R j).outer := by
    have d0 : |((o : ℝ) - o') / (R j).outer| < 3 * h := by
      rw [sub_div, abs_lt]
      rw [abs_lt] at hc' hn' p2
      constructor <;> linarith [hc'.1, hc'.2, hn'.1, hn'.2, p2.1, p2.2]
    rwa [abs_div, abs_of_pos g7, div_lt_iff₀ g7] at d0
  have d2 : 3 * h * ((R j).outer : ℝ) ≤ s * p.scale j / 2 := by
    rw [div_lt_iff₀ g10] at g8
    calc 3 * h * ((R j).outer : ℝ) ≤ 3 * h * (2 * ρ * p.scale j) := by gcongr
      _ = s * p.scale j / 2 := by rw [hh]; field_simp; ring
  have d3 : 2 < s * p.scale j / 2 := by rw [div_lt_iff₀ hs] at g9; linarith
  refine g3 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (slice_mono (min_le_left _ _) (by omega) hzo)) _
    (mem_image_of_mem _ (slice_mono (min_le_right _ _) (by omega) (p5 hy)))
  push_cast
  rcases le_total (o : ℝ) o' with k | k
  · rw [min_eq_left k, max_eq_right k]; rw [abs_of_nonpos (by linarith)] at d1; linarith
  · rw [min_eq_right k, max_eq_left k]; rw [abs_of_nonneg (by linarith)] at d1; linarith

/-- The same if the first slices are not empty. -/
theorem run_near (H : RingRun p ω b left ρ R) {u v : ℝ} (hu : 0 ≤ u)
    (hne : ∃ᶠ j in atTop, ((R j).slice ⌊((R j).outer : ℝ) * u⌋₊ ⌊((R j).outer : ℝ) * v⌋₊).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u' v' : ℝ, |u' - u| < δ → |v' - v| < δ → ∀ᶠ j in atTop,
      ∀ z ∈ p.placement ω j '' (R j).slice ⌊((R j).outer : ℝ) * u'⌋₊ ⌊((R j).outer : ℝ) * v'⌋₊,
        ∃ w ∈ p.placement ω j '' (R j).slice ⌊((R j).outer : ℝ) * u⌋₊ ⌊((R j).outer : ℝ) * v⌋₊, dist z w < ε := by
  obtain ⟨j, ⟨y, hy⟩, hb⟩ := (hne.and_eventually H.base).exists
  obtain ⟨t, ⟨i, i1, i2, -⟩, -⟩ := mem_iUnion₂.1 hy
  have h3 := hb i
  refine run_move H hu ?_ (lt_of_floor (Nat.cast_nonneg _) (i1.trans_lt i2)) hε
  by_contra hn
  have h4 : (R j).outer ≤ ⌊((R j).outer : ℝ) * u⌋₊ := Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (not_lt.1 hn))
  omega

/-! ## Requests -/

/-- The cell of a chunk, for any seeds with the ranks of a valid choice. -/
theorem chunk_cell {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m m₁ : MosaicMarks} (h2 : m.2 = m₁.2) {i : ℕ} {n : S12.Address} {κ : ℚ} {t u : MosaicTime}
    (hv : (readMosaicPiece x P q m₁ i (.chunk n κ t u)).Valid P q m₁) : (readMosaicPiece x P q m i (.chunk n κ t u)).cell =
      (readMosaicPiece x P q m₁ i (.chunk n κ t u)).panel.slice
        ⌊((readMosaicPiece x P q m₁ i (.chunk n κ t u)).panel.outer : ℝ) * mosaicTime m t⌋₊
        ⌊((readMosaicPiece x P q m₁ i (.chunk n κ t u)).panel.outer : ℝ) * mosaicTime m u⌋₊ := by
  obtain ⟨-, -, -, k, z, e, s, runs, q1, q2, q3, q4, q5, q6, -⟩ := P1481.face_read (.inr ⟨t, u, rfl⟩) hv
  rw [q6, q5]
  have hj : mosaicJump x n P κ true (m.2[i]?.getD 0) = some (k, e) := by rw [h2]; simp [mosaicJump, q1, q3]
  simp only [MosaicPiece.cell, MosaicPiece.panel, readMosaicPiece, MosaicRequest.address, hj, q2, q4, List.head?_cons]

/-- Requests which cut a ring at two times. -/
def Slice : MosaicRequest → Prop
  | .chunk _ _ _ _ | .central _ _ => True
  | _ => False

theorem interior_nonneg {m : MosaicMarks} {t : MosaicTime} (h : t.Interior m) : 0 ≤ mosaicTime m t := by
  cases t with
  | mark lo hi k => exact h.1.trans h.2.2.1.le
  | _ => simp [mosaicTime]

/-- **A slice stays near if its ends move little.** m₁ is one choice for which everything is valid. -/
theorem slice_near {m₁ m₀ : MosaicMarks} {h : ℕ} (S : Seen p ω) (g : Fit p ω m₁) (hl : Legal p ω m₁ h) (h2 : m₀.2 = m₁.2) {i : ℕ} {r : MosaicRequest}
    (hr : (mosaicRequests h)[i]? = some r) (hs : Slice r) (hb : ∀ t ∈ r.times, t.Interior m₀)
    (hne : ∃ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m₀ i r).cell.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ m : MosaicMarks, m.2 = m₁.2 → (∀ t ∈ r.times, |mosaicTime m t - mosaicTime m₀ t| < δ) → ∀ᶠ j in atTop,
      ∀ z ∈ p.placement ω j '' (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell,
        ∃ w ∈ p.placement ω j '' (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m₀ i r).cell, dist z w < ε := by
  cases r with
  | chunk n κ t u =>
    obtain ⟨a, d, ρ, h1, -, h3, h4⟩ := child_ev g hl hr (.inr ⟨t, u, rfl⟩)
    have hrun := S.face_run h1 h4 h3
    have hv := hl.at hr
    obtain ⟨δ, hδ, H⟩ := run_near hrun (interior_nonneg (hb t (by simp [MosaicRequest.times])))
      ((hne.and_eventually hv).mono fun j ⟨k1, k2⟩ => by rw [chunk_cell h2 k2] at k1; exact k1) hε
    refine ⟨δ, hδ, fun m hm ht => ?_⟩
    filter_upwards [H _ _ (ht t (by simp [MosaicRequest.times])) (ht u (by simp [MosaicRequest.times])), hv] with j k1 k2
    rw [chunk_cell hm k2, chunk_cell h2 k2]
    exact k1
  | central t u =>
    have hblue : ∀ᶠ j in atTop, (centralPanel (p.finite j ω)).outer = palmBlue (p.finite j ω) := by
      filter_upwards [S.typ.conv.caller []] with j ⟨c, hc, _⟩
      unfold finiteCaller at hc
      obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
      exact outer_blue h1
    have e : ∀ m : MosaicMarks, ∀ j, (centralPanel (p.finite j ω)).outer = palmBlue (p.finite j ω) →
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.central t u)).cell = (centralPanel (p.finite j ω)).slice
          ⌊((centralPanel (p.finite j ω)).outer : ℝ) * mosaicTime m t⌋₊ ⌊((centralPanel (p.finite j ω)).outer : ℝ) * mosaicTime m u⌋₊ :=
      fun m j hj => by rw [hj]; rfl
    obtain ⟨δ, hδ, H⟩ := run_near S.central_run (interior_nonneg (hb t (by simp [MosaicRequest.times])))
      ((hne.and_eventually hblue).mono fun j ⟨k1, k2⟩ => by rw [e m₀ j k2] at k1; exact k1) hε
    refine ⟨δ, hδ, fun m hm ht => ?_⟩
    filter_upwards [H _ _ (ht t (by simp [MosaicRequest.times])) (ht u (by simp [MosaicRequest.times])), hblue] with j k1 k2
    rw [e m j k2, e m₀ j k2]
    exact k1
  | _ => exact hs.elim

/-- Every slice of a valid request has a triangle. -/
theorem slice_nonempty {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hs : Slice r)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : (readMosaicPiece x P q m i r).cell.Nonempty := by
  cases r with
  | chunk n κ t u =>
    obtain ⟨-, ⟨c, hc⟩, ⟨-, -, h1⟩, k, z, e, side, runs, q1, q2, q3, q4, q5, -, q7⟩ := P1481.face_read (.inr ⟨t, u, rfl⟩) hv
    obtain ⟨z', k1, k2, k3, -⟩ := P872.step_data hc q3
    cases q2.symm.trans k1
    have hj : mosaicJump x n P κ true (m.2[i]?.getD 0) = some (k, e) := by simp [mosaicJump, q1, q3]
    have h4 := (P865.chunk_valid hv).1
    simp only [readMosaicPiece, MosaicRequest.address, hj, q4] at h4
    have h5 : ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ≤ runs.length := by
      refine Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
    obtain ⟨t', ht'⟩ := P865.ring_letter k2 k3 q4 (h4.trans_le h5)
    rw [q7, q5]
    exact ⟨_, P865.slice_mono _ le_rfl h4 (ht' (mem_range_self (ST1.triangleCorner 0)))⟩
  | central t u =>
    obtain ⟨-, h1, -, -, -, -, -, -, -, h5, h6⟩ := hv
    change (mosaicState x [] 0).isSome at h1
    obtain ⟨pair, hp⟩ : ∃ pair, embeddedCut (markedLoop x) = some pair := by
      cases hc : embeddedCut (markedLoop x) with
      | none => simp [mosaicState, mosaicCaller, hc] at h1
      | some pair => exact ⟨pair, rfl⟩
    obtain ⟨-, -, h7, h8⟩ := P865.central_panel hp
    obtain ⟨i', hi'⟩ := h7 _ (h5.trans_le h6)
    obtain ⟨u', hu', -⟩ := h8 i'
    exact ⟨_, mem_iUnion₂.2 ⟨u', ⟨i', hi'.ge, hi'.trans_lt h5, u', hu', rfl⟩, mem_range_self (ST1.triangleCorner 0)⟩⟩
  | _ => exact hs.elim

end CriticalFK.P2071
#print axioms CriticalFK.P2071.slice_near
#print axioms CriticalFK.P2071.slice_nonempty
