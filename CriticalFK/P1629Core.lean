import CriticalFK.P1629Supply
import CriticalFK.P1336Side
import CriticalFK.P1374Cells
import CriticalFK.P1343Limit
import CriticalFK.P1646
import CriticalFK.P1648Source
import CriticalFK.P1311Times

/-! P1629: the inner bases of a slice of a ring contain an arc of the rim behind the ring (`CoreSupply`, P1629Limits), at almost every sample. The
numbers of inner bases are balanced (`SliceBalance`), and the side of the ring of a fixed child settles (`P1336.side_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1629
open I01 S08 P873 P1153 P1374 P965

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem cast_sub {P : ℕ → ℝ} {f g : ℕ → ℕ} {a b : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 a))
    (hg : Tendsto (fun j => (g j : ℝ) / P j) atTop (𝓝 b)) (h : ∀ᶠ j in atTop, g j ≤ f j) :
    Tendsto (fun j => ((f j - g j : ℕ) : ℝ) / P j) atTop (𝓝 (a - b)) := by
  refine (hf.sub hg).congr' ?_
  filter_upwards [h] with j hj
  rw [Nat.cast_sub hj, sub_div]

theorem cast_one {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) : Tendsto (fun j => ((1 : ℕ) : ℝ) / P j) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hP

theorem lt_of_limits {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {f g : ℕ → ℕ} {a b : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 a))
    (hg : Tendsto (fun j => (g j : ℝ) / P j) atTop (𝓝 b)) (h : a < b) (K : ℕ) : ∀ᶠ j in atTop, f j + K < g j := by
  have h1 : Tendsto (fun j => (f j : ℝ) / P j + (K : ℝ) / P j) atTop (𝓝 (a + 0)) := hf.add (tendsto_const_nhds.div_atTop hP)
  rw [add_zero] at h1
  filter_upwards [h1.eventually_lt hg h, hP.eventually_gt_atTop 0] with j h2 h3
  rw [← add_div, div_lt_div_iff_of_pos_right h3] at h2
  exact_mod_cast h2

/-- The places `Q - k`, `u ≤ k < v`, contain an arc. -/
theorem arc_in (hP : Tendsto p.scale atTop atTop) {n : S12.Address} {Q u v : ℕ → ℕ} {q a b : ℝ}
    (hQ : Tendsto (fun j => (Q j : ℝ) / p.scale j) atTop (𝓝 q)) (hu : Tendsto (fun j => (u j : ℝ) / p.scale j) atTop (𝓝 a))
    (hv : Tendsto (fun j => (v j : ℝ) / p.scale j) atTop (𝓝 b)) (hab : a < b)
    (hd : ∀ᶠ j in atTop, ∃ d, finiteCaller (p.finite j ω) n = some d ∧ d.disk.boundary.length = Q j) (hvQ : ∀ᶠ j in atTop, v j ≤ Q j) :
    ∃ S, ArcAt p ω n S ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) n = some d → ∀ w ∈ S j,
      w ∈ P965.arc d.disk.boundary (fun r => (Q j - r) % Q j) (u j) (v j) := by
  have h1 := lt_of_limits hP hu hv hab 2
  refine ⟨fun j => {w | ∃ d, finiteCaller (p.finite j ω) n = some d ∧ ∃ t, Q j - v j + 1 ≤ t ∧ t < Q j - v j + 1 + (v j - (u j + 1)) ∧
    d.disk.boundary[t]? = some w}, ⟨fun j => Q j - v j + 1, fun j => v j - (u j + 1), q - b, b - a, by linarith, ?_, ?_, ?_⟩, ?_⟩
  · have := (cast_sub hQ hv hvQ).add (cast_one hP)
    rw [add_zero] at this
    exact this.congr fun j => by push_cast; ring
  · have h2 : Tendsto (fun j => ((u j + 1 : ℕ) : ℝ) / p.scale j) atTop (𝓝 a) := by
      have := hu.add (cast_one hP)
      rw [add_zero] at this
      exact this.congr fun j => by push_cast; ring
    exact cast_sub hv h2 (h1.mono fun j h => by omega)
  · filter_upwards [hd, hvQ, h1] with j ⟨d, h2, h3⟩ h4 h5
    refine ⟨d, h2, by omega, ?_⟩
    ext w
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨d', h6, h7⟩
      cases h2.symm.trans h6
      exact h7
    · exact fun h => ⟨d, h2, h⟩
  · filter_upwards [hvQ, h1] with j h4 h5 d hd w ⟨d', h6, t, t1, t2, t3⟩
    cases hd.symm.trans h6
    unfold P965.arc
    refine List.mem_map.2 ⟨Q j - t, List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩
    have : (Q j - (Q j - t)) % Q j = t := by rw [Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [this, t3]; rfl

theorem ceil_limit {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {R : ℕ → ℕ} {ρ α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun j => (R j : ℝ) / P j) atTop (𝓝 ρ)) :
    Tendsto (fun j => ((⌈α * R j⌉₊ : ℕ) : ℝ) / P j) atTop (𝓝 (α * ρ)) := by
  have h1 := (h.const_mul α)
  have h2 := h1.add (cast_one hP)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hj).2 (Nat.le_ceil _)
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [← mul_div_assoc, ← add_div]
    refine (div_le_div_iff_of_pos_right hj).2 ?_
    have := Nat.ceil_lt_add_one (mul_nonneg hα (Nat.cast_nonneg (R j)))
    push_cast; exact this.le

theorem floor_limit {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {R : ℕ → ℕ} {ρ α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun j => (R j : ℝ) / P j) atTop (𝓝 ρ)) :
    Tendsto (fun j => ((⌊α * R j⌋₊ : ℕ) : ℝ) / P j) atTop (𝓝 (α * ρ)) := by
  have h1 := (h.const_mul α)
  have h2 := h1.sub (cast_one hP)
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [← mul_div_assoc, ← sub_div]
    refine (div_le_div_iff_of_pos_right hj).2 ?_
    have := Nat.lt_floor_add_one (α * (R j : ℝ))
    push_cast; linarith
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hj).2 (Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg _)))

/-- Two numbers which are close in the unit of the scale have the same limit. -/
theorem close_limit {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {f g : ℕ → ℕ} {a : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 a))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |(g j : ℝ) - f j| < ε * P j) : Tendsto (fun j => (g j : ℝ) / P j) atTop (𝓝 a) := by
  have h1 : Tendsto (fun j => ((g j : ℝ) - f j) / P j) atTop (𝓝 0) := by
    refine P1311.tendsto_of_close fun ε hε => ?_
    filter_upwards [h ε hε, hP.eventually_gt_atTop 0] with j h2 h3
    rw [sub_zero, abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact h2.le
  have h2 := hf.add h1
  rw [add_zero] at h2
  exact h2.congr fun j => by ring

theorem ceil_le_nat {α : ℝ} (h1 : α ≤ 1) (R : ℕ) : ⌈α * R⌉₊ ≤ R :=
  Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)

theorem floor_le_nat {α : ℝ} (h1 : α ≤ 1) (R : ℕ) : ⌊α * R⌋₊ ≤ R :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)

/-- The central ring. -/
theorem core_central (g : Base p ω) (hS : SliceBalance p ω) (hcut : ∀ j, ∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair)
    {α β : ℝ} (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1) :
    ∃ S, ArcAt p ω [0] S ∧ ∀ᶠ j in atTop, ∀ v ∈ S j, v ∈ ((centralPanel (p.finite j ω)).interface
      ⌈α * palmBlue (p.finite j ω)⌉₊ ⌊β * palmBlue (p.finite j ω)⌋₊ false).map Prod.fst := by
  have hP := g.scale
  have hb := g.blue
  have hL := g.len
  set L := (p.limit ω).perimeter []
  have inn : ∀ {o : ℕ → ℕ} {a : ℝ}, (∀ j, o j ≤ palmBlue (p.finite j ω)) → Tendsto (fun j => (o j : ℝ) / p.scale j) atTop (𝓝 a) →
      Tendsto (fun j => ((innerBefore (centralPanel (p.finite j ω)) (o j) : ℕ) : ℝ) / p.scale j) atTop (𝓝 a) := by
    intro o a ho ha
    refine close_limit hP ha fun ε hε => ?_
    filter_upwards [(hS ε hε).1] with j h2
    obtain ⟨pair, hpair⟩ := hcut j
    have h3 := h2 0 (o j) (Nat.zero_le _) (ho j)
    rw [P1681.inner_central hpair (ho j)] at h3
    push_cast at h3
    convert h3 using 2; ring
  have h2 := inn (fun j => ceil_le_nat (hab.le.trans h1) _) (ceil_limit hP h0 hb)
  have h3 := inn (fun j => floor_le_nat h1 _) (floor_limit hP (h0.trans hab.le) hb)
  have h4 := inn (fun j => le_rfl) hb
  have hB : ∀ᶠ j in atTop, 0 < palmBlue (p.finite j ω) := by
    filter_upwards [hb.eventually_const_lt hL] with j hj
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h] at hj; simp at hj
  have h5 : Tendsto (fun j => ((palmRed (p.finite j ω) : ℕ) : ℝ) / p.scale j) atTop (𝓝 L) := by
    refine h4.congr' ?_
    filter_upwards [hB] with j hj
    obtain ⟨pair, hpair⟩ := hcut j
    rw [(P1646.Gap5_of.1 _ pair hpair).2 hj]
  obtain ⟨S, s1, s2⟩ := arc_in (n := [0]) (ω := ω) hP h5 h2 h3 (mul_lt_mul_of_pos_right hab hL)
    (.of_forall fun j => by
      obtain ⟨pair, hpair⟩ := hcut j
      refine ⟨_, by unfold finiteCaller; rw [hpair]; rfl, ?_⟩
      rw [P656.boundary_length]
      exact (P874.central_split _ hpair).2.2.1)
    (by
      filter_upwards [hB] with j hj
      obtain ⟨pair, hpair⟩ := hcut j
      rw [← (P1646.Gap5_of.1 _ pair hpair).2 hj]
      exact P1648.inner_mono _ (floor_le_nat h1 _))
  refine ⟨S, s1, ?_⟩
  filter_upwards [s2, lt_of_limits hP (ceil_limit hP h0 hb) (floor_limit hP (h0.trans hab.le) hb) (mul_lt_mul_of_pos_right hab hL) 0]
    with j h6 h7 v hv
  obtain ⟨pair, hpair⟩ := hcut j
  rw [((P1646.Gap5_of.1 _ pair hpair).1 _ _ (by omega) (floor_le_nat h1 _)).2]
  exact h6 _ (by unfold finiteCaller; rw [hpair]; rfl) v hv

/-- The two sides of a slice of a caller's ring, on the rim of the child. -/
theorem face_inner {x : PalmSample} {a : S12.Address} {l : ℕ} {z e s runs} (hz : requestState x a l = some z)
    (he : (requestTrace x a)[l]? = some e) (hs : e.step = .face s runs) (lo hi : ℕ) (h1 : lo ≤ runs.length) (h2 : hi ≤ runs.length) :
    ((facePanel x.2.1 z e).interface lo hi false).map Prod.fst =
      if s = .left then P965.arc e.child.boundary (fun r => (runs.sum - r) % runs.sum) (runs.take lo).sum (runs.take hi).sum
      else P965.arc e.child.boundary (fun r => (runs.sum - r) % runs.sum) (runs.sum - (runs.take hi).sum) (runs.sum - (runs.take lo).sum) := by
  have hv := (request_fair hz he).1
  have hF := P1172.event_face hv hs
  obtain ⟨ρ, hρ, H⟩ := P1646.face_ring hv.1.1 hs hF (P874.valid_pos hv.1)
  have hf : ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f := by
    obtain ⟨-, -, -, f, h1, h2, h3, -⟩ := hF
    exact ⟨f, h1, h2, h3⟩
  rw [H.inner lo hi, P1681.inner_face hs hf h1, P1681.inner_face hs hf h2]
  cases s <;> rfl

/-- **The ring behind a fixed child**: its step, its side, its length. -/
theorem ring_of_child (g : Base p ω) {a : S12.Address} {i : ℕ} (ha : Present p ω a) (hc : Present p ω (child a i)) (hK : Kid p ω true a i) :
    ∃ (I : ℕ → ℕ) (s : F14.Side) (R : ℕ → List ℕ) (ρ : ℝ), 0 < ρ ∧ Tendsto (fun j => ((R j).length : ℝ) / p.scale j) atTop (𝓝 ρ) ∧
      ∀ᶠ j in atTop, ∃ c e, finiteCaller (p.finite j ω) a = some c ∧ (requestTrace (p.finite j ω) a)[I j]? = some e ∧ e.step = .face s (R j) ∧
        finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1 := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hc
  obtain ⟨f, ε, r, η, hε, -, hR⟩ := g.req a i (call_ev g hw).frequently
  obtain ⟨I, τ, -, hG, hI, hsel⟩ := jump_selected g hv hε (f := f) (r := r) (hR.frequently.mono fun j ⟨_, s, _, _, h, _⟩ => by rw [h]; rfl)
  obtain ⟨s, hs⟩ := P1336.side_ev g hv hG hI
  have hP := g.scale
  have hG' := abs_pos.2 hG
  have key : ∀ᶠ j in atTop, ∃ (R : List ℕ) (c : _) (e : _), finiteCaller (p.finite j ω) a = some c ∧ (requestTrace (p.finite j ω) a)[I j]? = some e ∧
      e.step = .face s R ∧ finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1 := by
    filter_upwards [hR, hsel, hs, hK, hI.size g hv (half_pos hG'), g.ring a (|G (path v) τ| / 4) (by positivity), hP.eventually_gt_atTop 0]
      with j ⟨_, l, e, c, a1, a2, a3, a4⟩ b1 b2 ⟨l', e', c', d1, d2, d3, d4⟩ b3 b4 b5
    cases a1.symm.trans b1
    cases a3.symm.trans d1
    have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, a3]
    have hpos : 0 < e.child.filling.1 := by
      have h1 := (P1153.child_size (x := (p.finite j ω).2.1) (c := c) (ht ▸ List.mem_of_getElem? a2)
        (δ := |G (path v) τ| / 4 * p.scale j) (by positivity) (b4 e (List.mem_of_getElem? a2))).2
      have h2 := (abs_le.1 (b3 e a2)).1
      have h3 : |G (path v) τ| / 2 ≤ (stepSize e.step : ℝ) / p.scale j := by linarith
      rw [le_div_iff₀ b5] at h3
      have h4 := mul_pos hG' b5
      have : (0 : ℝ) < e.child.filling.1 := by nlinarith
      exact_mod_cast this
    obtain rfl := P1153.step_unique (ht ▸ a2) (ht ▸ d2) hpos (Option.some.inj (a4.symm.trans d3))
    cases a2.symm.trans d2
    obtain ⟨s', R, hs'⟩ := d4.2 rfl
    have h5 := b2 e a2
    rw [hs'] at h5
    obtain rfl : s' = s := h5
    exact ⟨R, c, e, a3, a2, hs', a4, hpos⟩
  obtain ⟨R, hRR⟩ := key.choice
  refine ⟨I, s, R, |G (path v) τ|, hG', ?_, hRR⟩
  have h1 : Tendsto (fun j => ((max (R j).length (R j).sum : ℕ) : ℝ) / p.scale j) atTop (𝓝 |G (path v) τ|) := by
    refine P1311.tendsto_of_close fun ε hε => ?_
    filter_upwards [hRR, hI.size g hv hε] with j ⟨c, e, _, h1, h2, _⟩ h3
    have := h3 e h1
    rwa [h2] at this
  refine close_limit hP h1 fun ε hε => ?_
  filter_upwards [hRR, g.ring a ε hε] with j ⟨c, e, _, h1, h2, _⟩ h3
  have h4 := h3 e (List.mem_of_getElem? h1) s _ h2
  rcases le_total (R j).length (R j).sum with h | h
  · rwa [max_eq_right h]
  · rw [max_eq_left h, sub_self, abs_zero]
    exact (abs_nonneg _).trans_lt h4

theorem take_le (R : List ℕ) (o : ℕ) : (R.take o).sum ≤ R.sum := by
  conv_rhs => rw [← List.take_append_drop o R, List.sum_append]
  exact Nat.le_add_right _ _

/-- The ring of a caller. -/
theorem core_ring (g : Base p ω) (hS : SliceBalance p ω) {α β : ℝ} (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1)
    {a : S12.Address} {i : ℕ} (ha : Present p ω a) (hc : Present p ω (child a i)) (hK : Kid p ω true a i) :
    ∃ S, ArcAt p ω (child a i) S ∧ ∀ᶠ j in atTop,
      ∀ l z e c side runs, finiteCaller (p.finite j ω) a = some c → requestState (p.finite j ω) a l = some z →
        (requestTrace (p.finite j ω) a)[l]? = some e → e.step = .face side runs →
        finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) →
        ∀ v ∈ S j, v ∈ ((facePanel (p.finite j ω).2.1 z e).interface ⌈α * runs.length⌉₊ ⌊β * runs.length⌋₊ false).map Prod.fst := by
  obtain ⟨I, s, R, ρ, hρ, hR, H⟩ := ring_of_child g ha hc hK
  have hP := g.scale
  have inn : ∀ {o : ℕ → ℕ} {b : ℝ}, (∀ j, o j ≤ (R j).length) → Tendsto (fun j => (o j : ℝ) / p.scale j) atTop (𝓝 b) →
      Tendsto (fun j => ((((R j).take (o j)).sum : ℕ) : ℝ) / p.scale j) atTop (𝓝 b) := by
    intro o b ho hb
    refine close_limit hP hb fun ε hε => ?_
    filter_upwards [(hS ε hε).2 a, H] with j h2 ⟨c, e, _, h3, h4, _⟩
    have h5 := h2 e (List.mem_of_getElem? h3) s _ h4 0 (o j) (Nat.zero_le _) (ho j)
    simpa using h5
  have h2 := inn (fun j => ceil_le_nat (hab.le.trans h1) _) (ceil_limit hP h0 hR)
  have h3 := inn (fun j => floor_le_nat h1 _) (floor_limit hP (h0.trans hab.le) hR)
  have h4 := inn (fun j => le_rfl) hR
  simp only [List.take_length] at h4
  have hlt := mul_lt_mul_of_pos_right hab hρ
  have hd : ∀ᶠ j in atTop, ∃ d, finiteCaller (p.finite j ω) (child a i) = some d ∧ d.disk.boundary.length = (R j).sum := by
    filter_upwards [H] with j ⟨c, e, k1, k2, k3, k4, _⟩
    have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, k1]
    refine ⟨_, k4, ?_⟩
    rw [P656.boundary_length, P505.detachedCaller_disk]
    exact ((P1153.child_length (ht ▸ List.mem_of_getElem? k2)).2 _ _ k3).symm
  have fin : ∀ (u v : ℕ → ℕ) (S : ℕ → Set ℕ), (∀ j, u j = if s = .left then ((R j).take ⌈α * (R j).length⌉₊).sum else (R j).sum - ((R j).take ⌊β * (R j).length⌋₊).sum) →
      (∀ j, v j = if s = .left then ((R j).take ⌊β * (R j).length⌋₊).sum else (R j).sum - ((R j).take ⌈α * (R j).length⌉₊).sum) →
      (∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) (child a i) = some d → ∀ w ∈ S j,
        w ∈ P965.arc d.disk.boundary (fun r => ((R j).sum - r) % (R j).sum) (u j) (v j)) → ∀ᶠ j in atTop,
      ∀ l z e c side runs, finiteCaller (p.finite j ω) a = some c → requestState (p.finite j ω) a l = some z →
        (requestTrace (p.finite j ω) a)[l]? = some e → e.step = .face side runs →
        finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) →
        ∀ v ∈ S j, v ∈ ((facePanel (p.finite j ω).2.1 z e).interface ⌈α * runs.length⌉₊ ⌊β * runs.length⌋₊ false).map Prod.fst := by
    intro u v S hu hv hw
    filter_upwards [H, hw] with j ⟨c, e, k1, k2, k3, k4, k5⟩ k6 l z e' c' side runs m1 m2 m3 m4 m5 w hwS
    cases k1.symm.trans m1
    have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, k1]
    obtain rfl := P1153.step_unique (ht ▸ k2) (ht ▸ m3) k5 (Option.some.inj (k4.symm.trans m5))
    cases k2.symm.trans m3
    cases k3.symm.trans m4
    rw [face_inner m2 m3 m4 _ _ (ceil_le_nat (hab.le.trans h1) _) (floor_le_nat h1 _)]
    have := k6 _ k4 w hwS
    rw [P505.detachedCaller_disk, hu, hv] at this
    split_ifs at this ⊢ <;> exact this
  have le1 : ∀ᶠ j in atTop, ((R j).take ⌊β * (R j).length⌋₊).sum ≤ (R j).sum := .of_forall fun j => take_le _ _
  have le2 : ∀ᶠ j in atTop, ((R j).take ⌈α * (R j).length⌉₊).sum ≤ (R j).sum := .of_forall fun j => take_le _ _
  by_cases hs : s = .left
  · obtain ⟨S, s1, s2⟩ := arc_in hP h4 h2 h3 hlt hd le1
    exact ⟨S, s1, fin _ _ S (fun j => by rw [ite_eq_left hs]) (fun j => by rw [ite_eq_left hs]) s2⟩
  · obtain ⟨S, s1, s2⟩ := arc_in hP h4 (cast_sub h4 h3 le1) (cast_sub h4 h2 le2) (by linarith) hd (.of_forall fun j => Nat.sub_le _ _)
    exact ⟨S, s1, fin _ _ S (fun j => by rw [ite_eq_right hs]) (fun j => by rw [ite_eq_right hs]) s2⟩

/-- **The core of the slices.** -/
theorem coreSupply_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) : ∀ᵐ ω ∂p.law, CoreSupply p ω := by
  have hs : ∀ᵐ ω ∂p.law, Sample p ω := by
    rcases hp with h | ⟨n, h, hm⟩
    · exact (supplies (.inl h.1) h.2).mono fun _ h => h.1
    · exact (supplies (.inr ⟨n, h⟩) hm).mono fun _ h => h.1
  filter_upwards [hp.base hT hF, hp.mesh, hs] with ω g h s
  have hS : SliceBalance p ω := h.2.2.2.2
  exact fun α β h0 hab h1 => ⟨core_central g hS (fun j => (s.cut j).1) h0 hab h1, fun a i ha hc hK => core_ring g hS h0 hab h1 ha hc hK⟩

end CriticalFK.P1629
#print axioms CriticalFK.P1629.coreSupply_of
