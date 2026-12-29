import CriticalFK.P1877Defs

/-! P1951: the cores of the two tubes (for `P1877.Gap1`): an arc of the circle of radius r₁ < 2, the way after its last time at this
radius, and a closed ball around its end. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P1951
open P1877

/-- A strict upper bound on a compact set can be improved. -/
theorem bound_lt {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ x ∈ K, f x < a) : ∃ r < a, ∀ x ∈ K, f x ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨a - 1, by linarith, by simp⟩
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne hf.continuousOn
    exact ⟨f x, h x hx, fun y hy => hm hy⟩

/-- The arc {‖w‖ = r, dist w x ≤ s} is compact and connected: it is the radial image of a convex set. -/
theorem arc_connected {x : ℂ} (hx : ‖x‖ = 2) {r s : ℝ} (hr : 1 < r) (hr2 : r < 2) (hs : 2 - r ≤ s) (hs1 : s < 1) :
    IsConnected {w : ℂ | ‖w‖ = r ∧ dist w x ≤ s} := by
  have key (w : ℂ) (hw : ‖w‖ = r) : dist w x ^ 2 = r ^ 2 + 4 - 2 * inner ℝ x w := by
    rw [dist_eq_norm, norm_sub_sq_real, hw, hx, real_inner_comm]; ring
  let a : ℝ := (r ^ 2 + 4 - s ^ 2) / 2
  have ha : 0 < a := by
    have : 0 < s := by linarith
    simp only [a]; nlinarith
  have mem (w : ℂ) (hw : ‖w‖ = r) : dist w x ≤ s ↔ a ≤ inner ℝ x w := by
    have h := key w hw
    have hd : (0:ℝ) ≤ dist w x := dist_nonneg
    have : 0 < s := by linarith
    simp only [a]
    constructor
    · intro h1; nlinarith
    · intro h1; nlinarith
  let B : Set ℂ := Metric.closedBall 0 r ∩ {w | a ≤ inner ℝ x w}
  have hB : Convex ℝ B := (convex_closedBall _ _).inter
    (convex_halfSpace_ge (f := fun w : ℂ => inner ℝ x w) ⟨fun u v => inner_add_right _ _ _, fun c u => by
      simp; ring⟩ a)
  have h0 (w : ℂ) (hw : w ∈ B) : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := hw.2
    simp only [h, mem_ofPred_eq, inner_zero_right] at this
    linarith
  have hB0 : ((r / 2 : ℝ) • x) ∈ B := by
    constructor
    · rw [mem_closedBall_zero_iff, norm_smul, hx, Real.norm_of_nonneg (by linarith)]; linarith
    · change a ≤ inner ℝ x ((r / 2 : ℝ) • x)
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hx]
      simp only [a]; nlinarith
  have he : {w : ℂ | ‖w‖ = r ∧ dist w x ≤ s} = (fun w : ℂ => (r / ‖w‖ : ℝ) • w) '' B := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨w, ⟨by simp [h1], (mem w h1).1 h2⟩, ?_⟩
      simp only [h1]; rw [div_self (by linarith), one_smul]
    · rintro ⟨v, hv, rfl⟩
      have hv0 := h0 v hv
      have hn : ‖(r / ‖v‖ : ℝ) • v‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
      refine ⟨hn, (mem _ hn).2 ?_⟩
      have h1 : 1 ≤ r / ‖v‖ := (one_le_div hv0).2 (mem_closedBall_zero_iff.1 hv.1)
      have h2 : a ≤ inner ℝ x v := hv.2
      change a ≤ inner ℝ x ((r / ‖v‖ : ℝ) • v)
      rw [inner_smul_right]
      nlinarith
  rw [he]
  refine ⟨⟨_, mem_image_of_mem _ hB0⟩, hB.isPreconnected.image _ fun w hw => ContinuousAt.continuousWithinAt ?_⟩
  have := (h0 w hw).ne'
  fun_prop (disch := assumption)

/-- What the scene needs of the two cores. -/
structure Cores (r : Room) (x t : Fin 2 → ℂ) (d δ₀ r₁ : ℝ) (K : Fin 2 → Set ℂ) : Prop where
  compact : ∀ j, IsCompact (K j)
  conn : ∀ j, IsConnected (K j)
  deep : ∀ j, Metric.closedBall (t j) δ₀ ⊆ K j
  disjoint : Disjoint (K 0) (K 1)
  off : ∀ j, ∀ w ∈ K j, w ∉ closure r.V
  other : ∀ i j, i ≠ j → ∀ w ∈ K j, w ∉ Metric.closedBall (r.tip i) r.Q
  low : ∀ j, ∀ w ∈ K j, 1 < ‖w‖
  high : ∀ j, ∀ w ∈ K j, ‖w‖ ≤ r₁
  top : ∀ j, ∀ w ∈ K j, ‖w‖ = r₁ → dist w (x j) ≤ 5 / 2 * d
  arc : ∀ j w, ‖w‖ = r₁ → dist w (x j) ≤ 5 / 2 * d → w ∈ K j

/-- The way after its last time at the radius r₁. -/
theorem last_time {P : C(unitInterval, ℂ)} {r₁ : ℝ} (h0 : r₁ < ‖P 0‖) (h1 : ‖P 1‖ < r₁) :
    ∃ s : unitInterval, ‖P s‖ = r₁ ∧ ∀ t, s < t → ‖P t‖ < r₁ := by
  have hc : Continuous fun t => ‖P t‖ := by fun_prop
  obtain ⟨s, hs, hm⟩ := (isClosed_le continuous_const hc : IsClosed {t | r₁ ≤ ‖P t‖}).isCompact.exists_isGreatest ⟨0, h0.le⟩
  have hs' : r₁ ≤ ‖P s‖ := hs
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (unitInterval.le_one' : s ≤ 1) hc.continuousOn ⟨h1.le, hs'⟩
  have : u = s := le_antisymm (hm (show r₁ ≤ ‖P u‖ from he.ge)) hu.1
  exact ⟨s, this ▸ he, fun t ht => not_le.1 fun h => absurd (hm h) (not_le.2 ht)⟩

theorem ring_of_Bd {r : Room} (hr : r.Good) {w : ℂ} (hw : w ∈ r.Bd) : 5/4 < ‖w‖ ∧ ‖w‖ < 7/4 := by
  obtain ⟨z, ρ, -, h1, h2⟩ := hr.inside
  exact h2 (Metric.ball_subset_closedBall (h1 hw))

theorem exists_cores {r : Room} {x : Fin 2 → ℂ} {P : Fin 2 → C(unitInterval, ℂ)} {d : ℝ} (hr : r.Good) (hx : ∀ j, ‖x j‖ = 2)
    (hP : Ways r x P) (hd : 0 < d) (hd1 : d ≤ 1/40) (hxx : 8 * d ≤ dist (x 0) (x 1)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ (r₁ : ℝ) (K : Fin 2 → Set ℂ), 2 - ε < r₁ ∧ 7/4 < r₁ ∧ r₁ < 2 ∧
      Cores r x (fun j => P j 1) d δ₀ r₁ K := by
  have ball (j : Fin 2) : ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (P j 1) δ ⊆ Metric.ball (r.tip j) r.R ∩ (closure r.V)ᶜ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((Metric.isOpen_ball.inter isClosed_closure.isOpen_compl).mem_nhds
      ⟨hP.stop j, hP.avoid j 1⟩)
  choose δ hδ hb using ball
  have hb' (j : Fin 2) : Metric.closedBall (P j 1) (min (δ 0) (δ 1)) ⊆ Metric.closedBall (P j 1) (δ j) := by
    refine Metric.closedBall_subset_closedBall ?_
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have tipQ (j : Fin 2) : Metric.ball (r.tip j) r.R ⊆ Metric.closedBall (r.tip j) r.Q :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr.wide)
  have hbd (j : Fin 2) {w : ℂ} (hw : w ∈ Metric.closedBall (P j 1) (min (δ 0) (δ 1))) : w ∈ Metric.closedBall (r.tip j) r.Q :=
    tipQ j (hb j (hb' j hw)).1
  refine ⟨min (δ 0) (δ 1), lt_min (hδ 0) (hδ 1), fun ε hε => ?_⟩
  -- away from its start a way stays below a radius smaller than 2
  have away (j : Fin 2) : ∃ a < (2:ℝ), ∀ t, 5 / 2 * d ≤ dist (P j t) (x j) → ‖P j t‖ ≤ a := by
    refine bound_lt (K := {t | 5 / 2 * d ≤ dist (P j t) (x j)}) (isClosed_le continuous_const (by fun_prop)).isCompact
      (f := fun t => ‖P j t‖) (by fun_prop) fun t ht => hP.inner j t (unitInterval.pos_iff_ne_zero.2 ?_)
    rintro rfl
    have : 5 / 2 * d ≤ dist (P j 0) (x j) := ht
    rw [hP.start, dist_self] at this
    linarith
  choose a ha haw using away
  obtain ⟨r₁, h1, h2⟩ : ∃ r₁, max (max (2 - ε) (2 - d)) (max (7/4) (max (a 0) (a 1))) < r₁ ∧ r₁ < 2 :=
    exists_between (by simp only [max_lt_iff]; exact ⟨⟨by linarith, by linarith⟩, by norm_num, ha 0, ha 1⟩)
  simp only [max_lt_iff] at h1
  obtain ⟨⟨h3, h4⟩, h5, h6, h7⟩ := h1
  have h8 (j : Fin 2) : a j < r₁ := by fin_cases j <;> assumption
  have last (j : Fin 2) := last_time (P := P j) (r₁ := r₁) (by rw [hP.start, hx]; exact h2)
    ((ring_of_Bd hr (hr.tips j (tipQ j (hP.stop j)))).2.trans h5)
  choose s hs hs' using last
  have near (j : Fin 2) : dist (P j (s j)) (x j) ≤ 5 / 2 * d := by
    by_contra h
    have := haw j (s j) (not_le.1 h).le
    rw [hs] at this
    exact absurd (h8 j) (not_lt.2 this)
  let A (j : Fin 2) : Set ℂ := {w | ‖w‖ = r₁ ∧ dist w (x j) ≤ 5 / 2 * d}
  let W (j : Fin 2) : Set ℂ := P j '' Icc (s j) 1
  let E (j : Fin 2) : Set ℂ := Metric.closedBall (P j 1) (min (δ 0) (δ 1))
  have hA (j : Fin 2) : IsConnected (A j) := arc_connected (hx j) (by linarith) h2 (by linarith) (by linarith)
  have hle (j : Fin 2) : s j ≤ 1 := unitInterval.le_one'
  have hE (j : Fin 2) {w : ℂ} (hw : w ∈ E j) : 5/4 < ‖w‖ ∧ ‖w‖ < 7/4 := ring_of_Bd hr (hr.tips j (hbd j hw))
  have hW (j : Fin 2) {w : ℂ} (hw : w ∈ W j) : ‖w‖ ≤ r₁ ∧ (‖w‖ = r₁ → dist w (x j) ≤ 5 / 2 * d) := by
    obtain ⟨t, ht, rfl⟩ := hw
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact ⟨(hs j).le, fun _ => near j⟩
    · exact ⟨(hs' j t h).le, fun he => absurd he (hs' j t h).ne⟩
  have other (i j : Fin 2) (hij : i ≠ j) (w : ℂ) (hw : w ∈ A j ∪ W j ∪ E j) : w ∉ Metric.closedBall (r.tip i) r.Q := by
    rcases hw with (hw | ⟨t, -, rfl⟩) | hw
    · intro h
      have := (ring_of_Bd hr (hr.tips i h)).2
      rw [hw.1] at this; linarith
    · exact hP.other i j hij t
    · intro h
      have := hr.apart
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact Set.disjoint_left.1 this h (hbd 1 hw)
      · exact Set.disjoint_left.1 this (hbd 0 hw) h
      · exact hij rfl
  refine ⟨r₁, fun j => A j ∪ W j ∪ E j, h3, h5, h2, ⟨fun j => ?_, fun j => ?_, fun j => subset_union_right, ?_, ?_, other, ?_, ?_, ?_,
    fun j w h h' => Or.inl (Or.inl ⟨h, h'⟩)⟩⟩
  · refine (IsCompact.union ?_ ((isCompact_Icc).image (P j).continuous)).union (isCompact_closedBall _ _)
    refine (isCompact_closedBall (0:ℂ) r₁).of_isClosed_subset ?_ fun w hw => by simp [hw.1]
    exact (isClosed_eq continuous_norm continuous_const).inter (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  · refine IsConnected.union ⟨P j 1, ⟨1, ⟨hle j, le_rfl⟩, rfl⟩ |> Or.inr, Metric.mem_closedBall_self
      (lt_min (hδ 0) (hδ 1)).le⟩ (IsConnected.union ⟨P j (s j), ⟨hs j, near j⟩, ⟨s j, ⟨le_rfl, hle j⟩, rfl⟩⟩ (hA j) ?_) ?_
    · exact (isConnected_Icc (hle j)).image _ (P j).continuous.continuousOn
    · exact (convex_closedBall _ _).isConnected ⟨_, Metric.mem_closedBall_self (lt_min (hδ 0) (hδ 1)).le⟩
  · have caps {w : ℂ} (h0 : dist w (x 0) ≤ 5 / 2 * d) (h1 : dist w (x 1) ≤ 5 / 2 * d) : False := by
      have := dist_triangle_left (x 0) (x 1) w
      linarith
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    rcases hw with hw0 | hw
    · rcases hw' with hw1 | hw'
      · by_cases he : ‖w‖ = r₁
        · refine caps (w := w) ?_ ?_
          · rcases hw0 with h | h
            exacts [h.2, (hW 0 h).2 he]
          · rcases hw1 with h | h
            exacts [h.2, (hW 1 h).2 he]
        · rcases hw0 with h | ⟨t, -, rfl⟩
          · exact he h.1
          rcases hw1 with h | ⟨t', -, h⟩
          · exact he h.1
          exact Set.disjoint_left.1 hP.disjoint ⟨t, rfl⟩ ⟨t', h⟩
      · exact other 1 0 (by decide) w (Or.inl hw0) (hbd 1 hw')
    · exact other 0 1 (by decide) w hw' (hbd 0 hw)
  · rintro j w ((hw | ⟨t, -, rfl⟩) | hw)
    · intro h
      have := (ring_of_Bd hr (hr.sub h)).2
      rw [hw.1] at this; linarith
    · exact hP.avoid j t
    · exact (hb j (hb' j hw)).2
  · rintro j w ((hw | ⟨t, -, rfl⟩) | hw)
    · rw [hw.1]; linarith
    · exact hP.hole j t
    · linarith [(hE j hw).1]
  · rintro j w ((hw | hw) | hw)
    · exact hw.1.le
    · exact (hW j hw).1
    · linarith [(hE j hw).2]
  · rintro j w ((hw | hw) | hw) he
    · exact hw.2
    · exact (hW j hw).2 he
    · linarith [(hE j hw).2]

end CriticalFK.P1951
