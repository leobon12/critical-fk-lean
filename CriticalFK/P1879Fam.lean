import CriticalFK.P1879Root

/-! P1879: a family of callers with one birth. If each label on the boundary has two neighbours in the list on the same piece of the
boundary, then from some size on there is one window for all callers of the family, and many labels are on the boundary. The primary callers
at one address are such a family; and near a label outside of their boundary there are no slots of it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1879
open I01 S48 P1160 P1691 P560 P1697
open P1825 (Arc)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- L is the boundary, or the boundary without its first slot, and shows the old rim in one piece. -/
def Line {k : ℕ} {x : FiniteSample k} (d : FanCaller (ST1.representative x.1.1)) (L : List ℕ) : Prop :=
  Arc d.originalRim L ∧ (d.disk.boundary = L ∨ ∃ a, d.disk.boundary = a :: L)

/-- The labels i and i' are on the piece. -/
def Both' {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (i i' : ℕ) : Prop :=
  ∀ g g', d.targetAt x i = some g → d.targetAt x i' = some g' → ∃ L, Line (x := x) d L ∧ g ∈ L ∧ g' ∈ L

/-- Callers whose list was born at the side s, address b. -/
structure Fam (p : PrimaryData Ω) (ω : Ω) (s : Bool) (b : List ℕ) (E : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop) :
    Prop where
  root : ¬ Goes (lim p ω s) b
  rim : ∀ᶠ j in atTop, ∀ d, E j d → d.disk.boundary.Nodup ∧ ∃ c, finiteCaller (p.finite j ω) (sideAddress s b) = some c ∧
    d.poolKey = c.poolKey ∧ d.originalRim = c.originalRim
  label : ∀ m, ∃ i i', 0 < ent (lim p ω s) b i ∧ ent (lim p ω s) b i < ent (lim p ω s) b m ∧ ent (lim p ω s) b m < ent (lim p ω s) b i' ∧
    ∀ᶠ j in atTop, ∀ d, E j d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary → Both' (p.finite j ω).2.1 d i i'
  pair : ∃ i i', 0 < ent (lim p ω s) b i ∧ ent (lim p ω s) b i < ent (lim p ω s) b i' ∧
    ∀ᶠ j in atTop, ∀ d, E j d → Both' (p.finite j ω).2.1 d i i'

/-- Perimeters are macroscopic. -/
theorem per_low (T : Typ p ω) (A : S12.Address) : ∃ κ > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c →
    κ * p.scale j ≤ c.disk.filling.1 := by
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
  have h1 := P874.length_limit T.base.scale hv (T.base.node A)
    (F := fun j => (((finiteCaller (p.finite j ω) A).map fun c => (c.disk.filling.1 : ℝ)).getD 0) / p.scale j)
    (.of_forall fun j c hc => by simp [hc])
  have h0 : 0 < (p.limit ω).perimeter A := by
    have h2 : 0 < P1153.tot (P1153.path v) 0 := hg.start
    have e : (p.limit ω).perimeter A = P1153.tot (P1153.path v) 0 := by
      unfold PrimaryLimit.perimeter P1153.tot P1153.path
      simp [PrimaryLimit.node, hv]
    rw [e]; exact h2
  refine ⟨_, half_pos h0, ?_⟩
  filter_upwards [h1.eventually_const_lt (half_lt_self h0), T.base.scale.eventually_gt_atTop 0] with j h2 h3 c hc
  rw [hc] at h2
  exact ((lt_div_iff₀ h3).1 h2).le

theorem inv_small {κ : ℝ} (hκ : 0 < κ) : ∃ n : ℕ, ∀ P : ℝ, 0 ≤ P → P / ((n : ℝ) + 1) ≤ κ * P := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hκ
  refine ⟨n, fun P hP => ?_⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hn.le hP

/-- Two labels at different places are far from each other on the birth rim. -/
theorem gap_ev (T : Typ p ω) {s : Bool} {b : List ℕ} (hb : ¬ Goes (lim p ω s) b) {i m : ℕ} (hi : 0 < ent (lim p ω s) b i)
    (him : ent (lim p ω s) b i < ent (lim p ω s) b m) : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s b) = some c →
      ∀ g t, c.targetAt (p.finite j ω).2.1 i = some g → c.targetAt (p.finite j ω).2.1 m = some t →
        (c.originalRim.idxOf g : ℝ) + p.scale j / ((n : ℝ) + 1) < c.originalRim.idxOf t := by
  obtain ⟨κ, hκ, hl⟩ := per_low T (sideAddress s b)
  set η := (ent (lim p ω s) b m - ent (lim p ω s) b i) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨n, hn⟩ := inv_small (mul_pos hκ hη0)
  refine ⟨n, ?_⟩
  filter_upwards [hl, place_lim T hb hi hη0, place_lim T hb (hi.trans him) hη0, T.base.scale.eventually_gt_atTop 0]
    with j h1 h2 h3 hP c hc g t hg ht
  have h1 := h1 c hc
  have h2 := (abs_lt.1 (h2 c hc g hg)).2
  have h3 := (abs_lt.1 (h3 c hc t ht)).1
  have hL : (0 : ℝ) < c.disk.filling.1 := (mul_pos hκ hP).trans_le h1
  have h4 : (c.originalRim.idxOf g : ℝ) < (ent (lim p ω s) b i + η) * c.disk.filling.1 := by
    rw [← div_lt_iff₀ hL]; linarith
  have h5 : (ent (lim p ω s) b m - η) * c.disk.filling.1 < (c.originalRim.idxOf t : ℝ) := by
    rw [← lt_div_iff₀ hL]; linarith
  have h6 := hn _ hP.le
  have h7 : κ * η * p.scale j ≤ η * c.disk.filling.1 := by nlinarith
  have e : (ent (lim p ω s) b m - η) * c.disk.filling.1 = (ent (lim p ω s) b i + η) * c.disk.filling.1 + 2 * (η * c.disk.filling.1) := by
    rw [hη]; ring
  have : 0 < η * c.disk.filling.1 := mul_pos hη0 hL
  linarith

theorem scale_le {P : ℝ} (hP : 0 ≤ P) {n n' : ℕ} (h : n ≤ n') : P / ((n' : ℝ) + 1) ≤ P / ((n : ℝ) + 1) := by
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  exact div_le_div_of_nonneg_left hP (by positivity) (by linarith)

section fam
variable {s : Bool} {b : List ℕ} {E : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop}

theorem targets_ev (T : Typ p ω) (F : Fam p ω s b E) (i : ℕ) : ∀ᶠ j in atTop, ∀ d, E j d →
    ∃ g, d.targetAt (p.finite j ω).2.1 i = some g ∧ g ∈ d.originalRim := by
  filter_upwards [F.rim, here_ev T s b i] with j h1 h2 d hd
  obtain ⟨-, c, hc, k1, k2⟩ := h1 d hd
  obtain ⟨u, hu, hr, -⟩ := h2 c hc
  exact ⟨u, by rw [same_target k1 k2]; exact hu, by rw [k2]; exact hr⟩

theorem nodup_ev (T : Typ p ω) (F : Fam p ω s b E) : ∀ᶠ j in atTop, ∀ d, E j d → d.originalRim.Nodup := by
  filter_upwards [F.rim, clear_ev T (sideAddress s b)] with j h1 ⟨c, h2, _, h3⟩ d hd
  obtain ⟨-, c', hc, -, k2⟩ := h1 d hd
  cases h2.symm.trans hc
  rw [k2]; exact h3.nodup

/-- **One window for the family.** -/
theorem Fam.wide (T : Typ p ω) (F : Fam p ω s b E) (m : ℕ) : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ d, E j d → ∀ t,
    d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary → Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t := by
  obtain ⟨i, i', h0, h1, h2, h3⟩ := F.label m
  obtain ⟨n₁, g1⟩ := gap_ev T F.root h0 h1
  obtain ⟨n₂, g2⟩ := gap_ev T F.root (h0.trans h1) h2
  refine ⟨max n₁ n₂, ?_⟩
  filter_upwards [h3, g1, g2, F.rim, targets_ev T F i, targets_ev T F i', nodup_ev T F, T.base.scale.eventually_gt_atTop 0]
    with j h3 g1 g2 hr t1 t2 hn hP d hd t ht hb
  obtain ⟨hnb, c, hc, k1, k2⟩ := hr d hd
  obtain ⟨g, hg, gR⟩ := t1 d hd
  obtain ⟨g', hg', gR'⟩ := t2 d hd
  obtain ⟨L, ⟨hA, hL⟩, gL, gL'⟩ := h3 d hd t ht hb g g' hg hg'
  have q1 := g1 c hc g t (by rw [← same_target k1 k2]; exact hg) (by rw [← same_target k1 k2]; exact ht)
  have q2 := g2 c hc t g' (by rw [← same_target k1 k2]; exact ht) (by rw [← same_target k1 k2]; exact hg')
  rw [← k2] at q1 q2
  have e1 := scale_le hP.le (le_max_left n₁ n₂)
  have e2 := scale_le hP.le (le_max_right n₁ n₂)
  exact (wide_of (hn d hd) hnb hA hL gR gR' (P964.rim_of_target ht) gL gL' (by positivity) (by linarith) (by linarith)).1

/-- A dense list has infinitely many entries in each interval. -/
theorem thick_many {τ : SideTree} (h : Thick τ) {b : List ℕ} (hb : ¬ Goes τ b) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    {m | u < ent τ b m ∧ ent τ b m < v}.Infinite := by
  have one : ∀ u' v', 0 ≤ u' → u' < v' → v' ≤ 1 → ∃ m, u' < ent τ b m ∧ ent τ b m < v' := fun u' v' h1 h2 h3 => by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn h2
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn q2
    obtain ⟨m, m1, m2⟩ := h b hb q r (by exact_mod_cast h1.trans q1.le) (by exact_mod_cast r1) (by exact_mod_cast r2.le.trans h3)
    exact ⟨m, q1.trans m1, m2.trans r2⟩
  intro hf
  obtain ⟨m₀, h0⟩ := one u v hu huv hv
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ (ent τ b) hf ⟨m₀, h0⟩
  obtain ⟨m', h1, h2⟩ := one (ent τ b m) v (hu.trans hm.1.le) hm.2 hv
  exact absurd (hmax m' ⟨hm.1.trans h1, h2⟩) (not_le.2 h1)

/-- **Many labels on the boundary.** -/
theorem Fam.many (T : Typ p ω) (hN : Neat (lim p ω s)) (F : Fam p ω s b E) (K : ℕ) : ∃ N : ℕ, ∀ᶠ j in atTop, ∀ d, E j d →
    K ≤ ((Finset.range N).filter fun m => ∃ t, d.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ d.disk.boundary).card := by
  obtain ⟨i, i', h0, h1, h2⟩ := F.pair
  have hinf := thick_many hN.thick F.root h0.le h1 (Int.fract_lt_one _).le
  obtain ⟨S, hS, hK⟩ := hinf.exists_subset_card_eq K
  have key : ∀ᶠ j in atTop, ∀ m ∈ S, ∀ d, E j d → ∃ t, d.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ d.disk.boundary := by
    refine (Finset.eventually_all _).2 fun m hm => ?_
    obtain ⟨m1, m2⟩ := hS hm
    obtain ⟨n₁, g1⟩ := gap_ev T F.root h0 m1
    obtain ⟨n₂, g2⟩ := gap_ev T F.root (h0.trans m1) m2
    filter_upwards [h2, g1, g2, F.rim, targets_ev T F i, targets_ev T F i', targets_ev T F m, nodup_ev T F, T.base.scale.eventually_gt_atTop 0]
      with j h3 g1 g2 hr t1 t2 t3 hn hP d hd
    obtain ⟨hnb, c, hc, k1, k2⟩ := hr d hd
    obtain ⟨g, hg, gR⟩ := t1 d hd
    obtain ⟨g', hg', gR'⟩ := t2 d hd
    obtain ⟨t, ht, tR⟩ := t3 d hd
    obtain ⟨L, ⟨hA, hL⟩, gL, gL'⟩ := h3 d hd g g' hg hg'
    have q1 := g1 c hc g t (by rw [← same_target k1 k2]; exact hg) (by rw [← same_target k1 k2]; exact ht)
    have q2 := g2 c hc t g' (by rw [← same_target k1 k2]; exact ht) (by rw [← same_target k1 k2]; exact hg')
    rw [← k2] at q1 q2
    have e1 : 0 < p.scale j / ((n₁ : ℝ) + 1) := by positivity
    have e2 : 0 < p.scale j / ((n₂ : ℝ) + 1) := by positivity
    have := (wide_of (hn d hd) hnb hA hL gR gR' tR gL gL' le_rfl (by linarith) (by linarith)).2
    refine ⟨t, ht, ?_⟩
    rcases hL with hL | ⟨a, hL⟩ <;> rw [hL]
    exacts [this, List.mem_cons_of_mem _ this]
  refine ⟨S.sup id + 1, key.mono fun j hj d hd => ?_⟩
  rw [← hK]
  refine Finset.card_le_card fun m hm => Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)), hj m hm d hd⟩
end fam

section node
variable {s : Bool} {b a : List ℕ}

/-- **The callers at one address** which go on with a list. -/
theorem fam_node (T : Typ p ω) (hN : Neat (lim p ω s)) (H : Born (lim p ω s) b a) (hne : a ≠ b) :
    Fam p ω s b fun j d => finiteCaller (p.finite j ω) (sideAddress s a) = some d := by
  have hG := H.goes a H.pre (List.prefix_refl _) hne
  have line : ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) (sideAddress s a) = some d → Line (x := (p.finite j ω).2.1) d d.disk.boundary := by
    filter_upwards [kin_ev T H, fresh_ev T s a] with j ⟨c, c', h1, h2, h3⟩ hf d hd
    cases h1.symm.trans hd
    have h4 := h3.lined
    unfold Lined at h4
    rcases h3.clear.shape with ⟨h5, -⟩ | ⟨-, h5⟩
    · rw [(hf c hd).2 hG] at h5; cases h5
    · rw [h5, List.rotate_zero] at h4
      exact ⟨h4, .inl rfl⟩
  have both : ∀ i i', Here (lim p ω s) a i → Here (lim p ω s) a i' → ∀ᶠ j in atTop, ∀ d,
      finiteCaller (p.finite j ω) (sideAddress s a) = some d → Both' (p.finite j ω).2.1 d i i' := fun i i' h1 h2 => by
    filter_upwards [line, here_ev T s a i, here_ev T s a i'] with j hl g1 g2 d hd g g' hg hg'
    obtain ⟨u, u1, -, u2⟩ := g1 d hd
    obtain ⟨u', u3, -, u4⟩ := g2 d hd
    cases u1.symm.trans hg
    cases u3.symm.trans hg'
    exact ⟨_, hl d hd, u2.2 h1, u4.2 h2⟩
  refine ⟨H.root, ?_, fun m => ?_, ?_⟩
  · filter_upwards [kin_ev T H] with j ⟨c, c', h1, h2, h3⟩ d hd
    cases h1.symm.trans hd
    exact ⟨P656.boundary_nodup _ h3.clear.inj, c', h2, h3.key, h3.rim⟩
  · obtain ⟨i, i', h0, h1, h2, h3⟩ := hN.sharp a b H m
    refine ⟨i, i', h0, h1, h2, ?_⟩
    rcases h3 with ⟨k1, -, k2⟩ | ⟨-, k, -⟩
    · exact (both i i' k1 k2).mono fun j hj d hd t _ _ => hj d hd
    · filter_upwards [here_ev T s a m] with j hj d hd t ht hb
      obtain ⟨u, u1, -, u2⟩ := hj d hd
      cases u1.symm.trans ht
      exact absurd (u2.1 hb) k
  · obtain ⟨m, hm, -⟩ := hN.labels.target a
    obtain ⟨i, i', h0, h1, h2, h3⟩ := hN.sharp a b H m
    rcases h3 with ⟨k1, -, k2⟩ | ⟨-, k, -⟩
    · exact ⟨i, i', h0, h1.trans h2, both i i' k1 k2⟩
    · exact absurd hm k

/-- **Near a label outside of the boundary** there is no slot of the boundary. -/
theorem node_out (T : Typ p ω) (hN : Neat (lim p ω s)) (H : Born (lim p ω s) b a) (hne : a ≠ b) (m : ℕ) : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ d,
    finiteCaller (p.finite j ω) (sideAddress s a) = some d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∉ d.disk.boundary →
      ∀ u ∈ d.originalRim, |(d.originalRim.idxOf u : ℝ) - d.originalRim.idxOf t| ≤ p.scale j / ((n : ℝ) + 1) → u ∉ d.disk.boundary := by
  obtain ⟨i, i', h0, h1, h2, h3⟩ := hN.sharp a b H m
  rcases h3 with ⟨-, k, -⟩ | ⟨k1, -, k2, m₀, k3, k4⟩
  · refine ⟨0, ?_⟩
    filter_upwards [here_ev T s a m] with j hj d hd t ht hb
    obtain ⟨u, u1, -, u2⟩ := hj d hd
    cases u1.symm.trans ht
    exact absurd (u2.2 k) hb
  have hm0 : 0 < ent (lim p ω s) b m₀ := by
    rcases k4 with h | h
    · refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0' => ?_
      -- the label m₀ has a neighbour before it
      obtain ⟨i₁, -, g1, g2, -⟩ := hN.sharp a b H m₀
      linarith
    · linarith
  have hord : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s b) = some c → ∀ g g' u,
      c.targetAt (p.finite j ω).2.1 i = some g → c.targetAt (p.finite j ω).2.1 i' = some g' → c.targetAt (p.finite j ω).2.1 m₀ = some u →
        (c.originalRim.idxOf u : ℝ) + p.scale j / ((n : ℝ) + 1) < c.originalRim.idxOf g ∨
          (c.originalRim.idxOf g' : ℝ) + p.scale j / ((n : ℝ) + 1) < c.originalRim.idxOf u := by
    rcases k4 with h | h
    · obtain ⟨n, hn⟩ := gap_ev T H.root hm0 h
      exact ⟨n, hn.mono fun j hj c hc g g' u g1 _ g3 => .inl (hj c hc u g g3 g1)⟩
    · obtain ⟨n, hn⟩ := gap_ev T H.root ((h0.trans h1).trans h2) h
      exact ⟨n, hn.mono fun j hj c hc g g' u _ g2 g3 => .inr (hj c hc g' u g2 g3)⟩
  obtain ⟨n₀, g0⟩ := hord
  obtain ⟨n₁, g1⟩ := gap_ev T H.root h0 h1
  obtain ⟨n₂, g2⟩ := gap_ev T H.root (h0.trans h1) h2
  have F := fam_node T hN H hne
  refine ⟨max n₁ n₂, ?_⟩
  filter_upwards [g0, g1, g2, kin_ev T H, fresh_ev T s a, here_ev T s a i, here_ev T s a i', here_ev T s a m₀, T.base.scale.eventually_gt_atTop 0]
    with j g0 g1 g2 ⟨c, c', q1, q2, q3⟩ hf e1 e2 e3 hP d hd t ht hb u hu hut
  cases q1.symm.trans hd
  obtain ⟨g, r1, r2, r3⟩ := e1 c hd
  obtain ⟨g', r4, r5, r6⟩ := e2 c hd
  obtain ⟨w, r7, r8, r9⟩ := e3 c hd
  have st := same_target (x := (p.finite j ω).2.1) q3.key q3.rim
  have s0 := g0 c' q2 g g' w (by rw [← st]; exact r1) (by rw [← st]; exact r4) (by rw [← st]; exact r7)
  have s1 := g1 c' q2 g t (by rw [← st]; exact r1) (by rw [← st]; exact ht)
  have s2 := g2 c' q2 t g' (by rw [← st]; exact ht) (by rw [← st]; exact r4)
  rw [← q3.rim] at s0 s1 s2
  have hA : Arc c.originalRim c.disk.boundary := by
    have h4 := q3.lined
    unfold Lined at h4
    rcases q3.clear.shape with ⟨h5, -⟩ | ⟨-, h5⟩
    · rw [(hf c hd).2 (H.goes a H.pre (List.prefix_refl _) hne)] at h5; cases h5
    · rwa [h5, List.rotate_zero] at h4
  have p0 : 0 < p.scale j / ((n₀ : ℝ) + 1) := by positivity
  have p1 := scale_le hP.le (le_max_left n₁ n₂)
  have p2 := scale_le hP.le (le_max_right n₁ n₂)
  obtain ⟨a1, a2⟩ := abs_le.1 hut
  refine out_of q3.clear.nodup (P656.boundary_nodup _ q3.clear.inj) hA r2 r5 r8 (fun h => k1 (r3.1 h)) (fun h => k2 (r6.1 h)) (r9.2 k3) ?_ hu ?_ ?_
  · rcases s0 with h | h
    · exact .inl (by have : (c.originalRim.idxOf w : ℝ) < c.originalRim.idxOf g := by linarith
                     exact_mod_cast this)
    · exact .inr (by have : (c.originalRim.idxOf g' : ℝ) < c.originalRim.idxOf w := by linarith
                     exact_mod_cast this)
  · have : (c.originalRim.idxOf g : ℝ) ≤ c.originalRim.idxOf u := by linarith
    exact_mod_cast this
  · have : (c.originalRim.idxOf u : ℝ) ≤ c.originalRim.idxOf g' := by linarith
    exact_mod_cast this
end node

end CriticalFK.P1879
