import CriticalFK.P2140Flow
import CriticalFK.P1879Stop

/-! P2140: the labels of callers of one family (`P1879.Fam`) whose nodes converge to w: a label is on the boundary for large sizes if and only if its limit
is less than 1; places in the limit are places on the rim of birth, in another unit; so between two labels of w the labels are dense. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2140
open I01 S48 P656
open P1825 (Arc)
open P1879 (Fam lim ent Neat Line)
open P1697 (Typ)

/-! ### Lists -/

section lists
variable {R L bd : List ℕ}

theorem cons_idx (hb : bd.Nodup) (hbd : bd = L ∨ ∃ a, bd = a :: L) : ∃ n, ∀ t ∈ L, bd.idxOf t = L.idxOf t + n := by
  rcases hbd with rfl | ⟨a, rfl⟩
  · exact ⟨0, fun t _ => rfl⟩
  · exact ⟨1, fun t ht => List.idxOf_cons_ne _ fun e => (List.nodup_cons.1 hb).1 (e ▸ ht)⟩

theorem line_nodup (hb : bd.Nodup) (hbd : bd = L ∨ ∃ a, bd = a :: L) : L.Nodup := by
  rcases hbd with rfl | ⟨a, rfl⟩
  exacts [hb, (List.nodup_cons.1 hb).2]

/-- Places on the boundary and on the old rim differ by a constant. -/
theorem line_shift (hR : R.Nodup) (hb : bd.Nodup) (hA : Arc R L) (hbd : bd = L ∨ ∃ a, bd = a :: L) :
    ∃ n n' : ℕ, ∀ t ∈ R, t ∈ L → bd.idxOf t + n = R.idxOf t + n' := by
  obtain ⟨X, n, b, -, -, p3⟩ := P1879.arc_place hA hR (line_nodup hb hbd)
  obtain ⟨n', h'⟩ := cons_idx hb hbd
  exact ⟨X, n + n', fun t ht hL => by have := p3 t ht hL; have := h' t hL; omega⟩

theorem mem_line (hbd : bd = L ∨ ∃ a, bd = a :: L) {t : ℕ} (ht : t ∈ bd) (h0 : 0 < bd.idxOf t) : t ∈ L := by
  rcases hbd with rfl | ⟨a, rfl⟩
  · exact ht
  · rcases List.mem_cons.1 ht with rfl | h
    · simp at h0
    · exact h

/-- A slot between two old slots of the piece is old. -/
theorem old_between (hR : R.Nodup) (hb : bd.Nodup) (hA : Arc R L) (hbd : bd = L ∨ ∃ a, bd = a :: L) {t t' u : ℕ} (h1 : t ∈ R) (h1' : t ∈ L)
    (h2 : t' ∈ R) (h2' : t' ∈ L) (hu : u ∈ bd) (h3 : bd.idxOf t < bd.idxOf u) (h4 : bd.idxOf u < bd.idxOf t') : u ∈ R := by
  have hL := line_nodup hb hbd
  obtain ⟨X, n, b, -, p2, -⟩ := P1879.arc_place hA hR hL
  obtain ⟨n', h'⟩ := cons_idx hb hbd
  have huL := mem_line hbd hu (by omega)
  have e1 := h' t h1'; have e2 := h' t' h2'; have e3 := h' u huL
  have q1 := (p2 t h1').1 h1; have q2 := (p2 t' h2').1 h2
  exact (p2 u huL).2 ⟨by omega, by omega⟩

theorem line_between (hR : R.Nodup) (hL : L.Nodup) (hA : Arc R L) {t t' u : ℕ} (h1 : t ∈ R) (h1' : t ∈ L) (h2 : t' ∈ R) (h2' : t' ∈ L)
    (hu : u ∈ R) (h3 : R.idxOf t < R.idxOf u) (h4 : R.idxOf u < R.idxOf t') : u ∈ L := by
  obtain ⟨X, n, b, p1, -, -⟩ := P1879.arc_place hA hR hL
  have q1 := (p1 t h1).1 h1'; have q2 := (p1 t' h2).1 h2'
  exact (p1 u hu).2 ⟨by omega, by omega⟩
end lists

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {σ : Bool} {b : List ℕ}
  {E : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))}
  {β : ℕ} {w : S12.PrimaryNode}

/-- Callers of one family with converging nodes. -/
structure Group (p : PrimaryData Ω) (ω : Ω) (σ : Bool) (b : List ℕ) (E : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop)
    (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))) (β : ℕ) (w : S12.PrimaryNode) : Prop where
  typ : Typ p ω
  neat : Neat (lim p ω σ)
  fam : Fam p ω σ b E
  flow : Flow (fun j => p.finite j ω) p.scale G β w
  mem : ∀ᶠ j in atTop, ∀ c, G j = some c → E j c
  pos : 0 < P1295.nodePerim (.inr w)

section
variable (H : Group p ω σ b E G β w)
include H

theorem Group.size : ∀ᶠ j in atTop, ∀ c, G j = some c → 0 < c.disk.filling.1 ∧
    (c.disk.filling.1 : ℝ) < (P1295.nodePerim (.inr w) + 1) * p.scale j := by
  filter_upwards [H.flow.perim H.pos, H.flow.perim one_pos, H.typ.base.scale.eventually_gt_atTop 0] with j h1 h2 hP c hc
  have h1 := (abs_lt.1 (h1 c hc)).1
  have h2 := (abs_lt.1 (h2 c hc)).2
  constructor
  · by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h1
    simp at h1
  · rw [← div_lt_iff₀ hP]; linarith

theorem Group.targets (m : ℕ) : ∀ᶠ j in atTop, ∀ c, G j = some c → ∃ t, c.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ c.originalRim := by
  filter_upwards [H.mem, P1879.targets_ev H.typ H.fam m] with j h1 h2 c hc using h2 c (h1 c hc)

theorem Group.inr (m : ℕ) : w.2.2.2.2.2.2.2.1 m = .inr (valOf w m) :=
  H.flow.inr ((H.targets m).mono fun _ h c hc => (h c hc).imp fun _ ht => ht.1)

/-- **Presence** is decided by the limit. -/
theorem Group.rim_iff (m : ℕ) : ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ t, c.targetAt (p.finite j ω).2.1 m = some t →
    (t ∈ c.disk.boundary ↔ valOf w m < 1) := by
  by_cases h : valOf w m < 1
  · filter_upwards [H.flow.label m (sub_pos.2 h), H.size] with j h1 h2 c hc t ht
    refine iff_of_true ?_ h
    have h3 := (abs_lt.1 (h1 c hc t ht)).2
    have h0 : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast (h2 c hc).1
    have h4 : (c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 < 1 := by linarith
    rw [div_lt_one h0] at h4
    have h4 : c.disk.boundary.idxOf t < c.disk.filling.1 := by exact_mod_cast h4
    exact List.idxOf_lt_length_iff.1 (by rwa [boundary_length])
  · obtain ⟨n, hn⟩ := H.fam.wide H.typ m
    have hπ := H.pos
    set π := P1295.nodePerim (.inr w)
    filter_upwards [H.flow.label m (show 0 < 1 / ((π + 1) * ((n : ℝ) + 1)) by positivity), H.size, hn, H.mem, H.typ.base.scale.eventually_gt_atTop 0]
      with j h1 h2 h3 h4 hP c hc t ht
    refine iff_of_false (fun hb => h ?_) h
    have h5 := (abs_lt.1 (h1 c hc t ht)).1
    obtain ⟨h6, h7⟩ := h2 c hc
    have h0 : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast h6
    have h8 := (h3 c (h4 c hc) t ht hb).hi
    rw [boundary_length] at h8
    have h9 : (c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 ≤ 1 - 1 / ((π + 1) * ((n : ℝ) + 1)) := by
      rw [div_le_iff₀ h0, sub_mul, one_mul]
      have : 1 / ((π + 1) * ((n : ℝ) + 1)) * c.disk.filling.1 ≤ p.scale j / ((n : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [h7, (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    linarith

/-- The label m is on the boundary, on the old rim, and not the first slot; the old rim shows one piece. -/
theorem Group.rows {m : ℕ} (h : valOf w m < 1) : ∀ᶠ j in atTop, ∀ c, G j = some c → ∃ t, c.targetAt (p.finite j ω).2.1 m = some t ∧
    t ∈ c.disk.boundary ∧ t ∈ c.originalRim ∧ 0 < c.disk.boundary.idxOf t := by
  obtain ⟨n, hn⟩ := H.fam.wide H.typ m
  filter_upwards [H.rim_iff m, H.targets m, hn, H.mem, H.typ.base.scale.eventually_gt_atTop 0] with j h1 h2 h3 h4 hP c hc
  obtain ⟨t, t1, t2⟩ := h2 c hc
  have hb := (h1 c hc t t1).2 h
  refine ⟨t, t1, hb, t2, ?_⟩
  have h5 := (h3 c (h4 c hc) t t1 hb).lo
  have h6 : (0 : ℝ) < p.scale j / ((n : ℝ) + 1) := by positivity
  exact_mod_cast h6.trans_le h5

theorem Group.line : ∀ᶠ j in atTop, ∀ c, G j = some c → c.disk.boundary.Nodup ∧ c.originalRim.Nodup ∧ ∃ L, Line (x := (p.finite j ω).2.1) c L := by
  obtain ⟨i, i', -, -, h⟩ := H.fam.pair
  filter_upwards [h, H.mem, H.fam.rim, P1879.nodup_ev H.typ H.fam, H.targets i, H.targets i'] with j h1 h2 h3 h4 h5 h6 c hc
  obtain ⟨g, g1, -⟩ := h5 c hc
  obtain ⟨g', g2, -⟩ := h6 c hc
  obtain ⟨L, hL, -⟩ := h1 c (h2 c hc) g g' g1 g2
  exact ⟨(h3 c (h2 c hc)).1, h4 c (h2 c hc), L, hL⟩

theorem Group.ent_pos (m : ℕ) : 0 < ent (lim p ω σ) b m := by
  obtain ⟨i, i', h1, h2, -⟩ := H.fam.label m
  exact h1.trans h2

theorem Group.tends {φ : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → ℝ} {y : ℝ}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, G j = some c → |φ j c - y| < ε) : Tendsto (fun j => ((G j).map (φ j)).getD 0) atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h ε hε, H.flow.ex] with j h1 ⟨c, hc⟩
  rw [hc, Real.dist_eq]; exact h1 c hc

/-- The rim of birth: its length in the unit, and the places on it. -/
theorem Group.birth : ∃ ρ : ℝ, 0 < ρ ∧ (∀ ε > 0, ∀ᶠ j in atTop, ∀ c, G j = some c → |(c.originalRim.length : ℝ) / p.scale j - ρ| < ε) ∧
    (∀ m, ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ t, c.targetAt (p.finite j ω).2.1 m = some t →
      |(c.originalRim.idxOf t : ℝ) / c.originalRim.length - ent (lim p ω σ) b m| < ε) ∧
    ∀ m l, ent (lim p ω σ) b m < ent (lim p ω σ) b l → ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ t t', c.targetAt (p.finite j ω).2.1 m = some t →
      c.targetAt (p.finite j ω).2.1 l = some t' → c.originalRim.idxOf t < c.originalRim.idxOf t' := by
  have T := H.typ
  set A := S48.sideAddress σ b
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
  -- the caller of birth
  have hc : ∀ᶠ j in atTop, ∀ c, G j = some c → ∃ c', finiteCaller (p.finite j ω) A = some c' ∧ c.originalRim = c'.originalRim ∧
      c.originalRim.length = c'.disk.filling.1 ∧ ∀ m, c.targetAt (p.finite j ω).2.1 m = c'.targetAt (p.finite j ω).2.1 m := by
    filter_upwards [H.mem, H.fam.rim, P1879.fresh_ev T σ b, P1879.clear_ev T A] with j q1 q2 q3 ⟨c'', q4, _, q5⟩ c hc
    obtain ⟨-, c', r1, r2, r3⟩ := q2 c (q1 c hc)
    cases r1.symm.trans q4
    refine ⟨c'', r1, r3, ?_, fun m => P1879.same_target r2 r3 m⟩
    rcases q5.shape with ⟨-, D, b', hD⟩ | ⟨h, -⟩
    · rw [r3, hD]; simp [freshCaller, boundary_length]
    · exact absurd ((q3 c'' r1).1 h) H.fam.root
  refine ⟨_, h0, fun ε hε => ?_, fun m ε hε => ?_, fun m l hml => ?_⟩
  · filter_upwards [hc, Metric.tendsto_nhds.1 h1 ε hε] with j q1 q2 c hc
    obtain ⟨c', r1, -, r3, -⟩ := q1 c hc
    rw [r1, Real.dist_eq] at q2
    rw [r3]; exact q2
  · filter_upwards [hc, P1879.place_lim T H.fam.root (H.ent_pos m) hε] with j q1 q2 c hc t ht
    obtain ⟨c', r1, r2, r3, r4⟩ := q1 c hc
    rw [r3, r2]; exact q2 c' r1 t ((r4 m).symm.trans ht)
  · obtain ⟨n, hn⟩ := P1879.gap_ev T H.fam.root (H.ent_pos m) hml
    filter_upwards [hc, hn, T.base.scale.eventually_gt_atTop 0] with j q1 q2 hP c hc t t' ht ht'
    obtain ⟨c', r1, r2, r3, r4⟩ := q1 c hc
    have h3 := q2 c' r1 t t' ((r4 m).symm.trans ht) ((r4 l).symm.trans ht')
    rw [r2]
    have h4 : (0 : ℝ) < p.scale j / ((n : ℝ) + 1) := by positivity
    have : (c'.originalRim.idxOf t : ℝ) < c'.originalRim.idxOf t' := by linarith
    exact_mod_cast this

/-- **Places in the limit are places at birth in another unit.** -/
theorem Group.unit : ∃ r : ℝ, 0 < r ∧ ∀ m l, valOf w m < 1 → valOf w l < 1 →
    valOf w m - valOf w l = r * (ent (lim p ω σ) b m - ent (lim p ω σ) b l) := by
  obtain ⟨ρ, hρ, b1, b2, -⟩ := H.birth
  have hπ := H.pos
  set π := P1295.nodePerim (.inr w)
  refine ⟨ρ / π, by positivity, fun m l hm hl => ?_⟩
  let tg : ℕ → ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → ℕ := fun m j c => (c.targetAt (p.finite j ω).2.1 m).getD 0
  have v : ∀ m, Tendsto (fun j => ((G j).map fun c => (c.disk.boundary.idxOf (tg m j c) : ℝ) / c.disk.filling.1).getD 0) atTop (𝓝 (valOf w m)) := fun m =>
    H.tends fun ε hε => by
      filter_upwards [H.flow.label m hε, H.targets m] with j h1 h2 c hc
      obtain ⟨t, ht, -⟩ := h2 c hc
      simp only [tg, ht, Option.getD_some]; exact h1 c hc t ht
  have e : ∀ m, Tendsto (fun j => ((G j).map fun c => (c.originalRim.idxOf (tg m j c) : ℝ) / c.originalRim.length).getD 0) atTop
      (𝓝 (ent (lim p ω σ) b m)) := fun m => H.tends fun ε hε => by
    filter_upwards [b2 m ε hε, H.targets m] with j h1 h2 c hc
    obtain ⟨t, ht, -⟩ := h2 c hc
    simp only [tg, ht, Option.getD_some]; exact h1 c hc t ht
  have q1 := H.tends (φ := fun j c => (c.disk.filling.1 : ℝ) / p.scale j) fun ε hε => H.flow.perim hε
  have q2 := H.tends (φ := fun j c => (c.originalRim.length : ℝ) / p.scale j) fun ε hε => b1 ε hε
  have key := tendsto_nhds_unique_of_eventuallyEq (((v m).sub (v l)).mul q1) (((e m).sub (e l)).mul q2) (by
    filter_upwards [H.flow.ex, H.rows hm, H.rows hl, H.line, H.size] with j ⟨c, hc⟩ h1 h2 h3 h4
    obtain ⟨t, t1, t2, t3, t4⟩ := h1 c hc
    obtain ⟨t', t1', t2', t3', t4'⟩ := h2 c hc
    obtain ⟨g1, g2, L, hA, hL⟩ := h3 c hc
    obtain ⟨n, n', hn⟩ := line_shift g2 g1 hA hL
    have k1 := hn t t3 (mem_line hL t2 t4)
    have k2 := hn t' t3' (mem_line hL t2' t4')
    have k3 : (c.disk.boundary.idxOf t : ℝ) - c.disk.boundary.idxOf t' = c.originalRim.idxOf t - c.originalRim.idxOf t' := by
      have k1 : (c.disk.boundary.idxOf t : ℝ) + n = c.originalRim.idxOf t + n' := by exact_mod_cast k1
      have k2 : (c.disk.boundary.idxOf t' : ℝ) + n = c.originalRim.idxOf t' + n' := by exact_mod_cast k2
      linarith
    have hp : (c.disk.filling.1 : ℝ) ≠ 0 := by exact_mod_cast (h4 c hc).1.ne'
    have hR : (c.originalRim.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_mem t3).ne'
    simp only [hc, Option.map_some, Option.getD_some, tg, t1, t1']
    rw [← sub_div, ← sub_div, div_mul_div_cancel₀ hp, div_mul_div_cancel₀ hR, k3])
  rw [div_mul_eq_mul_div, eq_div_iff hπ.ne', key]; ring

/-- **Between two labels the labels are dense.** -/
theorem Group.dense {l l' : ℕ} (hl' : valOf w l' < 1) {q r : ℝ} (h1 : valOf w l ≤ q) (hqr : q < r) (h2 : r ≤ valOf w l') :
    ∃ m, q < valOf w m ∧ valOf w m < r := by
  obtain ⟨u, hu, hU⟩ := H.unit
  have hl : valOf w l < 1 := by linarith
  obtain ⟨ρ, -, -, -, b3⟩ := H.birth
  set e := ent (lim p ω σ) b
  have k1 := hU l' l hl' hl
  have a0 : 0 ≤ (q - valOf w l) / u := div_nonneg (by linarith) hu.le
  have a1 : (q - valOf w l) / u < (r - valOf w l) / u := by gcongr
  have a2 : (r - valOf w l) / u ≤ e l' - e l := by rw [div_le_iff₀ hu]; linarith
  have a3 : e l' < 1 := Int.fract_lt_one _
  have a4 : 0 < e l := H.ent_pos l
  obtain ⟨m, m1, m2⟩ := (P1879.thick_many H.neat.thick H.fam.root (u := e l + (q - valOf w l) / u) (v := e l + (r - valOf w l) / u) (by linarith)
    (by linarith) (by linarith)).nonempty
  have m1 : e l + (q - valOf w l) / u < e m := m1
  have m2 : e m < e l + (r - valOf w l) / u := m2
  have hm : valOf w m < 1 := by
    obtain ⟨j, ⟨c, hc⟩, h3, h4, h5, h6, h7, h8, h9⟩ := (H.flow.ex.and ((H.rows hl).and ((H.rows hl').and (H.line.and ((H.targets m).and
      ((b3 l m (by linarith)).and ((b3 m l' (by linarith)).and (H.rim_iff m)))))))).exists
    obtain ⟨t, t1, t2, t3, t4⟩ := h3 c hc
    obtain ⟨t', t1', t2', t3', t4'⟩ := h4 c hc
    obtain ⟨g1, g2, L, hA, hL⟩ := h5 c hc
    obtain ⟨s, s1, s2⟩ := h6 c hc
    have h10 := line_between g2 (line_nodup g1 hL) hA t3 (mem_line hL t2 t4) t3' (mem_line hL t2' t4') s2 (h7 c hc t s t1 s1) (h8 c hc s t' s1 t1')
    refine (h9 c hc s s1).1 ?_
    rcases hL with h | ⟨a, h⟩
    · rw [h]; exact h10
    · rw [h]; exact List.mem_cons_of_mem _ h10
  have k2 := hU m l hm hl
  refine ⟨m, ?_, ?_⟩
  · have := (div_lt_iff₀ hu).1 (show (q - valOf w l) / u < e m - e l by linarith); linarith
  · have := (lt_div_iff₀ hu).1 (show e m - e l < (r - valOf w l) / u by linarith); linarith
end

end CriticalFK.P2140
