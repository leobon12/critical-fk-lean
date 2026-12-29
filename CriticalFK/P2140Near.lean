import CriticalFK.P2140Late

/-! P2140: the slots around one of the first labels (`Lay.near`), and the conditions `Mark` for large sizes (`Lay.mark`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2140
open I01 S48 S08 P656 P2046 P1153
open P1825 (Arc)
open P1879 (Line)
open P1294 (jumpSize)
open P1295 (nodePerim)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The numbers: places of three labels and of the approximate slot, and long sides. -/
theorem places {f it i₁ i₂ : ℕ} {X Y A B ε π P tol : ℝ} (hf0 : 0 < f) (w1 : |(it : ℝ) / f - X| < ε) (w2 : |(i₁ : ℝ) / f - A| < ε) (w3 : |(i₂ : ℝ) / f - B| < ε)
    (w4 : |(f : ℝ) / P - π| < π / 10) (hP : 0 < P) (hP' : 8 / (ε * π) < P) (hε : 0 < ε) (hπ : 0 < π) (ht : 0 < tol) (e1 : ε ≤ tol / 8) (e2 : A + 3 * ε ≤ X)
    (e3 : A + 3 * ε ≤ Y) (e4 : X + 3 * ε ≤ B) (e5 : Y + 3 * ε ≤ B) (hY0 : 0 ≤ Y) (hY1 : Y < 1) (a1 : X - 2 * tol < A) (a4 : B < X + 2 * tol) :
    ⌊Y * f⌋₊ < f ∧ (i₁ + 3 ≤ it ∧ i₁ + 3 ≤ ⌊Y * f⌋₊) ∧ (it + 3 ≤ i₂ ∧ ⌊Y * f⌋₊ + 3 ≤ i₂) ∧ ∀ n : ℕ, 5 / 2 * tol * π * P < n → i₂ < it + n ∧ it < i₁ + n := by
  have hf : (0 : ℝ) < f := by exact_mod_cast hf0
  have w1 := abs_lt.1 w1
  have w2 := abs_lt.1 w2
  have w3 := abs_lt.1 w3
  have w4 := abs_lt.1 w4
  have x1 : (X - ε) * f < it := by rw [← lt_div_iff₀ hf]; linarith [w1.1]
  have x2 : (it : ℝ) < (X + ε) * f := by rw [← div_lt_iff₀ hf]; linarith [w1.2]
  have x3 : (A - ε) * f < i₁ := by rw [← lt_div_iff₀ hf]; linarith [w2.1]
  have x4 : (i₁ : ℝ) < (A + ε) * f := by rw [← div_lt_iff₀ hf]; linarith [w2.2]
  have x5 : (B - ε) * f < i₂ := by rw [← lt_div_iff₀ hf]; linarith [w3.1]
  have x6 : (i₂ : ℝ) < (B + ε) * f := by rw [← div_lt_iff₀ hf]; linarith [w3.2]
  have y1 : 9 / 10 * π * P < f := by rw [← lt_div_iff₀ hP]; linarith [w4.1]
  have y2 : f < 11 / 10 * π * P := by rw [← div_lt_iff₀ hP]; linarith [w4.2]
  have y3 : 4 < ε * f := by
    rw [div_lt_iff₀ (by positivity)] at hP'
    have := mul_lt_mul_of_pos_left y1 hε
    linarith
  have hY1 : Y * f < f := by nlinarith
  have z4 := Nat.floor_le (show 0 ≤ Y * f by positivity)
  have z5 := Nat.lt_floor_add_one (Y * f)
  have g1 := mul_le_mul_of_nonneg_right e2 hf.le
  have g2 := mul_le_mul_of_nonneg_right e3 hf.le
  have g3 := mul_le_mul_of_nonneg_right e4 hf.le
  have g4 := mul_le_mul_of_nonneg_right e5 hf.le
  refine ⟨(Nat.floor_lt (by positivity)).2 hY1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun n hn => ?_⟩
  · have : (i₁ : ℝ) + 3 ≤ it := by linarith
    exact_mod_cast this
  · have : (i₁ : ℝ) + 3 ≤ ⌊Y * f⌋₊ := by linarith
    exact_mod_cast this
  · have : (it : ℝ) + 3 ≤ i₂ := by linarith
    exact_mod_cast this
  · have : (⌊Y * f⌋₊ : ℝ) + 3 ≤ i₂ := by linarith
    exact_mod_cast this
  have k0 : 9 / 4 * tol * f ≤ 5 / 2 * tol * π * P := by
    have h2 := mul_lt_mul_of_pos_left y2 ht
    have h3 : 0 < tol * π * P := by positivity
    linarith
  have k1 : (B + ε - (X - ε)) * f ≤ 9 / 4 * tol * f := mul_le_mul_of_nonneg_right (by linarith) hf.le
  have k2 : (X + ε - (A - ε)) * f ≤ 9 / 4 * tol * f := mul_le_mul_of_nonneg_right (by linarith) hf.le
  constructor
  · have : (i₂ : ℝ) < it + n := by linarith
    exact_mod_cast this
  · have : (it : ℝ) < i₁ + n := by linarith
    exact_mod_cast this

section
variable {T : Table} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))} {W : S12.Address → S12.PrimaryNode} {tol : ℝ} {N : ℕ}
  {σ : ℕ → ℕ} {y : ℕ → ℝ}

/-- Two labels on both sides of a label and of its approximate value. -/
theorem Marks.pick {K : S12.Address → Prop} (M : Marks T W tol N σ y K) {s : Bool} {b : List ℕ}
    {E : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))}
    {β : ℕ} (g : Group p ω s b E G β (W [])) {l : ℕ} (hl : l < N) : ∃ (m₁ m₂ : ℕ) (ε : ℝ),
      (valOf (W []) (σ l) - 2 * tol < valOf (W []) m₁ ∧ valOf (W []) m₂ < valOf (W []) (σ l) + 2 * tol ∧ valOf (W []) m₂ < 1) ∧
      0 < ε ∧ ε ≤ tol / 8 ∧ valOf (W []) m₁ + 3 * ε ≤ valOf (W []) (σ l) ∧ valOf (W []) m₁ + 3 * ε ≤ y l ∧
      valOf (W []) (σ l) + 3 * ε ≤ valOf (W []) m₂ ∧ y l + 3 * ε ≤ valOf (W []) m₂ := by
  have ht := M.pos
  obtain ⟨c1, c2, c3⟩ := M.close l hl
  obtain ⟨i₁, i₂, b1, b2, b3⟩ := M.between l hl
  obtain ⟨i₃, i₄, b4, b5, b6⟩ := g.around (m := σ l) (by linarith)
  set X := valOf (W []) (σ l)
  set Y := y l
  set V := valOf (W [])
  have c1 := abs_lt.1 c1
  obtain ⟨m₁, a1, a2, a3⟩ : ∃ m₁, X - 2 * tol < V m₁ ∧ V m₁ < X ∧ V m₁ < Y := by
    obtain ⟨i, hi, hi'⟩ : ∃ i, V i < X ∧ V i < Y := by
      rcases lt_or_ge X Y with h | h
      exacts [⟨i₃, b4, b4.trans h⟩, ⟨i₁, b1.trans_le h, b1⟩]
    obtain ⟨m, h1, h2⟩ := g.dense (l := i) (l' := σ l) (q := max (X - 2 * tol) (V i)) (r := min X Y) (by linarith) (le_max_right _ _)
      (max_lt (lt_min (by linarith) (by linarith [c1.2])) (lt_min hi hi')) (min_le_left _ _)
    exact ⟨m, (le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  obtain ⟨m₂, a4, a5, a6, a7⟩ : ∃ m₂, V m₂ < X + 2 * tol ∧ X < V m₂ ∧ Y < V m₂ ∧ V m₂ < 1 := by
    obtain ⟨i, hi, hi', hi1⟩ : ∃ i, X < V i ∧ Y < V i ∧ V i < 1 := by
      rcases lt_or_ge X Y with h | h
      exacts [⟨i₂, h.trans b2, b2, b3⟩, ⟨i₄, b5, h.trans_lt b5, b6⟩]
    obtain ⟨m, h1, h2⟩ := g.dense (l := σ l) (l' := i) (q := max X Y) (r := min (X + 2 * tol) (V i)) hi1 (le_max_left _ _)
      (max_lt (lt_min (by linarith) hi) (lt_min (by linarith [c1.1]) hi')) (min_le_right _ _)
    exact ⟨m, h2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1, (h2.trans_le (min_le_right _ _)).trans hi1⟩
  have a0 : V m₁ < 1 := by linarith
  obtain ⟨ε, h0, h1, h2, h3, h4, h5⟩ := small5 (show 0 < tol / 8 by linarith) (show 0 < (X - V m₁) / 3 by linarith) (show 0 < (Y - V m₁) / 3 by linarith)
      (show 0 < (V m₂ - X) / 3 by linarith) (show 0 < (V m₂ - Y) / 3 by linarith)
  exact ⟨m₁, m₂, ε, ⟨a1, a4, a7⟩, h0, h1, by linarith, by linarith, by linarith, by linarith⟩

/-- **The slots around one label.** -/
theorem Lay.near (H : Lay p ω T G W) (M : Marks T W tol N σ y (Often G)) {l : ℕ} (hl : l < N) : ∀ᶠ j in atTop, ∀ d, G j = some d →
    ∃ t u v₁ v₂, d.targetAt (p.finite j ω).2.1 (σ l) = some t ∧ t ∈ d.eligible ∧
      d.disk.boundary[P1193.slotOf d.disk.filling.1 (.inr (y l))]? = some u ∧ u ∈ d.eligible ∧ Around (p.finite j ω).2.1 T d N σ t u v₁ v₂ := by
  obtain ⟨s, b, E, β, g⟩ := H.root
  have ht := M.pos
  obtain ⟨c1, c2, c3⟩ := M.close l hl
  have hπ := g.pos
  obtain ⟨m₁, m₂, ε, ⟨a1, a4, a7⟩, hε, e1, e2, e3, e4, e5⟩ := M.pick g hl
  have c1 := abs_lt.1 c1
  have a0 : valOf (W []) m₁ < 1 := by linarith
  filter_upwards [H.pre, H.same M hl a0 a7 (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith), H.mid M hl a1 a4, H.longs M hπ,
    g.rows (m := σ l) (by linarith), g.rows a0, g.rows a7, g.line, g.size, g.flow.label (σ l) hε, g.flow.label m₁ hε, g.flow.label m₂ hε,
    g.flow.perim (show 0 < nodePerim (.inr (W [])) / 10 by linarith), g.typ.base.scale.eventually_gt_atTop 0,
    g.typ.base.scale.eventually_gt_atTop (8 / (ε * nodePerim (.inr (W []))))]
    with j j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 hP hP' d hd
  obtain ⟨t, t1, t2, t3, t4⟩ := j4 d hd
  obtain ⟨v₁, p1, p2, p3, p4⟩ := j5 d hd
  obtain ⟨v₂, q1, q2, q3, q4⟩ := j6 d hd
  obtain ⟨n1, n2, L, hA, hL⟩ := j7 d hd
  have P := j0 d hd
  obtain ⟨z0, r1, r2, r3⟩ := places (j8 d hd).1 (j9 d hd t t1) (j10 d hd v₁ p1) (j11 d hd v₂ q1) (j12 d hd) hP hP' hε hπ ht e1 e2 e3 e4 e5
    (by linarith [c1.2]) (by linarith [c1.1]) a1 a4
  have z1 : P1193.slotOf d.disk.filling.1 (.inr (y l)) = ⌊y l * d.disk.filling.1⌋₊ := min_eq_left z0.le
  have z2 : ⌊y l * d.disk.filling.1⌋₊ < d.disk.boundary.length := by rw [boundary_length]; exact z0
  obtain ⟨u, hu', hu⟩ : ∃ u, d.disk.boundary[⌊y l * d.disk.filling.1⌋₊]? = some u ∧ u ∈ d.disk.boundary := ⟨_, List.getElem?_eq_getElem z2, List.getElem_mem z2⟩
  have z3 : d.disk.boundary.idxOf u = ⌊y l * d.disk.filling.1⌋₊ := by
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hu'
    exact n1.idxOf_getElem _ h
  rw [← z3] at r1 r2
  have huR := old_between n2 n1 hA hL p3 (mem_line hL p2 p4) q3 (mem_line hL q2 q4) hu (by omega) (by omega)
  refine ⟨t, u, v₁, v₂, t1, (P.clear t).2 ⟨t3, t2⟩, by rw [z1]; exact hu', (P.clear u).2 ⟨huR, hu⟩,
    ⟨(P.clear _).2 ⟨p3, p2⟩, (P.clear _).2 ⟨q3, q2⟩⟩, r1, r2, fun a c ha hc hk => ?_, fun a i w Bs c n hr hc hk hn m hm o => ?_⟩
  · obtain ⟨h1, h2⟩ := j1 a ha d hd hk c hc t v₁ v₂ t1 p1 q1
    exact ⟨h1, h2, fun i hi r hr _ hrc k1 k2 => j2 a ha i hi d hd hk c hc t v₁ v₂ r t1 p1 q1 hr hrc k1 k2⟩
  · exact r3 _ (j3 _ ⟨w, Bs, hr⟩ a i rfl d hd hk c hc w Bs hr n hn m hm o)

/-- **The conditions on the labels hold for large sizes.** -/
theorem Lay.mark (H : Lay p ω T G W) (M : Marks T W tol N σ y (Often G)) : ∀ᶠ j in atTop, ∀ d, G j = some d →
    Mark (p.finite j ω).2.1 T d N σ fun l => P1193.slotOf d.disk.filling.1 (.inr (y l)) := by
  obtain ⟨s, b, E, β, g⟩ := H.root
  have h1 : ∀ᶠ j in atTop, ∀ l ∈ Iio N, ∀ m ∈ Iio (σ l), ∀ d, G j = some d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t →
      (t ∈ d.disk.boundary ↔ valOf (W []) m < 1) :=
    (eventually_all_finite (finite_Iio N)).2 fun l _ => (eventually_all_finite (finite_Iio _)).2 fun m _ => g.rim_iff m
  have h2 : ∀ᶠ j in atTop, ∀ l ∈ Iio N, ∀ d, G j = some d → ∃ t, d.targetAt (p.finite j ω).2.1 (σ l) = some t ∧ t ∈ d.originalRim :=
    (eventually_all_finite (finite_Iio N)).2 fun l _ => g.targets (σ l)
  have h3 : ∀ᶠ j in atTop, ∀ a ∈ {a | InT T a}, ∀ l ∈ Iio N, ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a → ∀ c, descendCaller (p.finite j ω).2.1 d a = some c →
      ∀ t, d.targetAt (p.finite j ω).2.1 (σ l) = some t → (t ∈ c.disk.boundary ↔ valOf (W a) (σ l) < 1) :=
    (eventually_all_finite (inT_finite T)).2 fun a ha => (eventually_all_finite (finite_Iio N)).2 fun l _ => H.fate ha (σ l)
  have h4 : ∀ᶠ j in atTop, ∀ a ∈ {a | InT T a}, ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a → ∃ l < N, valOf (W a) (σ l) < 1 :=
    (eventually_all_finite (inT_finite T)).2 fun a ha => often_split fun h => .of_forall fun _ => M.seen a ha h
  have h5 := (eventually_all_finite (finite_Iio N)).2 fun l hl => H.near M (l := l) hl
  filter_upwards [H.pre, h1, h2, h3, h4, h5] with j j0 j1 j2 j3 j4 j5 d hd
  refine ⟨j0 d hd, fun l hl m hm t ht hb => M.first l hl m hm ((j1 l hl m hm d hd t ht).1 hb), fun a c ha hc hk => ?_, fun l hl => j5 l hl d hd⟩
  obtain ⟨l, hl, h⟩ := j4 a ha d hd hk
  obtain ⟨t, ht, -⟩ := j2 l hl d hd
  exact ⟨l, hl, t, ht, (j3 a ha l hl d hd hk c hc t ht).2 h⟩
end

end CriticalFK.P2140
