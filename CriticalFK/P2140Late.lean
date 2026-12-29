import CriticalFK.P2140Lead
import CriticalFK.P2140Spread

/-! P2140: the conditions `Mark` on the labels of an entry hold for all large sizes, if the nodes of the callers below the entry converge, the callers which
keep the list are families, and the limit has the corresponding properties (`Marks`). -/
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

/-! ### More on one family -/

section group
variable {σ : Bool} {b : List ℕ}
  {E : ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))}
  {β : ℕ} {w : S12.PrimaryNode}

/-- Strict order of places in the limit is seen for large sizes. -/
theorem Group.less (H : Group p ω σ b E G β w) {m l : ℕ} (h : valOf w m < valOf w l) : ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ t t',
    c.targetAt (p.finite j ω).2.1 m = some t → c.targetAt (p.finite j ω).2.1 l = some t' → c.disk.boundary.idxOf t < c.disk.boundary.idxOf t' := by
  filter_upwards [H.flow.label m (half_pos (sub_pos.2 h)), H.flow.label l (half_pos (sub_pos.2 h)), H.size] with j h1 h2 h3 c hc t t' ht ht'
  have h4 := (abs_lt.1 (h1 c hc t ht)).2
  have h5 := (abs_lt.1 (h2 c hc t' ht')).1
  have h0 : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast (h3 c hc).1
  have h6 := (div_lt_div_iff_of_pos_right h0).1 (show (c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 < (c.disk.boundary.idxOf t' : ℝ) / c.disk.filling.1 by linarith)
  exact_mod_cast h6

/-- A label on the boundary has labels on both sides. -/
theorem Group.around (H : Group p ω σ b E G β w) {m : ℕ} (h : valOf w m < 1) : ∃ i i', valOf w i < valOf w m ∧ valOf w m < valOf w i' ∧ valOf w i' < 1 := by
  obtain ⟨i, i', h0, h1, h2, h3⟩ := H.fam.label m
  obtain ⟨u, hu, hU⟩ := H.unit
  obtain ⟨j, ⟨c, hc⟩, h4, h5, h6, h7, h8, h9, h10⟩ := (H.flow.ex.and (h3.and (H.mem.and ((H.rows h).and ((H.targets i).and ((H.targets i').and
    ((H.rim_iff i).and (H.rim_iff i')))))))).exists
  obtain ⟨t, t1, t2, -⟩ := h6 c hc
  obtain ⟨g, g1, -⟩ := h7 c hc
  obtain ⟨g', g2, -⟩ := h8 c hc
  obtain ⟨L, ⟨-, hL⟩, k1, k2⟩ := h4 c (h5 c hc) t t1 t2 g g' g1 g2
  have hin : ∀ y ∈ L, y ∈ c.disk.boundary := fun y hy => by
    rcases hL with h | ⟨a, h⟩
    · rw [h]; exact hy
    · rw [h]; exact List.mem_cons_of_mem _ hy
  have v1 := (h9 c hc g g1).1 (hin g k1)
  have v2 := (h10 c hc g' g2).1 (hin g' k2)
  have e1 := hU m i h v1
  have e2 := hU i' m v2 h
  have p1 := mul_pos hu (sub_pos.2 h1)
  have p2 := mul_pos hu (sub_pos.2 h2)
  exact ⟨i, i', by linarith, by linarith, v2⟩
end group

/-! ### An entry and the callers below it -/

/-- The callers at the address a below the callers G j. -/
def down (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))) (a : S12.Address) (j : ℕ) :
    Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1)) := (G j).bind fun d => descendCaller (p.finite j ω).2.1 d a

/-- For infinitely many sizes all callers down to a keep the list. -/
def Often (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))) (a : S12.Address) : Prop :=
  ∃ᶠ j in atTop, ∃ d, G j = some d ∧ Keeps (p.finite j ω).2.1 d a

structure Lay (p : PrimaryData Ω) (ω : Ω) (T : Table) (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1)))
    (W : S12.Address → S12.PrimaryNode) : Prop where
  flow : ∀ a, Flow (fun j => p.finite j ω) p.scale (down G a) (Encodable.encode a) (W a)
  root : ∃ σ b E β, Group p ω σ b E G β (W [])
  node : ∀ a, InT T a → Often G a → ∃ σ b E β, Group p ω σ b E (down G a) β (W a)
  ring : ∀ a, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ c, down G a j = some c → ∀ e ∈ callerTrace (p.finite j ω).2.1 c, ∀ side runs,
      e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * p.scale j
  life : ∀ a, life (W a) ≠ ⊤
  pre : ∀ᶠ j in atTop, ∀ d, G j = some d → Pre (p.finite j ω).2.1 T d

/-- The labels σ and their approximate values y. -/
structure Marks (T : Table) (W : S12.Address → S12.PrimaryNode) (tol : ℝ) (N : ℕ) (σ : ℕ → ℕ) (y : ℕ → ℝ) (K : S12.Address → Prop) : Prop where
  pos : 0 < tol
  close : ∀ j < N, |valOf (W []) (σ j) - y j| < tol ∧ tol < valOf (W []) (σ j) ∧ valOf (W []) (σ j) < 1 - tol
  between : ∀ j < N, ∃ l l', valOf (W []) l < y j ∧ y j < valOf (W []) l' ∧ valOf (W []) l' < 1
  first : ∀ j < N, ∀ m < σ j, valOf (W []) m < 1 → ∃ i < j, m = σ i
  apart : ∀ a, InT T a → K a → ∀ j < N, ∀ m, valOf (W []) m < 1 → |valOf (W []) (σ j) - valOf (W []) m| ≤ 2 * tol →
    (valOf (W a) (σ j) < 1 ↔ valOf (W a) m < 1)
  seen : ∀ a, InT T a → K a → ∃ j < N, valOf (W a) (σ j) < 1
  room : ∀ a i, InT T (a ++ [i]) → K a → 0 < nodePerim (.inr (W (a ++ [i]))) ∧ ∃ s q : ℝ≥0, s < q ∧
    (∀ r, jumpSize (path (W a)) r = nodePerim (.inr (W (a ++ [i]))) → r = s) ∧ ∀ t < q, ∀ o, 3 * tol * nodePerim (.inr (W [])) ≤ path (W a) t o

theorem small5 {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ ε ≤ b ∧ ε ≤ c ∧ ε ≤ d ∧ ε ≤ e := by
  refine ⟨min a (min b (min c (min d e))), by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem inT_finite (T : Table) : {a | InT T a}.Finite := by
  refine ((T.map Prod.fst).toFinset.finite_toSet).subset ?_
  rintro a ⟨w, Bs, h⟩
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩)

section
variable {T : Table} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))} {W : S12.Address → S12.PrimaryNode} {tol : ℝ} {N : ℕ}
  {σ : ℕ → ℕ} {y : ℕ → ℝ}

theorem often_split {a : S12.Address} {R : ℕ → Prop} (h : Often G a → ∀ᶠ j in atTop, R j) :
    ∀ᶠ j in atTop, ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a → R j := by
  by_cases h0 : Often G a
  · exact (h h0).mono fun j hj _ _ _ => hj
  · exact (not_frequently.1 h0).mono fun j hj d h1 h2 => absurd ⟨d, h1, h2⟩ hj

theorem down_some {j : ℕ} {d c} {a : S12.Address} (h : G j = some d) (hc : descendCaller (p.finite j ω).2.1 d a = some c) : down G a j = some c := by
  unfold down; rw [h]; exact hc

/-- **Fate of a label** at a caller which keeps the list. -/
theorem Lay.fate (H : Lay p ω T G W) {a : S12.Address} (ha : InT T a) (m : ℕ) : ∀ᶠ j in atTop, ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a →
    ∀ c, descendCaller (p.finite j ω).2.1 d a = some c → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → (t ∈ c.disk.boundary ↔ valOf (W a) m < 1) := by
  have h1 := often_split (G := G) (a := a) (R := fun j => ∀ c, down G a j = some c → ∀ t, c.targetAt (p.finite j ω).2.1 m = some t →
      (t ∈ c.disk.boundary ↔ valOf (W a) m < 1)) fun h => by
    obtain ⟨s, b, E, β, g⟩ := H.node a ha h
    exact g.rim_iff m
  filter_upwards [h1, H.pre] with j h1 h2 d hd hk c hc t ht
  exact h1 d hd hk c (down_some hd hc) t (((h2 d hd).below a c ha hc hk).lab m ▸ ht)

/-- **Long sides up to the listed births.** -/
theorem Lay.long (H : Lay p ω T G W) (M : Marks T W tol N σ y (Often G)) {a : S12.Address} {i : ℕ} (ha : InT T (a ++ [i])) {κ : ℝ}
    (hκ : κ < 3 * tol * nodePerim (.inr (W []))) : ∀ᶠ j in atTop, ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a →
      ∀ c, descendCaller (p.finite j ω).2.1 d a = some c → ∀ w Bs, (a ++ [i],w,Bs) ∈ T → ∀ n, stepOf (p.finite j ω).2.1 c w = some n → ∀ m ≤ n, ∀ o,
        κ * p.scale j < (P661.callerSides (p.finite j ω).2.1 c m).get o := by
  have h1 := often_split (G := G) (a := a) (R := fun j => ∀ c n, down G a j = some c →
      (∃ d w Bs, G j = some d ∧ descendCaller (p.finite j ω).2.1 d a = some c ∧ (a ++ [i],w,Bs) ∈ T ∧ stepOf (p.finite j ω).2.1 c w = some n) →
      ∀ m ≤ n, ∀ o, κ * p.scale j < (P661.callerSides (p.finite j ω).2.1 c m).get o) fun h => by
    obtain ⟨h0, s, q, h1, h2, h3⟩ := M.room a i ha h
    refine (H.flow a).sides (H.ring a) (H.life a) h0 h2 h1 h3 hκ fun ε hε => ?_
    filter_upwards [H.pre, (H.flow (a ++ [i])).perim hε] with j j1 j2
    rintro c n hc ⟨d, w, Bs, k1, k2, k3, k4⟩
    obtain ⟨n', e, k5, k6, k7⟩ := (j1 d k1).kid a i w Bs c k3 k2
    cases k4.symm.trans k5
    refine ⟨e, k6, ?_⟩
    have := j2 _ (down_some k1 k7)
    rwa [P505.detachedCaller_disk] at this
  filter_upwards [h1] with j h1 d hd hk c hc w Bs hr n hn
  exact h1 d hd hk c n (down_some hd hc) ⟨d, w, Bs, hd, hc, hr, hn⟩

/-- Labels at close places have the same fate. -/
theorem Lay.same (H : Lay p ω T G W) (M : Marks T W tol N σ y (Often G)) {l m₁ m₂ : ℕ} (hl : l < N) (a0 : valOf (W []) m₁ < 1) (a7 : valOf (W []) m₂ < 1)
    (a1 : |valOf (W []) (σ l) - valOf (W []) m₁| ≤ 2 * tol) (a2 : |valOf (W []) (σ l) - valOf (W []) m₂| ≤ 2 * tol) : ∀ᶠ j in atTop, ∀ a, InT T a → ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a → ∀ c, descendCaller (p.finite j ω).2.1 d a = some c →
      ∀ t v₁ v₂, d.targetAt (p.finite j ω).2.1 (σ l) = some t → d.targetAt (p.finite j ω).2.1 m₁ = some v₁ → d.targetAt (p.finite j ω).2.1 m₂ = some v₂ →
        (t ∈ c.disk.boundary ↔ v₁ ∈ c.disk.boundary) ∧ (t ∈ c.disk.boundary ↔ v₂ ∈ c.disk.boundary) := by
  refine (eventually_all_finite (inT_finite T)).2 fun a ha => ?_
  have key := often_split (G := G) (a := a) (R := fun _ => (valOf (W a) (σ l) < 1 ↔ valOf (W a) m₁ < 1) ∧ (valOf (W a) (σ l) < 1 ↔ valOf (W a) m₂ < 1)) fun h =>
    .of_forall fun _ => ⟨M.apart a ha h l hl m₁ a0 a1, M.apart a ha h l hl m₂ a7 a2⟩
  filter_upwards [H.fate ha (σ l), H.fate ha m₁, H.fate ha m₂, key] with j j1 j2 j3 j4 d hd hk c hc t v₁ v₂ k1 k2 k3
  rw [j1 d hd hk c hc t k1, j2 d hd hk c hc v₁ k2, j3 d hd hk c hc v₂ k3]
  exact j4 d hd hk

/-- One of the first N labels between two close labels. -/
theorem Lay.mid (H : Lay p ω T G W) (M : Marks T W tol N σ y (Often G)) {l m₁ m₂ : ℕ} (hl : l < N) (a1 : valOf (W []) (σ l) - 2 * tol < valOf (W []) m₁)
    (a4 : valOf (W []) m₂ < valOf (W []) (σ l) + 2 * tol) : ∀ᶠ j in atTop, ∀ a, InT T a → ∀ i ∈ Iio N, ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a → ∀ c, descendCaller (p.finite j ω).2.1 d a = some c →
      ∀ t v₁ v₂ r, d.targetAt (p.finite j ω).2.1 (σ l) = some t → d.targetAt (p.finite j ω).2.1 m₁ = some v₁ → d.targetAt (p.finite j ω).2.1 m₂ = some v₂ →
        d.targetAt (p.finite j ω).2.1 (σ i) = some r → r ∈ c.disk.boundary → d.disk.boundary.idxOf v₁ ≤ d.disk.boundary.idxOf r →
        d.disk.boundary.idxOf r ≤ d.disk.boundary.idxOf v₂ → t ∈ c.disk.boundary := by
  obtain ⟨s, b, E, β, g⟩ := H.root
  have ht := M.pos
  refine (eventually_all_finite (inT_finite T)).2 fun a ha => (eventually_all_finite (finite_Iio N)).2 fun i hi => ?_
  obtain ⟨-, -, g3⟩ := M.close i hi
  have hi1 : valOf (W []) (σ i) < 1 := by linarith
  by_cases h0 : |valOf (W []) (σ l) - valOf (W []) (σ i)| ≤ 2 * tol
  · have key := often_split (G := G) (a := a) (R := fun _ => (valOf (W a) (σ l) < 1 ↔ valOf (W a) (σ i) < 1)) fun h =>
      .of_forall fun _ => M.apart a ha h l hl (σ i) hi1 h0
    filter_upwards [H.fate ha (σ l), H.fate ha (σ i), key] with j j1 j2 j4 d hd hk c hc t v₁ v₂ r k1 _ _ k4 hr _ _
    rw [j1 d hd hk c hc t k1, j4 d hd hk, ← j2 d hd hk c hc r k4]; exact hr
  · rw [abs_le, not_and_or, not_le, not_le] at h0
    rcases h0 with h0 | h0
    · filter_upwards [g.less (show valOf (W []) m₂ < valOf (W []) (σ i) by linarith)] with j j1 d hd _ c _ t v₁ v₂ r _ _ k3 k4 _ _ h
      exact absurd h (not_le.2 (j1 d hd v₂ r k3 k4))
    · filter_upwards [g.less (show valOf (W []) (σ i) < valOf (W []) m₁ by linarith)] with j j1 d hd _ c _ t v₁ v₂ r _ k2 _ k4 _ h _
      exact absurd h (not_le.2 (j1 d hd r v₁ k4 k2))

/-- Long sides up to all listed births. -/
theorem Lay.longs (H : Lay p ω T G W) (M : Marks T W tol N σ y (Often G)) (hπ : 0 < nodePerim (.inr (W []))) : ∀ᶠ j in atTop, ∀ a ∈ {a | InT T a}, ∀ a' i, a = a' ++ [i] → ∀ d, G j = some d → Keeps (p.finite j ω).2.1 d a' →
      ∀ c, descendCaller (p.finite j ω).2.1 d a' = some c → ∀ w Bs, (a' ++ [i],w,Bs) ∈ T → ∀ n, stepOf (p.finite j ω).2.1 c w = some n → ∀ m ≤ n, ∀ o,
        5 / 2 * tol * nodePerim (.inr (W [])) * p.scale j < (P661.callerSides (p.finite j ω).2.1 c m).get o := by
  refine (eventually_all_finite (inT_finite T)).2 fun a ha => ?_
  rcases List.eq_nil_or_concat a with h0 | ⟨a', i, h0⟩
  · exact .of_forall fun j a' i h1 => by rw [h0] at h1; simp at h1
  · rw [List.concat_eq_append] at h0
    subst h0
    filter_upwards [H.long M ha (κ := 5 / 2 * tol * nodePerim (.inr (W []))) (by have := mul_pos M.pos hπ; nlinarith)] with j hj a'' i' h1
    obtain ⟨rfl, h2⟩ := List.append_inj' h1 rfl
    cases h2
    exact hj

end

end CriticalFK.P2140
