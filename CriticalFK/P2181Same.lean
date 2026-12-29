import CriticalFK.P2181Vals
import CriticalFK.P2181Core
import CriticalFK.P2153Defs

/-! P2181: **pairs of interfaces with the same limit traces and the same common places have the same branches** (`same_of`). The list of the limits of the branches is read from the trace: its members are the
constants on which the trace lies, its order is that of the last places. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 P965 P1645 P1647

variable {P : ℕ → ℝ} {F G F' G' : ℕ → List (ℕ × ℕ)}

/-- The last trace of w stands before some trace of w'. -/
def Before (T : ℝ → ℝ → Prop) (τ : Bool) (w w' : ℝ) : Prop := ∃ φ', T φ' (w' + sg τ * φ') ∧ ∀ φ, T φ (w + sg τ * φ) → φ < φ'

/-- What is read from the trace. -/
structure Form (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (τ : Bool) (ws : List ℝ) : Prop where
  way : ∀ σ a φ, Com P F G σ a φ → σ = τ
  none : (¬ ∃ σ a φ, Com P F G σ a φ) → τ = false
  order : ws.Pairwise (Before (Trace P F G) τ)
  mem : ∀ w, w ∈ ws ↔ ∃ φ, Trace P F G φ (w + sg τ * φ)
  read : ∀ᶠ j in atTop, transportReversed (F j) (G j) = τ ∧ (transportValues (F j) (G j) τ).length = ws.length
  lim : ∀ ρ : ℕ, Tendsto (fun j => ((((transportValues (F j) (G j) τ)[ρ]?).getD 0 : ℤ) : ℝ) / P j) atTop (𝓝 ((ws[ρ]?).getD 0))

namespace Listed
variable {σ : Bool} {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ}

theorem slot (R : Listed P F G σ lo hi c l r o) (i : Fin N) (x : ℕ → ℤ) (hx : ∀ᶠ j in atTop, lo i j ≤ x j ∧ x j < hi i j) :
    ∃ d b : ℕ → ℕ, ∀ᶠ j in atTop, (d j : ℤ) = x j ∧ Hit (F j) (G j) (d j) (b j) ∧ val σ (d j) (b j) = c i j := by
  refine ⟨fun j => (x j).toNat, fun j => (c i j + sg σ * x j).toNat, ?_⟩
  filter_upwards [hx, R.alive, R.nat, R.hit] with j a1 a2 a3 a4
  have h1 : ((x j).toNat : ℤ) = x j := Int.toNat_of_nonneg ((a2 i).1.trans a1.1)
  have h2 : ((c i j + sg σ * x j).toNat : ℤ) = c i j + sg σ * x j := Int.toNat_of_nonneg (a3 i _ a1.1 a1.2)
  refine ⟨h1, (a4 _ _).2 ⟨i, by rw [h1]; exact a1.1, by rw [h1]; exact a1.2, by rw [h1, h2]⟩, ?_⟩
  unfold val; rw [h1, h2]; ring

/-- Runs with the same limit constant have the same constant. -/
theorem tell_lim (R : Listed P F G σ lo hi c l r o) (L : Lone P F G σ) {i k : Fin N} (h : o i = o k) : ∀ᶠ j in atTop, c i j = c k j := by
  obtain ⟨d, b, h1⟩ := R.slot i (lo i) (R.alive.mono fun j a => ⟨le_rfl, (a i).2⟩)
  obtain ⟨d', b', h2⟩ := R.slot k (lo k) (R.alive.mono fun j a => ⟨le_rfl, (a k).2⟩)
  have h3 := L d b d' b' (h1.mono fun j a => a.2.1) (h2.mono fun j a => a.2.1) (.inl ?_)
  · filter_upwards [h1, h2, h3] with j a1 a2 a3
    rw [← a1.2.2, ← a2.2.2, a3]
  · have := (R.lim_c i).sub (R.lim_c k)
    rw [h, sub_self] at this
    refine this.congr' ?_
    filter_upwards [h1, h2] with j a1 a2
    rw [a1.2.2, a2.2.2]; push_cast; ring

theorem lim_same (R : Listed P F G σ lo hi c l r o) {i k : Fin N} (h : ∀ᶠ j in atTop, c i j = c k j) : o i = o k :=
  tendsto_nhds_unique (R.lim_c i) ((R.lim_c k).congr' (h.mono fun j a => by dsimp only; rw [a]))

/-- The run in which the last place with the constant of i stands. -/
theorem top (R : Listed P F G σ lo hi c l r o) (i : Fin N) : ∃ m, (∀ᶠ j in atTop, c m j = c i j) ∧ ∀ k, (∀ᶠ j in atTop, c k j = c i j) → ∀ᶠ j in atTop, hi k j ≤ hi m j := by
  have key : ∀ s : Finset (Fin N), s.Nonempty → ∃ m ∈ s, ∀ k ∈ s, ∀ᶠ j in atTop, hi k j ≤ hi m j := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, by simp, fun k hk => by rw [Finset.mem_singleton.1 hk]; exact .of_forall fun _ => le_rfl⟩
    | cons a s ha hs ih =>
      obtain ⟨m, hm, h⟩ := ih
      rcases R.order m a with q | q
      · refine ⟨a, Finset.mem_cons_self a s, fun k hk => ?_⟩
        rcases Finset.mem_cons.1 hk with rfl | hk
        · exact .of_forall fun _ => le_rfl
        · filter_upwards [h k hk, q] with j a1 a2; omega
      · refine ⟨m, Finset.mem_cons_of_mem hm, fun k hk => ?_⟩
        rcases Finset.mem_cons.1 hk with rfl | hk
        · exact q
        · exact h k hk
  obtain ⟨m, hm, h⟩ := key (Finset.univ.filter fun k => ∀ᶠ j in atTop, c k j = c i j) ⟨i, by simp⟩
  exact ⟨m, (Finset.mem_filter.1 hm).2, fun k hk => h k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)⟩

/-- The last place with the constant of i, with its limit. -/
theorem last (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (i : Fin N) : ∃ (d b : ℕ → ℕ) (φ : ℝ), (∀ᶠ j in atTop, Last (F j) (G j) σ (d j) (b j) ∧ val σ (d j) (b j) = c i j) ∧
    Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) ∧ (∀ k, (∀ᶠ j in atTop, c k j = c i j) → r k ≤ φ) ∧ Trace P F G φ (o i + sg σ * φ) := by
  obtain ⟨m, h1, h2⟩ := R.top i
  obtain ⟨d, b, h3⟩ := R.slot m (fun j => hi m j - 1) (R.alive.mono fun j a => ⟨by have := (a m).2; omega, by omega⟩)
  have hinv : Tendsto (fun j => (1 : ℝ) / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have hd : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 (r m)) := by
    have hh : Tendsto (fun j => ((hi m j : ℝ) - 1) / P j) atTop (𝓝 (r m)) := by simpa [sub_div] using (R.lim_hi m).sub hinv
    refine hh.congr' (h3.mono fun j a => ?_)
    have : ((d j : ℤ) : ℝ) = ((hi m j - 1 : ℤ) : ℝ) := by rw [a.1]
    rw [Int.cast_natCast] at this
    dsimp only; rw [this]; push_cast; ring
  refine ⟨d, b, r m, ?_, hd, fun k hk => ?_, (R.trace_iff hP).2 ⟨m, (R.le hP m).2, le_rfl, by rw [R.lim_same h1]⟩⟩
  · have h4 : ∀ᶠ j in atTop, ∀ k, c k j = c i j → hi k j ≤ hi m j := eventually_all.2 fun k => by
      rcases R.tell k i with q | q
      · exact (h2 k q).mono fun j a _ => a
      · exact q.mono fun j a e => (a e).elim
    filter_upwards [h1, h3, h4, R.hit] with j a1 a2 a3 a4
    refine ⟨⟨a2.2.1, fun d' b' k1 k2 => ?_⟩, a2.2.2.trans a1⟩
    obtain ⟨k, q1, q2, q3⟩ := (a4 _ _).1 k1
    have := a3 k (by rw [← a1, ← a2.2.2, ← k2]; unfold val; omega)
    have := a2.1
    omega
  · exact le_of_tendsto_of_tendsto (R.lim_hi k) (R.lim_hi m) (((h2 k hk).and (hP.eventually_gt_atTop 0)).mono fun j a => div_le_div_of_nonneg_right (by exact_mod_cast a.1) a.2.le)

theorem form_long (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (hF : Full P F) (L : Lone P F G σ) {σ' : Bool} {a φ : ℝ} (hc : Com P F G σ' a φ) : ∃ ws, Form P F G σ ws := by
  obtain ⟨g, hg⟩ := R.list
  refine ⟨g.map o, fun σ₁ a₁ φ₁ h => (turned_of R hP hF h).1, fun h => (h ⟨_, _, _, hc⟩).elim, ?_, fun w => ?_, ?_, fun ρ => ?_⟩
  · -- the order
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro x z hx hz hxz
    generalize hi1 : g[x] = i
    generalize hk1 : g[z] = k
    obtain ⟨d, b, φ₁, e1, e2, e3, -⟩ := R.last hP i
    obtain ⟨d', b', φ₂, f1, f2, -, f4⟩ := R.last hP k
    have ord : ∀ᶠ j in atTop, d j < d' j ∧ c i j ≠ c k j := by
      filter_upwards [hg, R.sorted, R.one, e1, f1] with j a1 a2 a3 a4 a5
      have h1 := values_order a2 a3 σ
      have h2 : (transportValues (F j) (G j) σ).Nodup := List.nodup_dedup _
      rw [a1, List.pairwise_iff_getElem] at h1
      rw [a1, List.nodup_iff_getElem?_ne_getElem?] at h2
      have h1 := h1 x z (by simpa using hx) (by simpa using hz) hxz
      have h2 := h2 x z hxz (by simpa using hz)
      simp only [List.getElem_map, hi1, hk1] at h1
      simp only [List.getElem?_map, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hz, hi1, hk1, Option.map_some, ne_eq, Option.some.injEq] at h2
      obtain ⟨u, v, k1, k2, k3⟩ := h1
      exact ⟨(k3 _ _ a4.1.1 a4.2.symm).trans_le (a5.1.2 u v k1 (k2.symm.trans a5.2.symm)), h2⟩
    have hle : φ₁ ≤ φ₂ := le_of_tendsto_of_tendsto e2 f2 ((ord.and (hP.eventually_gt_atTop 0)).mono fun j a => div_le_div_of_nonneg_right (by exact_mod_cast a.1.1.le) a.2.le)
    have hne : φ₁ ≠ φ₂ := fun e => by
      have h := L d b d' b' (e1.mono fun j a => a.1.1) (f1.mono fun j a => a.1.1) (.inr ⟨(e1.and f1).mono fun j a => ⟨a.1.1, a.2.1⟩, by
        have := e2.sub f2; rw [e, sub_self] at this; simpa [sub_div] using this⟩)
      obtain ⟨j, a1, a2, a3, a4⟩ := (h.and (e1.and (f1.and ord))).exists
      exact a4.2 (by rw [← a2.2, ← a3.2, a1])
    refine ⟨φ₂, f4, fun ψ hψ => ?_⟩
    obtain ⟨m, -, k2, k3⟩ := (R.trace_iff hP).1 hψ
    exact (k2.trans (e3 m (R.tell_lim L (by linarith)))).trans_lt (lt_of_le_of_ne hle hne)
  · rw [List.mem_map]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨l i, (R.trace_iff hP).2 ⟨i, le_rfl, (R.le hP i).2, rfl⟩⟩
    · rintro ⟨ψ, h⟩
      obtain ⟨i, -, -, h1⟩ := (R.trace_iff hP).1 h
      obtain ⟨j, a1, a2, a3⟩ := (hg.and (R.mem_iff.and (eventually_all.2 fun k => (show ∀ᶠ j in atTop, c i j = c k j → o i = o k by
        rcases R.tell i k with q | q
        · exact .of_forall fun j _ => R.lim_same q
        · exact q.mono fun j a e => (a e).elim)))).exists
      have := (a2 (c i j)).2 ⟨i, rfl⟩
      rw [a1] at this
      obtain ⟨k, hk, e⟩ := List.mem_map.1 this
      exact ⟨k, hk, by rw [← a3 k e.symm]; linarith⟩
  · obtain ⟨e, -, h⟩ := turned_of R hP hF hc
    filter_upwards [h, hg] with j a1 a2
    exact ⟨a1, by rw [a2, List.length_map, List.length_map]⟩
  · rw [List.getElem?_map]
    cases h : g[ρ]? with
    | none =>
      refine tendsto_const_nhds.congr' (hg.mono fun j a => ?_)
      dsimp only; rw [a, List.getElem?_map, h]; simp
    | some i =>
      refine (R.lim_c i).congr' (hg.mono fun j a => ?_)
      dsimp only; rw [a, List.getElem?_map, h]; simp

theorem form_short (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (h0 : ¬ ∃ σ a φ, Com P F G σ a φ)
    (h1 : ∀ᶠ j in atTop, ∀ d c d' c', Hit (F j) (G j) d c → Hit (F j) (G j) d' c' → d = d' ∧ c = c') : ∃ ws, Form P F G false ws := by
  have hsg : (sg false : ℤ) = 1 := rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hh : ∀ᶠ j in atTop, ∀ σ', transportValues (F j) (G j) σ' = [] := R.hit.mono fun j a σ' => List.eq_nil_iff_forall_not_mem.2 fun z hz => by
      obtain ⟨d, b, h, -⟩ := mem_values.1 hz
      obtain ⟨i, -⟩ := (a d b).1 h
      exact i.elim0
    refine ⟨[], fun σ a φ h => (h0 ⟨_, _, _, h⟩).elim, fun _ => rfl, .nil, fun w => ?_, hh.mono fun j a => ⟨?_, by rw [a]; rfl⟩, fun ρ => ?_⟩
    · simp only [List.not_mem_nil, false_iff, not_exists]
      intro φ h
      obtain ⟨i, -⟩ := (R.trace_iff hP).1 h
      exact i.elim0
    · unfold transportReversed; rw [a, a]; rfl
    · refine tendsto_const_nhds.congr' (hh.mono fun j a => ?_)
      dsimp only; rw [a]; simp
  · let i : Fin N := ⟨0, hN⟩
    obtain ⟨d, b, hd⟩ := R.slot i (lo i) (R.alive.mono fun j a => ⟨le_rfl, (a i).2⟩)
    have ld : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 (l i)) := (R.lim_lo i).congr' (hd.mono fun j a => by rw [← a.1, Int.cast_natCast])
    have lb : Tendsto (fun j => (b j : ℝ) / P j) atTop (𝓝 (o i + sg σ * l i)) := by
      refine ((R.lim_c i).add ((R.lim_lo i).const_mul (sg σ : ℝ))).congr' (hd.mono fun j a => ?_)
      have : (b j : ℤ) = c i j + sg σ * lo i j := by rw [← a.2.2, ← a.1]; unfold val; ring
      dsimp only; rw [← Int.cast_natCast (R := ℝ) (b j), this]; push_cast; ring
    have hv : ∀ᶠ j in atTop, ∀ σ', transportValues (F j) (G j) σ' = [val σ' (d j) (b j)] := by
      filter_upwards [hd, h1] with j a1 a2 σ'
      have k1 : ∀ z, z ∈ transportValues (F j) (G j) σ' ↔ z = val σ' (d j) (b j) := fun z => by
        rw [mem_values]
        constructor
        · rintro ⟨d', c', k1, rfl⟩
          obtain ⟨rfl, rfl⟩ := a2 _ _ _ _ k1 a1.2.1; rfl
        · rintro rfl; exact ⟨_, _, a1.2.1, rfl⟩
      exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_singleton _)).2 fun z => (k1 z).trans List.mem_singleton.symm)
    have T : ∀ φ v, Trace P F G φ v ↔ φ = l i ∧ v = o i + sg σ * l i := by
      intro φ v
      constructor
      · rintro ⟨d', b', k1, k2, k3⟩
        have e : ∀ᶠ j in atTop, d' j = d j ∧ b' j = b j := by
          filter_upwards [k1, hd, h1] with j a1 a2 a3 using a3 _ _ _ _ a1 a2.2.1
        exact ⟨tendsto_nhds_unique k2 (ld.congr' (e.mono fun j a => by dsimp only; rw [a.1])), tendsto_nhds_unique k3 (lb.congr' (e.mono fun j a => by dsimp only; rw [a.2]))⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨d, b, hd.mono fun j a => a.2.1, ld, lb⟩
    refine ⟨[o i + sg σ * l i - l i], fun σ a φ h => (h0 ⟨_, _, _, h⟩).elim, fun _ => rfl, List.pairwise_singleton _ _, fun w => ?_, hv.mono fun j a => ⟨?_, by rw [a]; rfl⟩, fun ρ => ?_⟩
    · rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨l i, (T _ _).2 ⟨rfl, by rw [hsg]; push_cast; ring⟩⟩
      · rintro ⟨φ, h⟩
        obtain ⟨rfl, h⟩ := (T _ _).1 h
        rw [hsg] at h; push_cast at h; linarith
    · unfold transportReversed; rw [a, a]; simp
    · rcases ρ with _ | ρ
      · refine (lb.sub ld).congr' (hv.mono fun j a => ?_)
        dsimp only; rw [a]; simp only [val, hsg, List.length_singleton, zero_lt_one, List.getElem?_eq_getElem, List.getElem_cons_zero, Option.getD_some]; push_cast; ring
      · refine tendsto_const_nhds.congr' (hv.mono fun j a => ?_)
        dsimp only; rw [a]; simp

end Listed

theorem form_of (hP : Tendsto P atTop atTop) (hR : Runs P F G) (hF : Full P F) (C : Clear P F G) : ∃ τ ws, Form P F G τ ws := by
  obtain ⟨σ, N, lo, hi, c, l, r, o, R⟩ := runs_listed hP hR
  by_cases h : ∃ σ a φ, Com P F G σ a φ
  · obtain ⟨σ', a, φ, h⟩ := h
    obtain rfl := (turned_of R hP hF h).1
    obtain ⟨ws, hw⟩ := R.form_long hP hF (C.1 _ _ _ h) h
    exact ⟨_, ws, hw⟩
  · obtain ⟨ws, hw⟩ := R.form_short hP h (C.2.resolve_left h)
    exact ⟨_, ws, hw⟩

theorem before_asymm {T : ℝ → ℝ → Prop} {τ : Bool} {w w' : ℝ} (h : Before T τ w w') (h' : Before T τ w' w) : False := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨ψ, h3, h4⟩ := h'
  exact lt_asymm (h2 _ h3) (h4 _ h1)

/-- **Same traces and same common places: same branches.** -/
theorem same_of (hP : Tendsto P atTop atTop) (hR : Runs P F G) (hR' : Runs P F' G') (hF : Full P F) (hF' : Full P F') (C : Clear P F G) (C' : Clear P F' G')
    (hc : ∀ σ a φ, Com P F G σ a φ ↔ Com P F' G' σ a φ) (ht : ∀ φ v, Trace P F G φ v ↔ Trace P F' G' φ v) :
    (∀ᶠ j in atTop, transportReversed (F j) (G j) = transportReversed (F' j) (G' j) ∧
      (transportValues (F j) (G j) (transportReversed (F j) (G j))).length = (transportValues (F' j) (G' j) (transportReversed (F' j) (G' j))).length) ∧
    ∀ ρ : ℕ, P2153.Agree (fun j => ((((transportValues (F j) (G j) (transportReversed (F j) (G j)))[ρ]?).getD 0 : ℤ) : ℝ) / P j)
      fun j => ((((transportValues (F' j) (G' j) (transportReversed (F' j) (G' j)))[ρ]?).getD 0 : ℤ) : ℝ) / P j := by
  obtain ⟨τ, ws, W⟩ := form_of hP hR hF C
  obtain ⟨τ', ws', W'⟩ := form_of hP hR' hF' C'
  obtain rfl : τ = τ' := by
    by_cases h : ∃ σ a φ, Com P F G σ a φ
    · obtain ⟨σ, a, φ, h⟩ := h
      rw [← W.way _ _ _ h, ← W'.way _ _ _ ((hc _ _ _).1 h)]
    · rw [W.none h, W'.none fun ⟨σ, a, φ, k⟩ => h ⟨σ, a, φ, (hc _ _ _).2 k⟩]
  have hT : Trace P F G = Trace P F' G' := funext fun φ => funext fun v => propext (ht φ v)
  have nd : ∀ {T : ℝ → ℝ → Prop} {l : List ℝ}, l.Pairwise (Before T τ) → l.Nodup := fun h => h.imp fun h1 e => by subst e; exact before_asymm h1 h1
  obtain rfl : ws = ws' := by
    refine List.Perm.eq_of_pairwise (le := Before (Trace P F G) τ) (fun a b _ _ h1 h2 => (before_asymm h1 h2).elim) W.order (hT ▸ W'.order) ?_
    exact (List.perm_ext_iff_of_nodup (nd W.order) (nd W'.order)).2 fun w => by rw [W.mem, W'.mem, hT]
  refine ⟨?_, fun ρ a b h1 h2 => ?_⟩
  · filter_upwards [W.read, W'.read] with j a1 a2
    rw [a1.1, a2.1]; exact ⟨rfl, a1.2.trans a2.2.symm⟩
  · have k1 := tendsto_nhds_unique (h1.congr' (W.read.mono fun j a => by simp only [a.1])) (W.lim ρ)
    have k2 := tendsto_nhds_unique (h2.congr' (W'.read.mono fun j a => by simp only [a.1])) (W'.lim ρ)
    rw [k1, k2]

end CriticalFK.P2181
