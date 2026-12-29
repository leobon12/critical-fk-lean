import CriticalFK.P1697Labels

/-! P1697: typical limit trees have the two clauses `Aimed`, when their labels are as in `P560.LabelFine`. From `P964.keyed_ae`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 S08 P1153 P1163 P560 P594
open P964 (Conv Keyed limT finT valT Clear Pick)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- What holds at almost every sample. -/
structure Typ (p : PrimaryData Ω) (ω : Ω) : Prop where
  base : P1374.Base p ω
  conv : Conv p ω
  keyed : ∀ A, Keyed (limT (p.limit ω) A)

/-- The caller at A has the label list of a fresh caller at a fixed address B. -/
def Rooted (p : PrimaryData Ω) (ω : Ω) (A B : S12.Address) : Prop :=
  ∀ᶠ j in atTop, ∃ c b, finiteCaller (p.finite j ω) A = some c ∧ finiteCaller (p.finite j ω) B = some b ∧ b.fresh = true ∧
    c.poolKey = b.poolKey ∧ c.originalRim = b.originalRim ∧ Clear (p.finite j ω).2.1 c

theorem rooted (T : Typ p ω) (A : S12.Address) : ∃ B, Rooted p ω A B := by
  have root : ∀ A, A = [] ∨ A = [0] → Rooted p ω A A := by
    intro A hA
    filter_upwards [T.conv.caller A] with j ⟨c, hc, _⟩
    have hm : mosaicCaller (p.finite j ω) A = some c := by
      rcases hA with rfl | rfl
      · rw [P874.root_names.1]; exact hc
      · rw [P874.root_names.2]; exact hc
    obtain ⟨D, b, hD, rfl⟩ := P964.root_call hA hm
    exact ⟨_, _, hc, hc, rfl, rfl, rfl, P964.clear_fresh hD b⟩
  induction A using P964.name_induction with
  | h0 => exact ⟨_, root _ (.inl rfl)⟩
  | h1 => exact ⟨_, root _ (.inr rfl)⟩
  | h2 A k ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨v, hv, -⟩ := P964.present T.conv.good A
    obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step T.base (fun A => T.conv.caller A) hv k
    have hf := P964.fresh_fin T.conv (T.keyed (P873.child A k))
    by_cases h0 : (limT (p.limit ω) (P873.child A k)).1 = 0
    · refine ⟨B, ?_⟩
      filter_upwards [hB, hk, hf] with j ⟨c, b, a1, a2, a3, a4, a5, a6⟩ ⟨ev, d, b1, b2, b3⟩ h1
      cases a1.symm.trans b2
      have hm : ev ∈ callerTrace (p.finite j ω).2.1 c := by
        have : requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, b2]
        exact this ▸ List.mem_of_getElem? b1
      rw [b3] at h1
      have h1 : (detachedCaller (p.finite j ω).2.1 c ev).fresh = false := by simpa [h0] using h1
      have hs : (detachedCaller (p.finite j ω).2.1 c ev).poolKey = c.poolKey ∧ (detachedCaller (p.finite j ω).2.1 c ev).originalRim = c.originalRim := by
        rcases P957.detached_shape (p.finite j ω).2.1 c ev with ⟨pos, h7⟩ | ⟨-, h7⟩
        · rw [h7] at h1; cases h1
        · rw [h7]; exact ⟨rfl, rfl⟩
      exact ⟨_, b, b3, a2, a3, hs.1.trans a4, hs.2.trans a5, P964.clear_detached a6 hm⟩
    · refine ⟨P873.child A k, ?_⟩
      filter_upwards [hB, hk, hf] with j ⟨c, b, a1, _, _, _, _, a6⟩ ⟨ev, d, b1, b2, b3⟩ h1
      cases a1.symm.trans b2
      have hm : ev ∈ callerTrace (p.finite j ω).2.1 c := by
        have : requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, b2]
        exact this ▸ List.mem_of_getElem? b1
      rw [b3] at h1
      exact ⟨_, _, b3, b3, by simpa [h0] using h1, rfl, rfl, P964.clear_detached a6 hm⟩

abbrev tr (p : PrimaryData Ω) (ω : Ω) (j : ℕ) : S12.PrimaryInput := finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))

theorem label_lim' (T : Typ p ω) (A : S12.Address) (i : ℕ) : Tendsto (fun j => labelAt (tr p ω j) A i) atTop (𝓝 (labelAt (p.limit ω).tree A i)) := by
  have hc : Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id : ℝ) :=
    continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))
  exact (hc.tendsto _).comp (T.conv.node A)

theorem source_lim' (T : Typ p ω) (A : S12.Address) : Tendsto (fun j => sourceOf (tr p ω j A)) atTop (𝓝 (sourceOf ((p.limit ω).tree A))) := by
  have hc : Continuous sourceOf := continuous_const.sumElim (by fun_prop)
  exact (hc.tendsto _).comp (T.conv.node A)

theorem left_lim' (T : Typ p ω) (A : S12.Address) : Tendsto (fun j => leftOf (tr p ω j A)) atTop (𝓝 (leftOf ((p.limit ω).tree A))) := by
  have hc : Continuous leftOf := continuous_const.sumElim (by
    have h1 : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 := P1295.continuous_eval_zero.comp (by fun_prop)
    fun_prop)
  exact (hc.tendsto _).comp (T.conv.node A)

/-- The caller at A, its source slot near the source number, and all its labels. -/
theorem data_ev (T : Typ p ω) (A : S12.Address) : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) A = some c ∧ 0 < c.disk.filling.1 ∧
    Clear (p.finite j ω).2.1 c ∧ c.originalRim ≠ [] ∧ c.sourceIndex < c.disk.boundary.length ∧
      |(c.sourceIndex : ℝ) - sourceOf (tr p ω j A) * c.disk.filling.1| ≤ 1 := by
  obtain ⟨B, hB⟩ := rooted T A
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
  filter_upwards [hB, P964.fin_seed T.conv (T.keyed A), P964.fin_val T.conv A, (P872.present_ae (T.conv.node A)).2 v hv hg.life_pos]
    with j ⟨c, b, a1, _, _, _, _, a6⟩ h1 ⟨c', b1, b2, b3⟩ ⟨c'', d1, d2⟩
  cases a1.symm.trans b1
  cases a1.symm.trans d1
  rw [b3] at h1
  have hs : (valT (p.finite j ω).2.1 c).2.1 = sourceSeed (p.finite j ω).2.1.2 c.disk.key := by unfold P964.valT; rw [ite_eq_left b2]; rfl
  rw [hs] at h1
  have e : sourceOf (tr p ω j A) = if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed (p.finite j ω).2.1.2 c.disk.key else 0 := by
    simp only [sourceOf, tr, finitePrimary, a1, callerNode, Sum.elim_inr]
  have hr : c.originalRim ≠ [] := by
    cases h5 : c.target (p.finite j ω).2.1 with
    | none => simp [callerTrace, h5] at d2
    | some u =>
      obtain ⟨N, hN⟩ := target_num h5
      exact List.ne_nil_of_mem (P964.rim_of_target hN)
  refine ⟨c, a1, b2, a6, hr, ?_⟩
  rw [P656.boundary_length]
  rcases a6.shape with ⟨hf, D, b, rfl⟩ | ⟨hf, hs0⟩
  · rw [e, ite_eq_left ⟨hf, b2⟩]
    change 0 < D.filling.1 at b2
    change sourceSeed (p.finite j ω).2.1.2 D.key ∈ Ioo (0 : ℝ) 1 at h1
    have hsi : (freshCaller (p.finite j ω).2.1 D b).sourceIndex = ⌊sourceSeed (p.finite j ω).2.1.2 D.key * D.filling.1⌋₊ % D.filling.1 := by
      simp only [freshCaller, cyclicSlot, dite_eq_left b2, Option.map_some, Option.getD_some]
    rw [hsi]
    change _ < D.filling.1 ∧ |_ - sourceSeed (p.finite j ω).2.1.2 D.key * (D.filling.1 : ℝ)| ≤ 1
    have hl : (0 : ℝ) < D.filling.1 := by exact_mod_cast b2
    set y := sourceSeed (p.finite j ω).2.1.2 D.key * (D.filling.1 : ℝ)
    have hy : 0 ≤ y := mul_nonneg h1.1.le hl.le
    have hy1 : y < D.filling.1 := by have := mul_lt_mul_of_pos_right h1.2 hl; rwa [one_mul] at this
    rw [Nat.mod_eq_of_lt ((Nat.floor_lt hy).2 hy1)]
    refine ⟨(Nat.floor_lt hy).2 hy1, ?_⟩
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hy, Nat.lt_floor_add_one y]
  · rw [e, hs0, ite_eq_right (by rw [hf]; simp)]
    exact ⟨b2, by simp⟩

theorem keyed_label (T : Typ p ω) (A : S12.Address) (i : ℕ) : (limT (p.limit ω) A).2.2.1 i = .inr (labelAt (p.limit ω).tree A i) ∧
    (limT (p.limit ω) A).1 = sourceOf ((p.limit ω).tree A) := by
  obtain ⟨v, hv, -⟩ := P964.present T.conv.good A
  obtain ⟨r, hr⟩ := (T.keyed A).real i
  have e : limT (p.limit ω) A = P964.tl ((p.limit ω).sources (Encodable.encode A)) v := by unfold P964.limT; rw [hv]; rfl
  rw [e] at hr ⊢
  have hr' : v.2.2.2.2.2.2.2.1 i = .inr r := hr
  refine ⟨hr.trans ?_, by rw [hv]; rfl⟩
  simp only [labelAt, hv, Sum.elim_inr, hr', id]

/-- A label which is absent in the limit is not on the boundary from some size on. -/
theorem absent_ev (T : Typ p ω) {A : S12.Address} {i : ℕ} (hi : ¬ Present (p.limit ω).tree A i) : ∀ᶠ j in atTop, ∀ c u,
    finiteCaller (p.finite j ω) A = some c → c.targetAt (p.finite j ω).2.1 i = some u → c.disk.boundary.idxOf u = c.disk.boundary.length := by
  obtain ⟨B, hB⟩ := rooted T A
  have h1 : labelAt (p.limit ω).tree A i = 1 := by
    refine le_antisymm (le_of_tendsto (label_lim' T A i) ?_) (not_lt.1 hi)
    filter_upwards [data_ev T A] with j ⟨c, a1, a2, _, a3, _⟩
    obtain ⟨u, hu, -⟩ := all_targets (x := p.finite j ω) a3 i
    rw [label_fin a1 hu, div_le_one (by exact_mod_cast a2), ← P656.boundary_length]
    exact_mod_cast List.idxOf_le_length
  obtain ⟨k1, k2⟩ := keyed_label T A i
  have hne : sourceOf ((p.limit ω).tree A) ≠ 1 := fun h => (T.keyed A).active i (by rw [k1, k2, h1, h])
  have hd : 0 < |1 - sourceOf ((p.limit ω).tree A)| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 fun h => hne h.symm))
  have hdist := ((label_lim' T A i).sub (source_lim' T A)).abs.eventually_const_lt (show |1 - sourceOf ((p.limit ω).tree A)| / 2 < _ by
    rw [h1]; linarith)
  filter_upwards [data_ev T A, P964.pick_stable T.base.scale T.conv T.keyed hB i, P964.fin_len T.base.scale T.conv A hd, hdist]
    with j ⟨c, a1, a2, a3, a4, a5, a6⟩ hp hl hn c' u hc hu
  cases a1.symm.trans hc
  have hp := (not_congr (hp c a1)).2 (by rw [k1, h1]; simp)
  by_contra hb
  have hb : u ∈ c.disk.boundary := List.idxOf_lt_length_iff.1 (lt_of_le_of_ne List.idxOf_le_length hb)
  have hact : u = c.active := by
    by_contra hne
    exact hp ⟨u, hu, (a3.el u).2 ⟨P964.rim_of_target hu, hb⟩, hne⟩
  have hidx : c.disk.boundary.idxOf u = c.sourceIndex := by
    rw [hact]
    unfold FanCaller.active
    rw [List.getElem?_eq_getElem a5, Option.getD_some]
    exact (P656.boundary_nodup _ a3.inj).idxOf_getElem _ a5
  have hL : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast a2
  have hl := hl c a1
  rw [label_fin a1 hu, hidx] at hn
  have h2 : |(c.sourceIndex : ℝ) / c.disk.filling.1 - sourceOf (tr p ω j A)| ≤ 1 / c.disk.filling.1 := by
    rw [show (c.sourceIndex : ℝ) / c.disk.filling.1 - sourceOf (tr p ω j A) =
      ((c.sourceIndex : ℝ) - sourceOf (tr p ω j A) * c.disk.filling.1) / c.disk.filling.1 by field_simp, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right a6 hL.le
  linarith

theorem outside_of (T : Typ p ω) (A : S12.Address) (i k : ℕ) (hi : ¬ Present (p.limit ω).tree A i) (hk : ¬ Present (p.limit ω).tree A k) :
    orderAt (p.limit ω).tree A i k = 0 := by
  have hc : Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 0) fun v => (v.2.2.2.2.2.2.2.2 (Nat.pair i k)).elim (fun _ => 0) id : ℕ) :=
    continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))
  refine tendsto_nhds_unique ((hc.tendsto _).comp (T.conv.node A)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [data_ev T A, absent_ev T hi, absent_ev T hk] with j ⟨c, a1, _, _, a4, _⟩ h1 h2
  obtain ⟨u, hu, -⟩ := all_targets (x := p.finite j ω) a4 i
  obtain ⟨w, hw, -⟩ := all_targets (x := p.finite j ω) a4 k
  simp only [Function.comp, finitePrimary, a1, Sum.elim_inr, callerNode, Nat.unpair_pair, hu, hw, h1 c u a1 hu, h2 c w a1 hw, le_refl, ite_true, id]

end CriticalFK.P1697
