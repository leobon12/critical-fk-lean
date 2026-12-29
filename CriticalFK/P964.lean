import CriticalFK.P964Pool
import CriticalFK.P964Law
import CriticalFK.P1374Follow
import CriticalFK.P551Plan

/-! P964: the marks of a chart do not change from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P964
open S48 I01 S03 P659 P1160 P1374

theorem near_inr {f : ℕ → Unit ⊕ ℝ} {r ε : ℝ} (h : Tendsto f atTop (𝓝 (.inr r))) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ s, f j = .inr s ∧ |s - r| < ε := by
  filter_upwards [h.eventually (isOpenMap_inr.image_mem_nhds (Metric.ball_mem_nhds r hε))] with j ⟨s, h1, h2⟩
  exact ⟨s, h2.symm, by simpa [Real.dist_eq] using h1⟩

theorem eq_inr {f : ℕ → Unit ⊕ ℕ} {r : ℕ} (h : Tendsto f atTop (𝓝 (.inr r))) : ∀ᶠ j in atTop, f j = .inr r := by
  filter_upwards [h.eventually (isOpenMap_inr.image_mem_nhds ((isOpen_discrete {r}).mem_nhds rfl))] with j ⟨s, h1, h2⟩
  rw [← h2, show s = r from h1]

section one
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

def lab (c : FanCaller (ST1.representative x.1.1)) : Option ℕ → Unit ⊕ ℝ
  | none => .inl ()
  | some t => .inr ((c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1)

theorem valT_lab (h : 0 < c.disk.filling.1) (i : ℕ) : (valT x c).2.2.1 i = lab c (c.targetAt x i) := by
  unfold valT
  rw [ite_eq_left h]
  change (match c.targetAt x i with | none => (.inl () : Unit ⊕ ℝ) | some t => .inr ((c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1)) = _
  cases c.targetAt x i <;> rfl

theorem valT_order (h : 0 < c.disk.filling.1) {i j : ℕ} (h0 : (valT x c).2.2.2 (Nat.pair i j) = .inr 0) :
    ∃ s t, c.targetAt x i = some s ∧ c.targetAt x j = some t ∧ c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t := by
  unfold valT at h0
  rw [ite_eq_left h] at h0
  change (match c.targetAt x (Nat.pair i j).unpair.1, c.targetAt x (Nat.pair i j).unpair.2 with
    | some s, some t => (.inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
    | _, _ => .inl ()) = _ at h0
  rw [Nat.unpair_pair] at h0
  dsimp only at h0
  cases h1 : c.targetAt x i <;> cases h2 : c.targetAt x j <;> rw [h1, h2] at h0 <;> simp only [reduceCtorEq] at h0
  rename_i s t
  refine ⟨s, t, rfl, rfl, ?_⟩
  by_contra hn
  simp [hn] at h0

theorem valT_source (h : 0 < c.disk.filling.1) : (valT x c).1 = if c.fresh then (valT x c).2.1 else 0 := by
  unfold valT
  rw [ite_eq_left h]
  change (if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed x.2 c.disk.key else (0 : ℝ)) = if c.fresh then sourceSeed x.2 c.disk.key else 0
  simp only [h, and_true]

/-- The source slot is near the source number. -/
theorem source_near (hc : Clear x c) (h : 0 < c.disk.filling.1) (hs : (valT x c).2.1 ∈ Ioo (0 : ℝ) 1) :
    |(c.sourceIndex : ℝ) / c.disk.filling.1 - (valT x c).1| ≤ 1 / c.disk.filling.1 := by
  have hp : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast h
  rw [valT_source h]
  rcases hc.shape with ⟨h1, D, b, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1]
    have e : (valT x c).2.1 = sourceSeed x.2 c.disk.key := by unfold valT; rw [ite_eq_left h]; rfl
    rw [e] at hs ⊢
    set u := sourceSeed x.2 c.disk.key
    have h3 : c.sourceIndex = ⌊u * c.disk.filling.1⌋₊ := by
      have h4 : c.sourceIndex = ((cyclicSlot c.disk.filling.1 u).map Fin.val).getD 0 := by simp only [u]; rw [h2]; rfl
      rw [h4]
      unfold cyclicSlot
      rw [dite_eq_left h]
      refine Nat.mod_eq_of_lt ((Nat.floor_lt (mul_pos hs.1 hp).le).2 ?_)
      nlinarith [hs.2]
    have h5 := Nat.floor_le (mul_pos hs.1 hp).le
    have h6 := Nat.lt_floor_add_one (u * (c.disk.filling.1 : ℝ))
    rw [← h3] at h5 h6
    rw [← mul_div_cancel_right₀ u hp.ne', ← sub_div, abs_div, abs_of_pos hp]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hp.le
  · rw [h1, h2]
    simp only [Nat.cast_zero, zero_div, Bool.false_eq_true, ite_false, sub_zero, abs_zero]
    positivity

theorem active_index (hv : P656.CallerValid c) (h : 0 < c.disk.filling.1) : c.disk.boundary.idxOf c.active = c.sourceIndex := by
  have hl : c.sourceIndex < c.disk.boundary.length := by rw [P656.boundary_length]; exact hv.2.2.resolve_right h.ne'
  unfold FanCaller.active
  rw [List.getElem?_eq_getElem hl]
  exact (P656.boundary_nodup c.disk hv.1).idxOf_getElem _ hl

end one

/-- The entry `i` of the list of a caller may be its target. -/
def Pick {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) : Prop :=
  ∃ t, c.targetAt x i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The caller at a primary address. -/
theorem fin_val (C : Conv p ω) (A : S12.Address) : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) A = some c ∧ 0 < c.disk.filling.1 ∧
    finT (p.finite j ω) A = valT (p.finite j ω).2.1 c := by
  filter_upwards [C.caller A] with j ⟨c, h1, h2⟩
  exact ⟨c, h1, h2, by unfold finT; rw [h1]; rfl⟩

theorem fin_seed (C : Conv p ω) {A : S12.Address} (K : Keyed (limT (p.limit ω) A)) : ∀ᶠ j in atTop, (finT (p.finite j ω) A).2.1 ∈ Ioo (0 : ℝ) 1 :=
  (((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin A)).eventually (isOpen_Ioo.mem_nhds K.seed)

/-- Freshness is decided by the limit. -/
theorem fresh_fin (C : Conv p ω) {A : S12.Address} (K : Keyed (limT (p.limit ω) A)) : ∀ᶠ j in atTop,
    (finiteCaller (p.finite j ω) A).map (·.fresh) = some (decide ((limT (p.limit ω) A).1 ≠ 0)) := by
  have h1 : Tendsto (fun j => (finT (p.finite j ω) A).1) atTop (𝓝 (limT (p.limit ω) A).1) := (continuous_fst.tendsto _).comp (C.fin A)
  have h2 : Tendsto (fun j => (finT (p.finite j ω) A).2.1) atTop (𝓝 (limT (p.limit ω) A).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin A)
  by_cases h0 : (limT (p.limit ω) A).1 = 0
  · have h3 := (h1.sub h2).eventually_ne (b₂ := (0 : ℝ)) (by rw [h0, zero_sub]; exact neg_ne_zero.2 K.seed.1.ne')
    filter_upwards [fin_val C A, h3] with j ⟨c, a1, a2, a3⟩ h4
    rw [a3, valT_source a2] at h4
    rw [a1]
    cases hf : c.fresh with
    | true => simp [hf] at h4
    | false => simp [h0, hf]
  · filter_upwards [fin_val C A, h1.eventually_ne h0] with j ⟨c, a1, a2, a3⟩ h4
    rw [a3, valT_source a2] at h4
    rw [a1]
    cases hf : c.fresh with
    | true => simp [h0, hf]
    | false => simp [hf] at h4

/-- Perimeters grow without bound. -/
theorem fin_len (hP : Tendsto p.scale atTop atTop) (C : Conv p ω) (A : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    ∀ c, finiteCaller (p.finite j ω) A = some c → 1 / (c.disk.filling.1 : ℝ) < ε := by
  obtain ⟨v, hv, hg⟩ := present C.good A
  have h0 : 0 < P1153.tot (P1153.path v) 0 := hg.start
  obtain ⟨h1, h2⟩ := P873.node_limit hv (C.node A)
  have hc1 : Continuous (fun v : S12.PrimaryNode => P1153.path v) := by fun_prop
  have hat : ContinuousAt (fun t => P1153.path v t) 0 := by
    have hr : ContinuousWithinAt (fun t => P1153.path v t) (Ioi 0) 0 := (P1153.path v).cadlag.1 0
    have h0 : Ici (0:NNReal) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
  have h0' : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have h3 := (h0'.tendsto _).comp hpath
  set T := P1153.tot (P1153.path v) 0
  filter_upwards [h3.eventually (lt_mem_nhds (show T / 2 < _ from half_lt_self h0)), hP.eventually_gt_atTop 1,
    hP.eventually_gt_atTop (2 / (T * ε))] with j h4 h5 h6 c hc
  have h7 := h4.trans_le (P873.node_length hc h5 (pairAreaUnit (p.scale j)) v).1
  have h8 : 0 < p.scale j := by linarith
  rw [lt_div_iff₀ h8] at h7
  rw [div_lt_iff₀ (by positivity)] at h6
  have h9 : (0 : ℝ) < c.disk.filling.1 := (by positivity : 0 < T / 2 * p.scale j).trans h7
  rw [div_lt_iff₀ h9]
  nlinarith

/-- **One entry of the list**: from some size on it may be the target, or it may not. -/
theorem pick_stable (hP : Tendsto p.scale atTop atTop) (C : Conv p ω) (K : ∀ A, Keyed (limT (p.limit ω) A)) {A B : S12.Address}
    (h : ∀ᶠ j in atTop, ∃ c b, finiteCaller (p.finite j ω) A = some c ∧ finiteCaller (p.finite j ω) B = some b ∧ b.fresh = true ∧
      c.poolKey = b.poolKey ∧ c.originalRim = b.originalRim ∧ Clear (p.finite j ω).2.1 c) (i : ℕ) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c →
      (Pick (p.finite j ω).2.1 c i ↔ (limT (p.limit ω) A).2.2.1 i ≠ .inr 1) := by
  have hl : ∀ A i, Tendsto (fun j => (finT (p.finite j ω) A).2.2.1 i) atTop (𝓝 ((limT (p.limit ω) A).2.2.1 i)) := fun A i =>
    (((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto _).comp (C.fin A)
  have ho : ∀ i, Tendsto (fun j => (finT (p.finite j ω) A).2.2.2 i) atTop (𝓝 ((limT (p.limit ω) A).2.2.2 i)) := fun i =>
    (((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp (C.fin A)
  have hσ : Tendsto (fun j => (finT (p.finite j ω) A).1) atTop (𝓝 (limT (p.limit ω) A).1) := (continuous_fst.tendsto _).comp (C.fin A)
  by_cases h1 : (limT (p.limit ω) A).2.2.1 i = .inr 1
  · -- outside of the rim
    obtain ⟨i', hne, o1, o2⟩ := (K A).one i h1
    have e1 := eq_inr (o1 ▸ ho _)
    have e2 := eq_inr (o2 ▸ ho _)
    have hB : (limT (p.limit ω) B).1 ≠ 0 := by
      obtain ⟨j, ⟨c, b, -, h3, h4, -⟩, h5⟩ := (h.and (fresh_fin C (K B))).exists
      rw [h3] at h5
      simpa [h4] using h5
    obtain ⟨r, hr⟩ := (K B).real i
    obtain ⟨r', hr'⟩ := (K B).real i'
    have hrr : r ≠ r' := fun e => hne ((K B).inj hB i' i (by rw [hr, hr', e]))
    have hε : 0 < |r - r'| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hrr))
    filter_upwards [h, fin_val C A, fin_val C B, e1, e2, near_inr (hr ▸ hl B i) hε, near_inr (hr' ▸ hl B i') hε]
      with j ⟨c, b, a1, a2, _, a3, a4, a5⟩ ⟨c', b1, b2, b3⟩ ⟨d, d1, d2, d3⟩ q1 q2 ⟨s, s1, s2⟩ ⟨s', s3, s4⟩ c0 hc0
    rw [a1] at b1 hc0; cases b1; cases hc0
    rw [a2] at d1; cases d1
    refine iff_of_false ?_ (not_not.2 h1)
    rintro ⟨t, t1, t2, -⟩
    rw [b3] at q1 q2
    obtain ⟨u', u, u1, u2, u3⟩ := valT_order b2 q1
    obtain ⟨w, w', w1, w2, w3⟩ := valT_order b2 q2
    rw [u2] at w1; cases w1
    rw [u1] at w2; cases w2
    rw [t1] at u2; cases u2
    have hb : t ∈ c.disk.boundary := ((a5.el t).1 t2).2
    have huu : t = u' := (List.idxOf_inj hb).1 (le_antisymm w3 u3)
    have ht : ∀ i, c.targetAt (p.finite j ω).2.1 i = b.targetAt (p.finite j ω).2.1 i := fun i => by
      unfold FanCaller.targetAt; rw [a3, a4]
    rw [d3, valT_lab d2, ← ht, t1] at s1
    rw [d3, valT_lab d2, ← ht, u1, ← huu, s1] at s3
    cases s3
    have h9 : |r - r'| ≤ |s - r| + |s - r'| := by
      rw [show r - r' = (s - r') - (s - r) by ring, add_comm]; exact abs_sub _ _
    linarith
  · obtain ⟨r, hr⟩ := (K A).real i
    have hrσ : r ≠ (limT (p.limit ω) A).1 := fun e => (K A).active i (by rw [hr, e])
    have hle : ∀ {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)}, 0 < c.disk.filling.1 → ∀ {i s},
        (valT (p.finite j ω).2.1 c).2.2.1 i = .inr s → ∃ t, c.targetAt (p.finite j ω).2.1 i = some t ∧
          s = (c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 ∧ s ≤ 1 := by
      intro j c hc i s hs
      rw [valT_lab hc] at hs
      cases ht : c.targetAt (p.finite j ω).2.1 i with
      | none => rw [ht] at hs; cases hs
      | some t =>
        rw [ht] at hs
        have hs' := Sum.inr.inj hs
        refine ⟨t, rfl, hs'.symm, ?_⟩
        rw [← hs']
        refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
        have := List.idxOf_le_length (l := c.disk.boundary) (a := t)
        rw [P656.boundary_length] at this
        exact_mod_cast this
    have hr1 : r < 1 := by
      refine lt_of_le_of_ne ?_ fun e => h1 (by rw [hr, e])
      by_contra hn
      obtain ⟨j, ⟨c, -, b2, b3⟩, s, s1, s2⟩ := ((fin_val C A).and (near_inr (hr ▸ hl A i) (sub_pos.2 (not_le.1 hn)))).exists
      rw [b3] at s1
      obtain ⟨-, -, -, h4⟩ := hle b2 s1
      have := (abs_lt.1 s2).1
      linarith
    have hε : 0 < |r - (limT (p.limit ω) A).1| / 3 := by have := abs_pos.2 (sub_ne_zero.2 hrσ); positivity
    filter_upwards [h, fin_val C A, fin_seed C (K A), near_inr (hr ▸ hl A i) (sub_pos.2 hr1), near_inr (hr ▸ hl A i) hε,
      Metric.tendsto_nhds.1 hσ _ hε, fin_len hP C A hε]
      with j ⟨c, b, a1, _, _, _, _, a5⟩ ⟨c', b1, b2, b3⟩ q0 ⟨s, s1, s2⟩ ⟨s', s3, s4⟩ s5 s6 c0 hc0
    rw [a1] at b1 hc0; cases b1; cases hc0
    refine iff_of_true ?_ h1
    rw [b3] at s1 s3 s5 q0
    rw [s1] at s3; cases s3
    obtain ⟨t, t1, t2, -⟩ := hle b2 s1
    have hp : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast b2
    have hb : t ∈ c.disk.boundary := by
      have h4 : s < 1 := by have := (abs_lt.1 s2).2; linarith
      rw [t2, div_lt_one hp] at h4
      rw [← List.idxOf_lt_length_iff, P656.boundary_length]
      exact_mod_cast h4
    refine ⟨t, t1, (a5.el t).2 ⟨rim_of_target t1, hb⟩, fun e => ?_⟩
    have h5 := source_near a5 b2 q0
    rw [← active_index (finite_valid a1) b2, ← e, ← t2] at h5
    rw [Real.dist_eq] at s5
    have h6 := s6 c a1
    set σ := (limT (p.limit ω) A).1
    set τ := (valT (p.finite j ω).2.1 c).1
    have h7 : |r - σ| ≤ |s - r| + |s - τ| + |τ - σ| := by
      have e1 := abs_sub_abs_le_abs_sub (0 : ℝ) 0
      calc |r - σ| = |-(s - r) + (s - τ) + (τ - σ)| := by ring_nf
        _ ≤ |-(s - r) + (s - τ)| + |τ - σ| := abs_add_le _ _
        _ ≤ |-(s - r)| + |s - τ| + |τ - σ| := by linarith [abs_add_le (-(s - r)) (s - τ)]
        _ = _ := by rw [abs_neg]
    linarith

/-- **The marks of one name.** -/
theorem keys_stable (g : Base p ω) (C : Conv p ω) (K : ∀ A, Keyed (limT (p.limit ω) A)) (n : S12.Address)
    (h : ∀ᶠ j in atTop, (∃ c, mosaicCaller (p.finite j ω) n = some c) ∧ ∀ i ≤ n.length, ∀ l ≤ n.length, ∀ c d,
      mosaicCaller (p.finite j ω) (n.take i) = some c → mosaicCaller (p.finite j ω) (n.take l) = some d →
      c.disk.key = d.disk.key → n.take i = n.take l) :
    ∃ q, ∀ᶠ j in atTop, callerMarkKeys (p.finite j ω) n = q := by
  have hf : ∀ i, ∃ a, P873.Follows p ω (n.take i) a := fun i => by
    obtain ⟨a, v, -, ha⟩ := follow g (n.take i) (h.mono fun j hj => by obtain ⟨c, hc⟩ := hj.1; exact take_some n hc i)
    exact ⟨a, ha⟩
  choose a ha using hf
  have hfl : ∀ i, ∀ᶠ j in atTop, (mosaicCaller (p.finite j ω) (n.take i)).map (·.fresh) = some (decide ((limT (p.limit ω) (a i)).1 ≠ 0)) :=
    fun i => by filter_upwards [ha i, fresh_fin C (K (a i))] with j h1 h2; rw [h1, h2]
  have hall : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n.length + 1),
      (mosaicCaller (p.finite j ω) (n.take i)).map (·.fresh) = some (decide ((limT (p.limit ω) (a i)).1 ≠ 0)) :=
    (Finset.eventually_all _).2 fun i _ => hfl i
  obtain ⟨J, hJ⟩ : ∃ J, ∀ᶠ j in atTop, LastFresh (p.finite j ω) n J := by
    obtain ⟨j, ⟨⟨c, hc⟩, -⟩, h2⟩ := (h.and hall).exists
    obtain ⟨J, -, h3, -⟩ := last_fresh n hc
    refine ⟨J, ?_⟩
    filter_upwards [h, hall] with j' ⟨⟨c', hc'⟩, _⟩ h4
    obtain ⟨J', -, h5, -⟩ := last_fresh n hc'
    have : J' = J := h5.unique h3 fun i hi => by rw [h4 i (by simp; omega), h2 i (by simp; omega)]
    rwa [← this]
  have hA : P873.Follows p ω n (a n.length) := by have := ha n.length; rwa [List.take_length] at this
  have hpair : ∀ᶠ j in atTop, ∃ c b, finiteCaller (p.finite j ω) (a n.length) = some c ∧ finiteCaller (p.finite j ω) (a J) = some b ∧
      b.fresh = true ∧ c.poolKey = b.poolKey ∧ c.originalRim = b.originalRim ∧ Clear (p.finite j ω).2.1 c := by
    filter_upwards [h, hJ, hA, ha J] with j ⟨⟨c, hc⟩, _⟩ h2 h3 h4
    obtain ⟨J', b, h5, h6, -, h7, h8⟩ := last_fresh n hc
    obtain rfl := h5.unique h2 fun _ _ => rfl
    refine ⟨c, b, by rw [← h3]; exact hc, by rw [← h4]; exact h6, ?_, h7, h8, clear_mosaic n hc⟩
    have := h5.fresh
    rw [h6] at this
    simpa using this
  -- the number of the target
  have hex := (K (a n.length)).some
  set v : ℕ → Prop := fun i => (limT (p.limit ω) (a n.length)).2.2.1 i ≠ .inr 1
  have hps : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (Nat.find hex + 1), ∀ c, finiteCaller (p.finite j ω) (a n.length) = some c →
      (Pick (p.finite j ω).2.1 c i ↔ v i) :=
    (Finset.eventually_all _).2 fun i _ => pick_stable g.scale C K hpair i
  refine ⟨[(n.take J, 0), (n.take J, Nat.find hex + 1)], ?_⟩
  filter_upwards [h, hJ, hA, hps] with j ⟨⟨c, hc⟩, hu⟩ h2 h3 h4
  have hc' : finiteCaller (p.finite j ω) (a n.length) = some c := by rw [← h3]; exact hc
  have hT : targetPoolIndex (p.finite j ω) n = some (Nat.find hex) := by
    have hx : ∃ i, ∃ t, c.targetAt (p.finite j ω).2.1 i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active :=
      ⟨_, (h4 _ (by simp) c hc').2 (Nat.find_spec hex)⟩
    unfold targetPoolIndex
    simp only [hc]
    rw [dite_eq_left hx]
    refine congrArg some ((Nat.find_eq_iff hx).2 ⟨(h4 _ (by simp) c hc').2 (Nat.find_spec hex), fun i hi hn => ?_⟩)
    exact Nat.find_min hex hi ((h4 i (Finset.mem_range.2 (Nat.lt_succ_of_lt hi)) c hc').1 hn)
  unfold callerMarkKeys
  rw [poolBirth_eq hc hu h2, hT]; rfl

theorem state_caller {x : PalmSample} {n : S12.Address} {i : ℕ} (h : (mosaicState x n i).isSome) : ∃ c, mosaicCaller x n = some c := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
  exact ⟨c, hc⟩

/-- The callers of an admissible schedule exist. -/
theorem piece_caller {x : PalmSample} {P : ℝ} {all : MosaicRequests} {m : MosaicMarks} {i : ℕ} {q : MosaicRequest}
    (h : (readMosaicPiece x P all m i q).before.isSome) : ∃ c, mosaicCaller x q.address = some c := by
  cases q with
  | fresh a | sweep a t u | terminal a t | central t u => exact state_caller h
  | bridge a ε | face a ε | chunk a ε t u =>
    unfold readMosaicPiece at h
    dsimp only at h
    split at h
    · cases h
    · exact state_caller h

theorem flat_stable {α β : Type} {F : ℕ → α → List β} (l : List α) (h : ∀ q ∈ l, ∃ k, ∀ᶠ j in atTop, F j q = k) :
    ∃ k, ∀ᶠ j in atTop, l.flatMap (F j) = k := by
  induction l with
  | nil => exact ⟨[], .of_forall fun _ => rfl⟩
  | cons q l ih =>
    obtain ⟨k, hk⟩ := h q List.mem_cons_self
    obtain ⟨k', hk'⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨k ++ k', ?_⟩
    filter_upwards [hk, hk'] with j h1 h2
    rw [List.flatMap_cons, h1, h2]

/-- The marks of the chart, at one sample. -/
theorem chart_stable (g : Base p ω) (C : Conv p ω) (K : ∀ A, Keyed (limT (p.limit ω) A)) {h : ℕ} {m : MosaicMarks}
    (ha : eventuallyAdmissible p ω h m) : ∃ k, ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = k := by
  have key : ∀ q ∈ mosaicRequests h, ∃ k, ∀ᶠ j in atTop, callerMarkKeys (p.finite j ω) q.address = k := fun q hq => by
    refine keys_stable g C K q.address (ha.mono fun j hj => ⟨?_, fun i hi l hl c d => hj.2.2.2.2.2.2.2.2.2 q hq q hq i hi l hl c d⟩)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    have h1 : readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m :=
      List.mem_map.2 ⟨(q, i), List.mk_mem_zipIdx_iff_getElem?.2 hi, rfl⟩
    exact piece_caller (hj.2.1 _ h1).2.1
  obtain ⟨k, hk⟩ := flat_stable (F := fun j (q : MosaicRequest) => match q with
    | .terminal _ .start | .central _ _ => []
    | _ => callerMarkKeys (p.finite j ω) q.address) (mosaicRequests h) fun q hq => by
      split
      · exact ⟨[], .of_forall fun _ => rfl⟩
      · exact ⟨[], .of_forall fun _ => rfl⟩
      · exact key q hq
  exact ⟨k.dedup, hk.mono fun j hj => congrArg List.dedup hj⟩

/-- **The marks of a chart are stable** (Gap 3 of P551). -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P551.Gap3 := by
  intro Ω _ p hp hm h
  have X : Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact ext_raw h1 h3 ⟨hp, hm⟩
    · exact ext_exact h1 h3 hp
  have pp := X.prob
  have hs : IsProbabilityMeasure seedsLaw := seeds_probability
  have sf : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have key : ∀ᵐ ω ∂p.law, Base p ω ∧ Conv p ω ∧ ∀ A, Keyed (limT (p.limit ω) A) := by
    filter_upwards [base_ae X, X.conv, keyed_ae h1 h3 X] with ω a1 a2 a3 using ⟨a1, a2, a3⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae key] with z ⟨a1, a2, a3⟩ ha
  exact chart_stable a1 a2 a3 ha

end CriticalFK.P964
#print axioms CriticalFK.P964.Gap3_of
