import CriticalFK.P1694Defs
import CriticalFK.P1697Typical

/-! P1694: typical limit trees have the two clauses `full` and `alive` of `Proper` (for `P560.Gap2`). `full` comes from `P964.keyed_ae`: a label at the very
end of a fresh disk has a second label at the same place. `alive` comes from `S07.CornerRegular`, in a countable form. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open I01 S08 P1153 P1163 P560 P594
open P964 (limT)
open P1697 (Typ)

/-! Labels of fresh disks. -/
section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem label_one (T : Typ p ω) {A : S12.Address} {i : ℕ} (hi : ¬ Present (p.limit ω).tree A i) : labelAt (p.limit ω).tree A i = 1 := by
  refine le_antisymm (le_of_tendsto (P1697.label_lim' T A i) ?_) (not_lt.1 hi)
  filter_upwards [P1697.data_ev T A] with j ⟨c, a1, a2, _, a3, _⟩
  obtain ⟨u, hu, -⟩ := P1697.all_targets (x := p.finite j ω) a3 i
  rw [P1697.label_fin a1 hu, div_le_one (by exact_mod_cast a2), ← P656.boundary_length]
  exact_mod_cast List.idxOf_le_length

/-- **In a fresh disk every label is present.** -/
theorem full_of (T : Typ p ω) (A : S12.Address) (hs : sourceOf ((p.limit ω).tree A) ≠ 0) (k : ℕ) : Present (p.limit ω).tree A k := by
  by_contra hk
  have h1 := label_one T hk
  have e := fun i => (P1697.keyed_label T A i).1
  obtain ⟨i, hne, -, h3⟩ := (T.keyed A).one k (by rw [e, h1])
  have h3 : orderAt (p.limit ω).tree A k i = 0 := by
    obtain ⟨v, hv, -⟩ := P964.present T.conv.good A
    have e' : limT (p.limit ω) A = P964.tl ((p.limit ω).sources (Encodable.encode A)) v := by unfold P964.limT; rw [hv]; rfl
    rw [e'] at h3
    have h3 : v.2.2.2.2.2.2.2.2 (Nat.pair k i) = .inr 0 := h3
    simp only [orderAt, hv, Sum.elim_inr, h3, id]
  have hc : Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 0) fun v => (v.2.2.2.2.2.2.2.2 (Nat.pair k i)).elim (fun _ => 0) id : ℕ) :=
    continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))
  have h4 : ∀ᶠ j in atTop, orderAt (P1697.tr p ω j) A k i = 0 := by
    have h5 : Tendsto (fun j => orderAt (P1697.tr p ω j) A k i) atTop (𝓝 (orderAt (p.limit ω).tree A k i)) := (hc.tendsto _).comp (T.conv.node A)
    rw [h3] at h5
    exact h5.eventually_mem ((isOpen_discrete {0}).mem_nhds rfl)
  have h5 : labelAt (p.limit ω).tree A i = 1 := by
    refine tendsto_nhds_unique (P1697.label_lim' T A i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [P1697.data_ev T A, P1697.absent_ev T hk, h4] with j ⟨c, a1, a2, _, a4, _⟩ b1 b2
    obtain ⟨u, hu, -⟩ := P1697.all_targets (x := p.finite j ω) a4 k
    obtain ⟨w, hw, -⟩ := P1697.all_targets (x := p.finite j ω) a4 i
    have b1 := b1 c u a1 hu
    simp only [orderAt, P1697.tr, finitePrimary, a1, Sum.elim_inr, callerNode, Nat.unpair_pair, hu, hw, id] at b2
    have b3 : c.disk.boundary.idxOf u ≤ c.disk.boundary.idxOf w := by
      by_contra h; rw [ite_eq_right h] at b2; exact one_ne_zero b2
    have b4 : c.disk.boundary.idxOf w = c.disk.boundary.length := le_antisymm List.idxOf_le_length (b1 ▸ b3)
    rw [P1697.label_fin a1 hw, b4, P656.boundary_length, div_self (by exact_mod_cast a2.ne')]
  exact hne ((T.keyed A).inj (by rw [(P1697.keyed_label T A 0).2]; exact hs) i k (by rw [e, e, h1, h5]))
end

/-! Positive routes. -/

/-- A path with positive values and positive left limits on a compact interval stays away from zero there. -/
theorem away {w : ℝ≥0 → ℝ} (hr : ∀ s, ContinuousWithinAt w (Ici s) s) (hl : ∀ s, 0 < s → Tendsto w (𝓝[<] s) (𝓝 (Function.leftLim w s))) (q : ℝ≥0)
    (h0 : ∀ s ≤ q, 0 < w s) (h1 : ∀ s ≤ q, 0 < s → 0 < Function.leftLim w s) : ∃ c > 0, ∀ s ≤ q, c ≤ w s := by
  refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := q)).induction_on (p := fun S => ∃ c > 0, ∀ s ∈ S, c ≤ w s) ⟨1, one_pos, by simp⟩
    (fun S S' h ⟨c, h2, h3⟩ => ⟨c, h2, fun s hs => h3 s (h hs)⟩) (fun S S' ⟨c, h2, h3⟩ ⟨c', h2', h3'⟩ => ⟨min c c', lt_min h2 h2', ?_⟩) ?_ |>.imp
    fun c h => ⟨h.1, fun s hs => h.2 s ⟨zero_le, hs⟩⟩
  · rintro s (hs | hs)
    exacts [(min_le_left _ _).trans (h3 s hs), (min_le_right _ _).trans (h3' s hs)]
  · intro s hs
    have r1 : ∀ᶠ u in 𝓝[≥] s, w s / 2 < w u := (hr s).eventually_const_lt (half_lt_self (h0 s hs.2))
    have r2 : ∃ c > 0, ∀ᶠ u in 𝓝[<] s, c ≤ w u := by
      rcases eq_or_lt_of_le (zero_le (a := s)) with rfl | h
      · exact ⟨1, one_pos, by simp⟩
      · exact ⟨_, half_pos (h1 s hs.2 h), ((hl s h).eventually_const_lt (half_lt_self (h1 s hs.2 h))).mono fun _ h => h.le⟩
    obtain ⟨c, hc, r2⟩ := r2
    refine ⟨{u | min c (w s / 2) ≤ w u}, mem_nhdsWithin_of_mem_nhds ?_, _, lt_min hc (half_pos (h0 s hs.2)), fun u hu => hu⟩
    rw [← nhdsLT_sup_nhdsGE]
    exact ⟨r2.mono fun u hu => (min_le_left _ _).trans hu, r1.mono fun u hu => (min_le_right _ _).trans hu.le⟩

/-- The countable form of `alive`. -/
def Awake (e : ℝ × P1160.Part) : Prop :=
  ∀ q : ℚ, ENNReal.ofReal q < e.2.1 → ∀ i : Fin 2, ∃ n : ℕ, ∀ r : ℚ, r ≤ q → 1 / ((n : ℝ) + 1) ≤ e.2.2.2 (r : ℝ).toNNReal i

theorem awake_measurable : MeasurableSet {e | Awake e} := by
  have e : {e | Awake e} = ⋂ q : ℚ, ({e : ℝ × P1160.Part | ENNReal.ofReal q < e.2.1}ᶜ ∪ ⋂ i : Fin 2, ⋃ n : ℕ, ⋂ r : ℚ, ⋂ _ : r ≤ q,
      {e | 1 / ((n : ℝ) + 1) ≤ e.2.2.2 (r : ℝ).toNNReal i}) := by
    ext e
    simp only [Awake, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, ← imp_iff_not_or]
  rw [e]
  exact .iInter fun q => (measurableSet_lt measurable_const measurable_snd.fst).compl.union (.iInter fun i => .iUnion fun n => .iInter fun r => .iInter fun _ =>
    measurableSet_le measurable_const ((P661.eval_measurable _ i).comp measurable_snd.snd.snd))

theorem Awake.alive {e : ℝ × P1160.Part} (h : Awake e) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < e.2.1) (i : Fin 2) :
    0 < e.2.2.2 s i ∧ (0 < s → 0 < Function.leftLim (fun r => e.2.2.2 r i) s) := by
  obtain ⟨q', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have h1 : (s : ℝ) < q' := by exact_mod_cast h1
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn h1
  obtain ⟨n, hn⟩ := h q (lt_of_le_of_lt (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h4.le) h2) i
  set c : ℝ := 1 / ((n : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hw : IsCadlag fun r => e.2.2.2 r i := e.2.2.2.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u i) (by fun_prop)
  have key : ∀ t : ℝ≥0, (t : ℝ) < q → c ≤ e.2.2.2 t i := by
    intro t ht
    by_contra hlt
    have h5 : ∀ᶠ u in 𝓝[>] t, e.2.2.2 u i < c := (hw.isRightContinuous t).eventually_lt_const (not_le.1 hlt)
    obtain ⟨u, hu, h6⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h5
    have hu : t < u := hu
    obtain ⟨r, h7, h8⟩ := exists_rat_btwn (lt_min (NNReal.coe_lt_coe.2 hu) ht)
    have h9 : (0 : ℝ) ≤ r := t.2.trans h7.le
    have h10 := h6 (show (r : ℝ).toNNReal ∈ Ioo t u from ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h9]; exact h7,
      by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h9]; exact h8.trans_le (min_le_left _ _)⟩)
    exact absurd (hn r (by exact_mod_cast (h8.trans_le (min_le_right _ _)).le)) (not_le.2 h10)
  refine ⟨hc.trans_le (key s h3), fun h0 => hc.trans_le ?_⟩
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  refine ge_of_tendsto (tendsto_leftLim_of_tendsto (hw.tendsto_nhdsLT s)) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact key u ((NNReal.coe_lt_coe.2 hu).trans h3)

theorem fan_awake : P1159.FanHas Awake := by
  intro Ω Z _ _ T Φ q hq hr s a n d r hrl i
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  change ENNReal.ofReal r < ENNReal.ofReal (q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal) at hrl
  change ∃ n : ℕ, ∀ t : ℚ, t ≤ r → 1 / ((n : ℝ) + 1) ≤ P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a) (t : ℝ).toNNReal i
  set l := q.1 * Φ.size (q.2 s) a with hl
  set v := Φ.path (q.2 s) a with hv
  obtain ⟨b, hb⟩ : ∃ b : S07.Side, ∀ t, P661.limPath v l t i = l * S07.sidePath v b (Real.toNNReal l⁻¹ * t) := by
    fin_cases i
    exacts [⟨.left, fun t => by rw [P661.limPath_apply]; rfl⟩, ⟨.right, fun t => by rw [P661.limPath_apply]; rfl⟩]
  have hcad : IsCadlag (S07.sidePath v b) := by
    cases b
    exacts [v.2.property.continuous_comp (g := fun p : ℝ × ℝ => p.1) (by fun_prop), v.2.property.continuous_comp (g := fun p : ℝ × ℝ => p.2) (by fun_prop)]
  have hlt : ∀ u ≤ Real.toNNReal l⁻¹ * (r : ℝ).toNNReal, (u : ℝ≥0∞) < v.1 := by
    intro u hu
    refine (ENNReal.coe_le_coe.2 hu).trans_lt ?_
    rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hL).le,
      inv_mul_lt_iff₀ hL]
    have h1 : 0 < l * v.1.toReal := mul_pos hL (ENNReal.toReal_pos hreg.1.ne' hreg.2.1.ne)
    rw [Real.coe_toNNReal']
    exact max_lt ((ENNReal.ofReal_lt_ofReal_iff h1).1 hrl) h1
  obtain ⟨c, hc, h2⟩ := away (fun s => continuousWithinAt_Ioi_iff_Ici.1 (hcad.isRightContinuous s)) (fun s _ => tendsto_leftLim_of_tendsto (hcad.tendsto_nhdsLT s)) _
    (fun u hu => by have := hreg.2.2.2.1 u (hlt u hu); cases b; exacts [this.1, this.2]) (fun u hu h0 => hreg.2.2.2.2.1 b u h0 (hlt u hu))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos hL hc)
  refine ⟨n, fun t ht => hn.le.trans ?_⟩
  rw [hb]
  exact mul_le_mul_of_nonneg_left (h2 _ (mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal (by exact_mod_cast ht)) zero_le)) hL.le

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem awake_ae (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : Kind p) :
    ∀ᵐ ω ∂p.law, ∀ a, Awake (niceVal (p.limit ω).tree a) := by
  have h : ∀ᵐ ω ∂p.law, ∀ a, Awake (P1160.val (p.limit ω) a) := by
    rcases hp with hp | ⟨n, hp⟩
    exacts [P1159.raw_has fan_awake (fun _ _ => awake_measurable.nullMeasurableSet) k1 k2 hp,
      P1159.exact_has fan_awake (fun _ _ => awake_measurable.nullMeasurableSet) k1 k2 hp]
  exact h.mono fun ω h a => val_eq (p.limit ω) a ▸ h a

/-- The Borel set of trees with the two clauses, in countable form. -/
def properSet : Set S12.PrimaryInput :=
  {t | ∀ a, Awake (niceVal t a)} ∩ {t | ∀ a, sourceOf (t a) ≠ 0 → ∀ j, labelAt t a j < 1}

theorem properSet_measurable : MeasurableSet properSet := by
  have hb := P1311.borel_input.1
  have m1 : ∀ a, Measurable fun t : S12.PrimaryInput => sourceOf (t a) := fun a =>
    ((show Continuous sourceOf from continuous_const.sumElim (by fun_prop)).comp (continuous_apply a)).measurable
  have m4 : ∀ a i, Measurable fun t : S12.PrimaryInput => labelAt t a i := fun a i =>
    ((show Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id : ℝ) from
      continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))).comp (continuous_apply a)).measurable
  have e : properSet = (⋂ a, (fun t => niceVal t a) ⁻¹' {e | Awake e}) ∩ ⋂ a, ({t | sourceOf (t a) = 0} ∪ ⋂ j, {t | labelAt t a j < 1}) := by
    ext t
    simp only [properSet, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_union, ne_eq, ← or_iff_not_imp_left]
  rw [e]
  exact (MeasurableSet.iInter fun a => niceVal_measurable a awake_measurable).inter (.iInter fun a =>
    (measurableSet_eq_fun (m1 a) measurable_const).union (.iInter fun j => measurableSet_lt (m4 a j) measurable_const))

theorem properSet_proper {t : S12.PrimaryInput} (h : t ∈ properSet) : Proper t := by
  refine ⟨fun a hs j => h.2 a hs.ne' j, fun a v hv s hs i => ?_⟩
  have h1 := h.1 a
  unfold niceVal at h1
  rw [hv] at h1
  exact h1.alive hs i

/-- **Typical limit trees have the two clauses.** -/
theorem properSet_ae (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : Kind p) : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ properSet := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    exacts [P964.ext_raw k1 k2 hp, P964.ext_exact k1 k2 hp]
  filter_upwards [P964.base_ae X, X.conv, P964.keyed_ae k1 k2 X, awake_ae k1 k2 hp] with ω a1 a2 a3 a4
  exact ⟨a4, fun a hs j => full_of ⟨a1, a2, a3⟩ a hs j⟩
end

/-- **The two clauses cost nothing in `P560.Gap2`**: a Borel set of full measure for `Extra` can be cut down to one which has them too. -/
theorem fineTrees_proper (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (h : FineTrees) :
    ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Kind p →
      ∃ D : Set S12.PrimaryInput, MeasurableSet D ∧ (∀ t ∈ D, Extra t ∧ Proper t) ∧ ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ D := by
  intro Ω _ p hp
  obtain ⟨D, mD, hD, aD⟩ := h Ω p hp
  exact ⟨D ∩ properSet, mD.inter properSet_measurable, fun t ht => ⟨hD t ht.1, properSet_proper ht.2⟩,
    (aD.and (properSet_ae k1 k2 hp)).mono fun _ h => h⟩

end CriticalFK.P1694
#print axioms CriticalFK.P1694.full_of
#print axioms CriticalFK.P1694.fan_awake
#print axioms CriticalFK.P1694.properSet_ae
#print axioms CriticalFK.P1694.fineTrees_proper
