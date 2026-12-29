import CriticalFK.P1697Typical
import CriticalFK.P1295Defs
import CriticalFK.P1350

/-! P1697: the clauses `aim` and `outside` of `P560.LabelFine` hold for typical limit trees as soon as `LabelFine.pos` does (for `P560.Gap2`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 S08 P1153 P1163 P560 P594
open P964 (Conv Keyed limT finT valT Clear Pick)

/-- Place of the target from source and left side, for one caller. -/
theorem target_mod {x : PalmSample} {c : FanCaller (ST1.representative x.2.1.1.1)} (K : Clear x.2.1 c) (hs : c.sourceIndex < c.disk.boundary.length)
    {u : ℕ} (hu : c.target x.2.1 = some u) : ∃ m : ℤ, (c.disk.boundary.idxOf u : ℤ) = c.sourceIndex + (S48.callerSplit x.2.1 c).left + 1 + m * c.disk.filling.1 := by
  have hb := ((K.el u).1 (P656.target_spec hu).1).2
  have hT := List.idxOf_lt_length_iff.2 hb
  have hne : c.disk.boundary.idxOf u ≠ c.sourceIndex := fun h => (P656.target_spec hu).2 (by
    have h3 := List.getElem?_idxOf hb
    unfold FanCaller.active
    rw [← h, h3]; rfl)
  have h1 := P1350.frameAt_left c.disk.boundary (s := c.sourceIndex) hT
  rw [P1350.gap_mod hs hT] at h1
  unfold S48.callerSplit
  rw [hu, Option.getD_some, h1, ← P656.boundary_length]
  split_ifs with h2
  · exact ⟨-1, by omega⟩
  · exact ⟨0, by omega⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem left_fin {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c) {P U : ℝ} (hP : 1 < P) :
    leftOf (finitePrimary x P U a) = ((S48.callerSplit x.2.1 c).left : ℝ) / P := by
  have h1 : leftOf (finitePrimary x P U a) = callerPath x.2.1 c P 0 0 := by simp only [leftOf, finitePrimary, hc, Sum.elim_inr, callerNode]
  rw [h1, P661.callerPath_eq, P661.sidesPath_apply hP]
  simp [P661.callerSides]

theorem aim_of (T : Typ p ω) (hL : ∀ a j, Present (p.limit ω).tree a j → 0 < labelAt (p.limit ω).tree a j) (A : S12.Address) (k : ℤ) :
    sourceOf ((p.limit ω).tree A) * perimOf ((p.limit ω).tree A) + leftOf ((p.limit ω).tree A) ≠ k * perimOf ((p.limit ω).tree A) := by
  intro hk
  set t := (p.limit ω).tree
  obtain ⟨B, hB⟩ := rooted T A
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
  have hT : 0 < perimOf (t A) := by change 0 < perimOf ((p.limit ω).tree A); rw [hv]; exact hg.start
  have hper : Tendsto (fun j => (P594.diskPerimeter A (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 (perimOf (t A))) := by
    rw [← P594.perimeter_eq]
    exact P874.length_limit T.base.scale hv (T.conv.node A) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  -- the number of the target
  have hex := (T.keyed A).some
  set N := Nat.find hex
  have hps : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N + 1), ∀ c, finiteCaller (p.finite j ω) A = some c →
      (Pick (p.finite j ω).2.1 c i ↔ (limT (p.limit ω) A).2.2.1 i ≠ .inr 1) :=
    (Finset.eventually_all _).2 fun i _ => P964.pick_stable T.base.scale T.conv T.keyed hB i
  obtain ⟨z, hz⟩ := whole (ε := fun j => 2 / p.scale j) (((label_lim' T A N).mul hper).sub (((source_lim' T A).mul hper).add (left_lim' T A))) hper hT
    (tendsto_const_nhds.div_atTop T.base.scale) (by
      filter_upwards [data_ev T A, hps, T.base.scale.eventually_gt_atTop 1] with j ⟨c, a1, a2, a3, _, a5, a6⟩ h1 hP
      have hP0 : 0 < p.scale j := one_pos.trans hP
      have hl : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast a2
      have hx : ∃ i, ∃ t, c.targetAt (p.finite j ω).2.1 i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active :=
        ⟨_, (h1 N (by simp) c a1).2 (Nat.find_spec hex)⟩
      have hN : Nat.find hx = N := by
        refine le_antisymm (Nat.find_min' hx ((h1 N (by simp) c a1).2 (Nat.find_spec hex))) (Nat.find_min' hex ?_)
        have h3 : Nat.find hx ≤ N := Nat.find_min' hx ((h1 N (by simp) c a1).2 (Nat.find_spec hex))
        exact (h1 _ (by simpa [Nat.lt_succ_iff] using h3) c a1).1 (Nat.find_spec hx)
      obtain ⟨u, hu, -⟩ := Nat.find_spec hx
      have ht : c.target (p.finite j ω).2.1 = some u := by unfold FanCaller.target; rw [dite_eq_left hx]; exact hu
      rw [hN] at hu
      obtain ⟨m, hm⟩ := target_mod a3 a5 ht
      have hm : (c.disk.boundary.idxOf u : ℝ) = c.sourceIndex + (S48.callerSplit (p.finite j ω).2.1 c).left + 1 + m * c.disk.filling.1 := by exact_mod_cast hm
      refine ⟨m, ?_⟩
      have e1 : (P594.diskPerimeter A (p.finite j ω) : ℝ) = c.disk.filling.1 := by simp [P594.diskPerimeter, a1]
      rw [label_fin a1 hu, left_fin a1 hP, e1]
      have e2 : (c.disk.boundary.idxOf u : ℝ) / c.disk.filling.1 * (c.disk.filling.1 / p.scale j) - (sourceOf (tr p ω j A) * (c.disk.filling.1 / p.scale j) +
          ((S48.callerSplit (p.finite j ω).2.1 c).left : ℝ) / p.scale j) - m * (c.disk.filling.1 / p.scale j) =
          ((c.sourceIndex : ℝ) - sourceOf (tr p ω j A) * c.disk.filling.1 + 1) / p.scale j := by rw [hm]; field_simp; ring
      rw [e2, abs_div, abs_of_pos hP0]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      rw [abs_le] at a6 ⊢
      constructor <;> linarith [a6.1, a6.2])
  change labelAt t A N * perimOf (t A) - (sourceOf (t A) * perimOf (t A) + leftOf (t A)) = _ at hz
  rw [hk] at hz
  have h2 : labelAt t A N = ((z + k : ℤ) : ℝ) := by push_cast; exact mul_right_cancel₀ hT.ne' (by linarith)
  have h3 : labelAt t A N ≠ 1 := fun h => Nat.find_spec hex (by
    change (limT (p.limit ω) A).2.2.1 N = _
    rw [(keyed_label T A N).1]; exact congrArg Sum.inr h)
  have h4 : labelAt t A N ≤ 1 := by
    refine le_of_tendsto (label_lim' T A N) ?_
    filter_upwards [data_ev T A] with j ⟨c, a1, a2, _, a3, _⟩
    obtain ⟨u, hu, -⟩ := all_targets (x := p.finite j ω) a3 N
    rw [label_fin a1 hu, div_le_one (by exact_mod_cast a2), ← P656.boundary_length]
    exact_mod_cast List.idxOf_le_length
  have h5 : Present t A N := lt_of_le_of_ne h4 h3
  have h6 := hL A N h5
  have h5 : labelAt t A N < 1 := h5
  rw [h2] at h5 h6
  have h5 : z + k < 1 := by exact_mod_cast h5
  have h6 : 0 < z + k := by exact_mod_cast h6
  omega

theorem aimed_measurable : MeasurableSet {t : S12.PrimaryInput | Aimed t} := by
  have hb := P1311.borel_input.1
  have m1 : ∀ a, Measurable fun t : S12.PrimaryInput => sourceOf (t a) := fun a =>
    ((show Continuous sourceOf from continuous_const.sumElim (by fun_prop)).comp (continuous_apply a)).measurable
  have c0 : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 := P1295.continuous_eval_zero.comp (by fun_prop)
  have m2 : ∀ a, Measurable fun t : S12.PrimaryInput => perimOf (t a) := fun a =>
    ((show Continuous perimOf from continuous_const.sumElim (by fun_prop)).comp (continuous_apply a)).measurable
  have m3 : ∀ a, Measurable fun t : S12.PrimaryInput => leftOf (t a) := fun a =>
    ((show Continuous leftOf from continuous_const.sumElim (by fun_prop)).comp (continuous_apply a)).measurable
  have m4 : ∀ a i, Measurable fun t : S12.PrimaryInput => labelAt t a i := fun a i =>
    ((show Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id : ℝ) from
      continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))).comp (continuous_apply a)).measurable
  have m5 : ∀ a i k, Measurable fun t : S12.PrimaryInput => orderAt t a i k := fun a i k =>
    ((show Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 0) fun v => (v.2.2.2.2.2.2.2.2 (Nat.pair i k)).elim (fun _ => 0) id : ℕ) from
      continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))).comp (continuous_apply a)).measurable
  have e : {t : S12.PrimaryInput | Aimed t} = (⋂ a, ⋂ k : ℤ, {t | sourceOf (t a) * perimOf (t a) + leftOf (t a) = k * perimOf (t a)}ᶜ) ∩
      ⋂ a, ⋂ i, ⋂ k, ({t | labelAt t a i < 1} ∪ ({t | labelAt t a k < 1} ∪ {t | orderAt t a i k = 0})) := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_union]
    refine ⟨fun h => ⟨h.aim, fun a i k => ?_⟩, fun h => ⟨h.1, fun a i k h1 h2 => ((h.2 a i k).resolve_left h1).resolve_left h2⟩⟩
    by_cases h1 : labelAt t a i < 1
    · exact .inl h1
    by_cases h2 : labelAt t a k < 1
    · exact .inr (.inl h2)
    exact .inr (.inr (h.outside a i k h1 h2))
  rw [e]
  exact (MeasurableSet.iInter fun a => .iInter fun k => (measurableSet_eq_fun (((m1 a).mul (m2 a)).add (m3 a)) (measurable_const.mul (m2 a))).compl).inter
    (.iInter fun a => .iInter fun i => .iInter fun k => (measurableSet_lt (m4 a i) measurable_const).union
      ((measurableSet_lt (m4 a k) measurable_const).union (m5 a i k (measurableSet_singleton 0))))

/-- **Typical limit trees have the two clauses**, if their labels satisfy `P560.LabelFine.pos`. -/
theorem aimed_of_pos (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : Kind p) :
    ∀ᵐ ω ∂p.law, (∀ a j, Present (p.limit ω).tree a j → 0 < labelAt (p.limit ω).tree a j) → Aimed (p.limit ω).tree := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    exacts [P964.ext_raw k1 k2 hp, P964.ext_exact k1 k2 hp]
  filter_upwards [P964.base_ae X, X.conv, P964.keyed_ae k1 k2 X] with ω a1 a2 a3 h
  have T : Typ p ω := ⟨a1, a2, a3⟩
  exact ⟨aim_of T h, outside_of T⟩

/-- The first four clauses of `P560.LabelFine`. -/
structure FourClauses (t : S12.PrimaryInput) : Prop where
  pos : ∀ a j, Present t a j → 0 < labelAt t a j
  inj : ∀ a i j, Present t a i → labelAt t a i = labelAt t a j → i = j
  up : ∀ a k j, Inherits t (childAddress a k) → Present t (childAddress a k) j → Present t a j
  target : ∀ a, ∃ i, Present t a i ∧ (∀ j < i, ¬ Present t a j) ∧
    (∀ k, Inherits t (childAddress a k) → ¬ Present t (childAddress a k) i) ∧
    ∀ j, j ≠ i → Present t a j → ∃! k, Inherits t (childAddress a k) ∧ Present t (childAddress a k) j

/-- **`P560.FineTrees` (`P560.Gap2`) from the clauses without `aim` and `outside`.** -/
theorem fineTrees_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Kind p → ∃ D : Set S12.PrimaryInput, MeasurableSet D ∧
      (∀ t ∈ D, (∀ a, (∑' k, P594.nodeArea (t (childAddress a k))) = P594.nodeArea (t a)) ∧
        (∀ a b, a ≠ b → P594.perimOf (t a) = P594.perimOf (t b) → (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])) ∧ FourClauses t) ∧
      ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ D) : FineTrees := by
  intro Ω _ p hp
  obtain ⟨D, mD, hD, aD⟩ := h Ω p hp
  refine ⟨D ∩ {t | Aimed t}, mD.inter aimed_measurable, fun t ht => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hD t ht.1
    exact ⟨h1, h2, h3.pos, h3.inj, h3.up, h3.target, ht.2.aim, ht.2.outside⟩
  · filter_upwards [aimed_of_pos k1 k2 hp, aD] with ω h1 h2 using ⟨h2, h1 (hD _ h2).2.2.pos⟩

end CriticalFK.P1697
#print axioms CriticalFK.P1697.fineTrees_of
