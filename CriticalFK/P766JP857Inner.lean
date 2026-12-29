import CriticalFK.P766JP857Path

/-! Copy of `P857Inner` for the path `jumpReadout` (P766).
P857 (`P470.Gap6`), part 3: the test up to the first passage (`early`) and the test behind it for a frozen path (`late`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P857
open CriticalFK.P470
open S05 P470

variable {a : Bool} {r : ℝ} {m n : ℕ}

theorem measurableSet_inj {T : Type*} [MeasurableSpace T] {f : T → Fin m → ℝ≥0 × Bool} (hf : ∀ j, Measurable fun x => f x j) :
    MeasurableSet {x | Function.Injective (f x)} := by
  have e : {x | Function.Injective (f x)} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | f x i = f x j}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h i j hij k => hij (h k), fun h i j k => by_contra fun hij => h i j hij k⟩
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hf i) (hf j)).compl

/-- The condition on the frozen picks. -/
def Cond (a : Bool) (r : ℝ) (k : Fin m → ℕ) (v : LengthPath) : Prop :=
  hit a r v < ⊤ ∧ v.val (hit a r v).toNNReal ∈ positiveSplits ∧ Function.Injective (fun j => nth (fr a r v) (k j)) ∧
    ∀ j, Jmp v (hit a r v).toNNReal (nth (fr a r v) (k j))

theorem measurable_pick (k : ℕ) : Measurable fun v => nth (fr a r v) k := (measurable_nth k).comp (measurable_fr a r)

theorem measurableSet_cond (k : Fin m → ℕ) : MeasurableSet {v | Cond a r k v} := by
  have hh := (measurable_hit a r).ennreal_toNNReal
  have hv : Measurable fun v : LengthPath => v.val (hit a r v).toNNReal := P104.measurable_eval measurable_id hh
  have h2 : MeasurableSet {v : LengthPath | v.val (hit a r v).toNNReal ∈ positiveSplits} :=
    (measurableSet_lt measurable_const hv.fst).inter (measurableSet_lt measurable_const hv.snd)
  have h4 : ∀ j, MeasurableSet {v | Jmp v (hit a r v).toNNReal (nth (fr a r v) (k j))} := fun j => by
    have hp := measurable_pick (a := a) (r := r) (k j)
    exact (measurableSet_lt measurable_const hp.fst).inter ((measurableSet_le hp.fst hh).inter
      ((P104.measurable_sideJump measurable_id hp) (measurableSet_singleton 0).compl))
  have e : {v | Cond a r k v} = {v | hit a r v < ⊤} ∩ ({v | v.val (hit a r v).toNNReal ∈ positiveSplits} ∩
      ({v | Function.Injective (fun j => nth (fr a r v) (k j))} ∩ ⋂ j, {v | Jmp v (hit a r v).toNNReal (nth (fr a r v) (k j))})) := by
    ext v; simp only [Cond, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (measurableSet_lt (measurable_hit a r) measurable_const).inter (h2.inter ((measurableSet_inj fun j => measurable_pick (k j)).inter (MeasurableSet.iInter h4)))

/-- The test up to the passage: the jumps with the numbers `k` of the frozen path. -/
def early (a : Bool) (r : ℝ) (τ : Tst n) (g : Fin m → Fin n) (k : Fin m → ℕ) : Tst m where
  θ v := if Cond a r k v then 1 else 0
  p v j := nth (fr a r v) (k j)
  G j := τ.G (g j)
  mθ := Measurable.ite (measurableSet_cond k) measurable_const measurable_const
  mp := Measurable.of_eval fun j => measurable_pick (k j)
  mG j := τ.mG _
  iG j := τ.iG _
  lθ v := by split_ifs; exacts [le_rfl, zero_le]
  lG j := τ.lG _

theorem Jmp.agree {v v' : LengthPath} {t : ℝ≥0} (k : Agree t v v') (p : ℝ≥0 × Bool) : Jmp v' t p ↔ Jmp v t p := by
  unfold Jmp
  exact and_congr_right fun _ => and_congr_right fun h => by rw [k.jump h]

theorem early_closed (τ : Tst n) (g : Fin m → Fin n) (k : Fin m → ℕ) : (early a r τ g k).Closed (hit a r) := fun v v' s h1 h2 => by
  have h3 := hit_agree h1 h2
  have h4 := fr_congr h1 h2
  refine ⟨?_, funext fun j => ?_⟩
  · have : Cond a r k v' ↔ Cond a r k v := by
      unfold Cond
      rw [h1, h3, h4, ENNReal.toNNReal_coe, h2 s le_rfl]
      simp only [Jmp.agree h2]
    show (if _ then _ else _) = if _ then _ else _
    simp only [this]
  · show nth (fr a r v') (k j) = nth (fr a r v) (k j)
    rw [h4]

theorem early_ok (τ : Tst n) (g : Fin m → Fin n) (k : Fin m → ℕ) : (early a r τ g k).Ok (hit a r) := fun v hv => by
  have h : Cond a r k v := by
    by_contra hc
    exact hv (ite_eq_right hc)
  exact ⟨_, (ENNReal.coe_toNNReal h.1.ne).symm, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The test behind the passage at the time `e` of the frozen path `f`: the picks `g`, seen from `e`. -/
def late (τ : Tst n) (g : Fin m → Fin n) (f : LengthPath) (e : ℝ≥0) : Tst m where
  θ v := if v.val 0 = f.val e then τ.θ (glueL f e v) else 0
  p v j := if v.val 0 = f.val e then ((τ.p (glueL f e v) (g j)).1 - e, (τ.p (glueL f e v) (g j)).2) else (0, false)
  G j := τ.G (g j)
  mθ := Measurable.ite (measurableSet_eq_fun (P104.measurable_eval measurable_id measurable_const) measurable_const)
    (τ.mθ.comp (measurable_glueL f e)) measurable_const
  mp := Measurable.of_eval fun j => by
    have h := (measurable_pi_apply (g j)).comp (τ.mp.comp (measurable_glueL f e))
    exact Measurable.ite (measurableSet_eq_fun (P104.measurable_eval measurable_id measurable_const) measurable_const)
      ((h.fst.sub_const e).prodMk h.snd) measurable_const
  mG j := τ.mG _
  iG j := τ.iG _
  lθ v := by split_ifs; exacts [τ.lθ _, zero_le]
  lG j := τ.lG _

theorem late_ne {τ : Tst n} {g : Fin m → Fin n} {f v : LengthPath} {e : ℝ≥0} (h : (late τ g f e).θ v ≠ 0) :
    v.val 0 = f.val e ∧ τ.θ (glueL f e v) ≠ 0 ∧ ∀ j, (late τ g f e).p v j = ((τ.p (glueL f e v) (g j)).1 - e, (τ.p (glueL f e v) (g j)).2) := by
  change (if v.val 0 = f.val e then τ.θ (glueL f e v) else 0) ≠ 0 at h
  split_ifs at h with k
  · exact ⟨k, h, fun j => ite_eq_left k⟩
  · exact absurd rfl h

section Late
variable {ρ : Frac} {w : P470.Word} {τ : Tst n} {g : Fin m → Fin n} {f : LengthPath} {e : ℝ≥0}

theorem glue_hit (hf : hit a r f = e) {v : LengthPath} (h : v.val 0 = f.val e) : hit a r (glueL f e v) = e := hit_agree hf (agree_glue_left h)

theorem glue_wt (hf : hit a (ρ.1 : ℝ) f = e) {v : LengthPath} (h : v.val 0 = f.val e) {s : ℝ≥0} (hs : wt w v = s) :
    wt ((a, ρ) :: w) (glueL f e v) = ((e + s : ℝ≥0) : ℝ≥0∞) :=
  wt_cons.2 ⟨e, s, hit_eq.1 (glue_hit hf h), by rw [shift_glue]; exact hs, rfl⟩

theorem glue_wt' (hf : hit a (ρ.1 : ℝ) f = e) {v : LengthPath} (h : v.val 0 = f.val e) {t : ℝ≥0} (ht : wt ((a, ρ) :: w) (glueL f e v) = t) :
    ∃ s : ℝ≥0, wt w v = s ∧ e + s = t := by
  obtain ⟨e', s, h1, h2, h3⟩ := wt_cons.1 ht
  obtain rfl : e' = e := h1.uniq (hit_eq.1 (glue_hit hf h))
  rw [shift_glue] at h2
  exact ⟨s, h2, h3⟩

theorem late_closed (hf : hit a (ρ.1 : ℝ) f = e) (h : τ.Closed (wt ((a, ρ) :: w))) : (late τ g f e).Closed (wt w) := fun v v' s h1 h2 => by
  have h0 : v.val 0 = v'.val 0 := h2 0 zero_le
  by_cases k : v.val 0 = f.val e
  · obtain ⟨k1, k2⟩ := h _ _ _ (glue_wt hf k h1) (agree_glue_right (f := f) (e := e) h2)
    refine ⟨?_, funext fun j => ?_⟩
    · show (if _ then _ else _) = if _ then _ else _
      rw [← h0, k1]
    · show (if _ then _ else _) = if _ then _ else _
      rw [← h0, k2]
  · refine ⟨?_, funext fun j => ?_⟩
    · show (if _ then _ else _) = if _ then _ else _
      rw [← h0, ite_eq_right k, ite_eq_right k]
    · show (if _ then _ else _) = if _ then _ else _
      rw [← h0, ite_eq_right k, ite_eq_right k]

theorem late_pos (hf : hit a r f = e) (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a r v < (τ.p v (g j)).1) {v : LengthPath}
    (h : (late τ g f e).θ v ≠ 0) (j : Fin m) : e < (τ.p (glueL f e v) (g j)).1 := by
  obtain ⟨h1, h2, -⟩ := late_ne h
  have := hl _ h2 j
  rwa [glue_hit hf h1, ENNReal.coe_lt_coe] at this

theorem late_ok (hf : hit a (ρ.1 : ℝ) f = e) (hg : Function.Injective g) (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a (ρ.1 : ℝ) v < (τ.p v (g j)).1)
    (h : τ.Ok (wt ((a, ρ) :: w))) : (late τ g f e).Ok (wt w) := fun v hv => by
  obtain ⟨h1, h2, h3⟩ := late_ne hv
  have hp := late_pos hf hl hv
  obtain ⟨t, k1, k2, k3, k4⟩ := h _ h2
  obtain ⟨s, h4, rfl⟩ := glue_wt' hf h1 k1
  refine ⟨s, h4, by rwa [glueL_add] at k2, fun i j hij => ?_, fun j => ?_⟩
  · rw [h3, h3, Prod.mk.injEq] at hij
    refine hg (k3 (Prod.ext ?_ hij.2))
    rw [← add_tsub_cancel_of_le (hp i).le, hij.1, add_tsub_cancel_of_le (hp j).le]
  · rw [h3]
    obtain ⟨-, j2, j3⟩ := k4 (g j)
    have hu : 0 < (τ.p (glueL f e v) (g j)).1 - e := tsub_pos_of_lt (hp j)
    refine ⟨hu, tsub_le_iff_left.2 j2, ?_⟩
    have h5 : jump v ((τ.p (glueL f e v) (g j)).1 - e) = jump (glueL f e v) (τ.p (glueL f e v) (g j)).1 := by
      have h6 := jump_shift (glueL f e v) e hu
      rwa [shift_glue, add_tsub_cancel_of_le (hp j).le] at h6
    show sideValue (jump v ((τ.p (glueL f e v) (g j)).1 - e)) (τ.p (glueL f e v) (g j)).2 ≠ 0
    rw [h5]; exact j3

theorem late_before (hf : hit a (ρ.1 : ℝ) f = e) (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a (ρ.1 : ℝ) v < (τ.p v (g j)).1)
    (h : τ.Ok (wt ((a, ρ) :: w))) (hb : τ.Before (wt ((a, ρ) :: w))) : (late τ g f e).Before (wt w) := fun v hv j => by
  obtain ⟨h1, h2, h3⟩ := late_ne hv
  obtain ⟨t, k1, -⟩ := h _ h2
  obtain ⟨s, h4, rfl⟩ := glue_wt' hf h1 k1
  have h5 := hb _ h2 (g j)
  rw [k1, ENNReal.coe_lt_coe] at h5
  rw [h3, h4, ENNReal.coe_lt_coe]
  exact (tsub_lt_iff_left (late_pos hf hl hv j).le).2 h5

end Late
end CriticalFK.P766.J.P857
