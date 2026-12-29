import CriticalFK.P766JOutline
import CriticalFK.P142Enumeration

/-! Copy of `P857Path` for the path `jumpReadout` (P766).
P857 (`P470.Gap6`), part 1: the frozen path, the path behind a passage, and a measurable list of the jumps of the frozen path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J.P857
open CriticalFK.P470
open S05 P470

/-! ### Paths -/

theorem agree_glue_left {f v : LengthPath} {e : ℝ≥0} (h : v.val 0 = f.val e) : Agree e f (glueL f e v) := fun s hs => by
  rcases hs.lt_or_eq with k | rfl
  · exact (glueL_lt k).symm
  · rw [glueL_ge le_rfl, tsub_self, h]

theorem agree_glue_right {f v v' : LengthPath} {e s : ℝ≥0} (h : Agree s v v') : Agree (e + s) (glueL f e v) (glueL f e v') := fun t ht => by
  rcases lt_or_ge t e with k | k
  · rw [glueL_lt k, glueL_lt k]
  · rw [glueL_ge k, glueL_ge k]; exact h _ (tsub_le_iff_left.2 ht)

theorem jump_shift (v : LengthPath) (e : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) : jump (shiftL v e) u = jump v (e + u) := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  obtain ⟨l, hl⟩ := v.2.tendsto_nhdsLT (e + u)
  have e1 : pre v (e + u) = l := by
    have : (𝓝[<] (e + u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by positivity⟩
    unfold pre; exact leftLim_eq_of_tendsto hl
  have e2 : pre (shiftL v e) u = l := by unfold pre; exact leftLim_eq_of_tendsto (hl.comp (tendsto_add_lt e u))
  unfold jump; rw [e1, e2]; rfl

theorem shift_zero (v : LengthPath) : shiftL v 0 = v := Subtype.ext (funext fun t => by rw [shiftL_val, zero_add])

section Frozen
variable {a : Bool} {r : ℝ} {v v' : LengthPath} {e : ℝ≥0}

theorem agree_fr (h : hit a r v = e) : Agree e v (fr a r v) := by
  unfold fr; rw [h, ENNReal.toNNReal_coe]; exact agree_glue_left rfl

theorem hit_agree (h : hit a r v = e) (k : Agree e v v') : hit a r v' = e := hit_eq.2 ((hit_eq.1 h).agree k)

theorem hit_fr (h : hit a r v = e) : hit a r (fr a r v) = e := hit_agree h (agree_fr h)

theorem fr_congr (h : hit a r v = e) (k : Agree e v v') : fr a r v' = fr a r v := by
  unfold fr
  rw [h, hit_agree h k, ENNReal.toNNReal_coe, ← k e le_rfl]
  refine Subtype.ext (funext fun t => ?_)
  rcases lt_or_ge t e with j | j
  · rw [glueL_lt j, glueL_lt j, k t j.le]
  · rw [glueL_ge j, glueL_ge j]

theorem glue_fr (h : hit a r v = e) : glueL (fr a r v) e (shiftL v e) = v := by
  refine Subtype.ext (funext fun t => ?_)
  rcases lt_or_ge t e with j | j
  · rw [glueL_lt j]; exact (agree_fr h t j.le).symm
  · rw [glueL_ge j, shiftL_val, add_tsub_cancel_of_le j]

end Frozen

theorem measurable_fr (a : Bool) (r : ℝ) : Measurable (fr a r) := by
  have h := (measurable_hit a r).ennreal_toNNReal
  exact measurable_glue measurable_id h (measurable_const_path (P104.measurable_eval measurable_id h))

/-! ### The jumps of a path -/

def toB (o : Option (ℝ≥0 × S07.Side)) : ℝ≥0 × Bool := match o with | none => (0, false) | some j => (j.1, S07.toBool j.2)

theorem measurable_toB : Measurable toB := by
  have h0 : Measurable fun o : Option (ℝ≥0 × S07.Side) => ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)) := comap_measurable _
  have h1 : Measurable S07.toBool := measurable_from_top
  have e : toB = fun o => ((o.getD (0, .left)).1, S07.toBool (o.getD (0, .left)).2) := by funext o; cases o <;> rfl
  rw [e]
  exact h0.snd.fst.prodMk (h1.comp h0.snd.snd)

/-- The `m`-th jump of a path. -/
def nth (v : LengthPath) (m : ℕ) : ℝ≥0 × Bool := toB (S07.jumpEnumeration ((⊤ : ℝ≥0∞), v) m)

theorem measurable_nth (m : ℕ) : Measurable fun v => nth v m := by
  have h : Measurable fun v : LengthPath => (((⊤ : ℝ≥0∞), v) : S07.CornerPath) := measurable_const.prodMk measurable_id
  exact measurable_toB.comp ((measurable_pi_apply m).comp (P142.isJumpEnumeration.1.comp h))

theorem exists_nth {v : LengthPath} {p : ℝ≥0 × Bool} (h0 : 0 < p.1) (h : sideValue (jump v p.1) p.2 ≠ 0) : ∃ m, nth v m = p := by
  have h1 : S07.IsJump ((⊤ : ℝ≥0∞), v) (p.1, sd p.2) := ⟨h0, ENNReal.coe_lt_top, by
    show S07.sideJump _ (sd p.2) p.1 ≠ 0
    rw [sideJump_eq _ _ h0]; exact h⟩
  obtain ⟨m, hm⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h1
  exact ⟨m, by unfold nth; rw [hm]; exact Prod.ext rfl (toBool_sd _)⟩

end CriticalFK.P766.J.P857
