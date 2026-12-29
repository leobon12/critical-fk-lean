import CriticalFK.P1055Circle
import CriticalFK.P612TurnPoint
import CriticalFK.P439Outside

/-! P1055, part 6: a map of circles which preserves the length labels carries every real point to the real point at the same length on the same ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 S41 S04

/-- The length of the circle of the marked disk. -/
def cl (h : HField) (w : ℂ) : Measure ℂ := circleLen 2 (chg 2 pWin (rootH w) h)
/-- The length from the root to `u`. -/
def before (h : HField) (w u : ℂ) : ℝ≥0∞ := cl h w (initialArc 1 (turn 1 u))

theorem one_mem : (1 : ℂ) ∈ boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp

theorem before_eq {h : HField} (H0 : P468.CriticalBoundaryFull2 h) {w : ℂ} (hw : w ∈ H) (u : ℂ) :
    before h w u = lenM 2 h {r | turn 1 (uu w r) < turn 1 u} := by
  rw [before, cl, circle_push H0 hw, Measure.map_apply (measurable_uu w) (P91.measurableSet_arc _ _)]
  congr 1
  ext r
  exact ⟨fun h => h.2, fun h => ⟨uu_norm hw r, h⟩⟩

/-- One circle with its data. -/
structure Rooted (h : HField) (w : ℂ) (s : ℝ) : Prop where
  full : P468.CriticalBoundaryFull2 h
  mark : w ∈ H
  pos : 0 < s
  circle : CircleLength (cl h w) s
  fine : FineLengths h

variable {h h' : HField} {w w' : ℂ} {s : ℝ}

theorem Rooted.atom (Q : Rooted h w s) (r : ℝ) : lenM 2 h {r} = 0 := by
  have h1 := Q.circle.2.2.1 (uu w r)
  rw [cl, circle_push Q.full Q.mark, Measure.map_apply (measurable_uu w) (measurableSet_singleton _)] at h1
  exact measure_mono_null (fun x hx => by rw [mem_singleton_iff.1 hx]; rfl) h1

theorem ray_right (x : ℝ) : Anc.raySet .right (Ioc 0 x) = Ioc 0 x := by
  rw [P439.raySet_eq]; ext v; simp [Side.sign]
theorem ray_right' : Anc.raySet .right (Ioi 0) = Ioi 0 := by
  rw [P439.raySet_eq]; ext v; simp [Side.sign]
theorem ray_left (x : ℝ) : Anc.raySet .left (Ioc 0 x) = Ico (-x) 0 := by
  rw [P439.raySet_eq]; ext v; simp only [Side.sign, mem_preimage, mem_Ioc, mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem Rooted.right (Q : Rooted h w s) {x : ℝ} (hx : 0 < x) : before h w (uu w x) = bank 2 h .right (Ioc 0 x) := by
  rw [before_eq Q.full Q.mark, P439.bank_ray h .right Ioc_subset_Ioi_self measurableSet_Ioc, ray_right]
  have e : {r | turn 1 (uu w r) < turn 1 (uu w x)} = Ico 0 x := by ext r; exact before_right Q.mark hx
  rw [e]
  have : NullSingletonClass (lenM 2 h) := ⟨Q.atom⟩
  exact measure_congr Ico_ae_eq_Ioc

theorem Rooted.fin (Q : Rooted h w s) : before h w (P612.rootPhase w) = len 2 .right h := by
  rw [before_eq Q.full Q.mark, P439.len_ray, ray_right']
  have e : {r | turn 1 (uu w r) < turn 1 (P612.rootPhase w)} = Ici 0 := by ext r; exact before_end Q.mark
  rw [e]
  have : NullSingletonClass (lenM 2 h) := ⟨Q.atom⟩
  exact measure_congr Ioi_ae_eq_Ici.symm

theorem Rooted.left (Q : Rooted h w s) {x : ℝ} (hx : 0 < x) : before h w (uu w (-x)) + bank 2 h .left (Ioc 0 x) = ENNReal.ofReal s := by
  rw [before_eq Q.full Q.mark, P439.bank_ray h .left Ioc_subset_Ioi_self measurableSet_Ioc, ray_left]
  have e : {r | turn 1 (uu w r) < turn 1 (uu w (-x))} = (Ico (-x) 0)ᶜ := by ext r; exact before_left Q.mark hx
  rw [e, add_comm, measure_add_measure_compl measurableSet_Ico, ← Q.circle.2.1, cl, circle_push Q.full Q.mark,
    Measure.map_apply (measurable_uu w) MeasurableSet.univ, preimage_univ]

/-- Equal lengths from the root: equal points. -/
theorem Rooted.inj (Q : Rooted h w s) {u v : ℂ} (hu : u ∈ boundaryCircle) (hv : v ∈ boundaryCircle) (e : before h w u = before h w v) : u = v := by
  rw [← P91.label_cdf_turn Q.pos Q.circle one_mem hu, ← P91.label_cdf_turn Q.pos Q.circle one_mem hv]
  unfold P91.cdf
  unfold before at e
  rw [e]

/-- A map which preserves the labels preserves the length from the root. -/
theorem before_map (Q : Rooted h w s) (Q' : Rooted h' w' s) {T : ℂ → ℂ} (hT : ∀ t, T (boundaryLabel (cl h w) 1 t) = boundaryLabel (cl h' w') 1 t)
    {u : ℂ} (hu : u ∈ boundaryCircle) : T u ∈ boundaryCircle ∧ before h' w' (T u) = before h w u := by
  have hm := P91.turn_mem 1 u
  set t := P91.cdf (cl h w) s 1 (turn 1 u) with ht
  have h1 : t ∈ Ico (0 : ℝ) 1 := by
    refine ⟨(P91.cdf_mem Q.pos Q.circle ⟨hm.1, hm.2.le⟩).1, ?_⟩
    have := P91.cdf_strict Q.pos Q.circle one_mem ⟨hm.1, hm.2.le⟩ (right_mem_Icc.2 zero_le_one) hm.2
    rwa [P91.cdf_one Q.pos Q.circle] at this
  have h2 : T u = boundaryLabel (cl h' w') 1 t := by rw [← hT, ht, P91.label_cdf_turn Q.pos Q.circle one_mem hu]
  have h3 := P91.turn_label Q'.pos Q'.circle one_mem h1
  rw [← h2] at h3
  refine ⟨h2 ▸ P91.label_mem _ one_mem _, ?_⟩
  rw [before, before, P91.arc_eq Q'.pos Q'.circle, h3, P91.arc_eq Q.pos Q.circle, ← ht]

/-- The infinite points correspond. -/
theorem end_map (Q : Rooted h w s) (Q' : Rooted h' w' s) {T : ℂ → ℂ} (hT : ∀ t, T (boundaryLabel (cl h w) 1 t) = boundaryLabel (cl h' w') 1 t)
    (hl : ∀ t, len 2 t h = len 2 t h') : T (P612.rootPhase w) = P612.rootPhase w' := by
  obtain ⟨h1, h2⟩ := before_map Q Q' hT (P612.rootPhase_norm Q.mark : ‖P612.rootPhase w‖ = 1)
  exact Q'.inj h1 (P612.rootPhase_norm Q'.mark) (by rw [h2, Q.fin, Q'.fin, hl])

/-- **Real points correspond, at the same length on the same ray.** -/
theorem real_map (Q : Rooted h w s) (Q' : Rooted h' w' s) {T : ℂ → ℂ} (hT : ∀ t, T (boundaryLabel (cl h w) 1 t) = boundaryLabel (cl h' w') 1 t)
    (hl : ∀ t, len 2 t h = len 2 t h') (t : Side) {x : ℝ} (hx : 0 < x) :
    ∃ x' : ℝ, 0 < x' ∧ T (uu w (t.sign * x)) = uu w' (t.sign * x') ∧ bank 2 h t (Ioc 0 x) = bank 2 h' t (Ioc 0 x') := by
  have hf := P612.fine_of_fineLengths Q.fine
  have h0 : 0 < bank 2 h t (Ioc 0 x) := by simpa only [Ioc_self, measure_empty] using hf.lt t (a := 0) le_rfl hx
  have h1 : bank 2 h t (Ioc 0 x) < len 2 t h := hf.lt_total t hx.le
  have hne := (h1.trans (Q.fine t).2.1).ne
  have hb := ENNReal.toReal_pos h0.ne' hne
  obtain ⟨hx', he⟩ := P612.quantile_spec Q'.fine t hb (by rw [ENNReal.ofReal_toReal hne, ← hl]; exact h1)
  rw [ENNReal.ofReal_toReal hne] at he
  refine ⟨_, hx', ?_, he.symm⟩
  obtain ⟨h2, h3⟩ := before_map Q Q' hT (uu_norm Q.mark (t.sign * x) : ‖_‖ = 1)
  refine Q'.inj h2 (uu_norm Q'.mark _) ?_
  rw [h3]
  cases t
  · simp only [Side.sign, neg_mul, one_mul] at *
    have e1 := Q.left hx
    have e2 := Q'.left hx'
    rw [he, ← e1] at e2
    exact ((ENNReal.add_left_inj hne).1 e2).symm
  · simp only [Side.sign, one_mul] at *
    rw [Q.right hx, Q'.right hx', he]

end CriticalFK.P1055
#print axioms CriticalFK.P1055.real_map
