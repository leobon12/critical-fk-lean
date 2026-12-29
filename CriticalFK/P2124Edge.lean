import CriticalFK.P2124Words
import CriticalFK.P1880Fan
import CriticalFK.P1230Path
import CriticalFK.P908Good
import CriticalFK.P1879Fan

/-! P2124: at a node of the limit tree no jump down lands at the lowest height before it, nor at the end of the old rim. The old
rim is read from the labels. Here: the property, its measurability, and the property for fans. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open I01 S48 S07 P660
open P1880 (lb)

/-- Height of the label m on the side s, counted from the target. -/
def hgt (v : S12.PrimaryNode) : F14.Side → ℕ → ℝ
  | .left, m => P1153.path v 0 0 - (P1153.path v 0 0 + P1153.path v 0 1) * lb v m
  | .right, m => (P1153.path v 0 0 + P1153.path v 0 1) * lb v m - P1153.path v 0 0

/-- A jump down at time t on the side s is not at an edge. -/
def CleanAt (v : S12.PrimaryNode) (s : F14.Side) (t : ℝ≥0) : Prop :=
  0 < t → (t : ℝ≥0∞) < P1153.life v → sideV (P1153.path v) s t < Function.leftLim (sideV (P1153.path v) s) t →
    sideV (P1153.path v) s t ≠ valley (P1153.path v) s t ∧ (v.2.2.2.1 = 0 → sideV (P1153.path v) s t < valley (P1153.path v) s t →
      (∃ m, lb v m < 1 ∧ sideV (P1153.path v) s t < hgt v s m ∧ hgt v s m < valley (P1153.path v) s t) ∨
      ∃ n : ℕ, ∀ m, lb v m < 1 → hgt v s m ≤ sideV (P1153.path v) s t - 1 / ((n : ℝ) + 1))

/-- No jump of the node is at an edge. -/
structure Clean (v : S12.PrimaryNode) : Prop where
  nonneg : ∀ s t, 0 ≤ sideV (P1153.path v) s t
  at_ : ∀ s t, CleanAt v s t

/-! ### Measurability -/

/-- The path as a corner path. -/
def cor (w : S12.SidePath) (l : ℝ≥0∞) : CornerPath :=
  (l, ⟨fun t => (w t 0, w t 1), w.cadlag.continuous_comp (g := fun p : EuclideanSpace ℝ (Fin 2) => (p 0, p 1)) (by fun_prop)⟩)

def sideOf (s : F14.Side) : Side := match s with | .left => .left | .right => .right

theorem side_cor (w : S12.SidePath) (l : ℝ≥0∞) (s : F14.Side) : sidePath (cor w l) (sideOf s) = sideV w s := by
  cases s <;> rfl

theorem cor_measurable : Measurable fun v : S12.PrimaryNode => cor (P1153.path v) (P1153.life v) :=
  P1291.life_measurable.prodMk ((Measurable.of_eval fun t => ((P661.eval_measurable t 0).comp P661.path_measurable).prodMk
    ((P661.eval_measurable t 1).comp P661.path_measurable)).subtype_mk)

theorem valley_cor {w : S12.SidePath} (h : ∀ s t, 0 ≤ sideV w s t) (l : ℝ≥0∞) (s : F14.Side) {t : ℝ≥0} (ht : 0 < t) :
    valley w s t = P908.lowM (cor w l) (sideOf s) t := by
  rw [← P908.lowest_eq (fun a t => ?_) _ ht]
  · unfold valley lowest; rw [side_cor]
  · cases a
    · exact h .left t
    · exact h .right t

/-- `CleanAt` with the lowest height read at countably many times. -/
def CleanM (s : F14.Side) (q : S12.PrimaryNode × ℝ≥0) : Prop :=
  0 < q.2 → (q.2 : ℝ≥0∞) < P1153.life q.1 → sideV (P1153.path q.1) s q.2 < Function.leftLim (sideV (P1153.path q.1) s) q.2 →
    ¬ sideV (P1153.path q.1) s q.2 = P908.lowM (cor (P1153.path q.1) (P1153.life q.1)) (sideOf s) q.2 ∧
    (q.1.2.2.2.1 = 0 → sideV (P1153.path q.1) s q.2 < P908.lowM (cor (P1153.path q.1) (P1153.life q.1)) (sideOf s) q.2 →
      (∃ m, lb q.1 m < 1 ∧ sideV (P1153.path q.1) s q.2 < hgt q.1 s m ∧ hgt q.1 s m < P908.lowM (cor (P1153.path q.1) (P1153.life q.1)) (sideOf s) q.2) ∨
      ∃ n : ℕ, ∀ m, lb q.1 m < 1 → hgt q.1 s m ≤ sideV (P1153.path q.1) s q.2 - 1 / ((n : ℝ) + 1))

theorem cor_joint : Measurable fun q : S12.PrimaryNode × ℝ≥0 => (cor (P1153.path q.1) (P1153.life q.1), q.2) :=
  (cor_measurable.comp measurable_fst).prodMk measurable_snd

theorem m_side (s : F14.Side) : Measurable fun q : S12.PrimaryNode × ℝ≥0 => sideV (P1153.path q.1) s q.2 := by
  have := (P142.measurable_side_joint (sideOf s)).comp cor_joint
  convert this using 2 with q
  simp only [Function.comp, side_cor]

theorem m_left (s : F14.Side) : Measurable fun q : S12.PrimaryNode × ℝ≥0 => Function.leftLim (sideV (P1153.path q.1) s) q.2 := by
  have := (P142.measurable_left_joint (sideOf s)).comp cor_joint
  convert this using 2 with q
  simp only [Function.comp, sideLeft, side_cor]

theorem m_low (s : F14.Side) : Measurable fun q : S12.PrimaryNode × ℝ≥0 => P908.lowM (cor (P1153.path q.1) (P1153.life q.1)) (sideOf s) q.2 := by
  have h := Measurable.comp (g := fun p : CornerPath × ℝ≥0 => P908.lowM p.1 (sideOf s) p.2) (P908.measurable_lowM (sideOf s)) cor_joint
  exact h

theorem m_lb (m : ℕ) : Measurable fun v : S12.PrimaryNode => lb v m := (measurable_const.sumElim measurable_id).comp (P593.mLabels m)

theorem m_hgt (s : F14.Side) (m : ℕ) : Measurable fun v : S12.PrimaryNode => hgt v s m := by
  have h : ∀ i, Measurable fun v : S12.PrimaryNode => P1153.path v 0 i := fun i => (P661.eval_measurable 0 i).comp P661.path_measurable
  cases s
  · exact (h 0).sub (((h 0).add (h 1)).mul (m_lb m))
  · exact (((h 0).add (h 1)).mul (m_lb m)).sub (h 0)

theorem m_clean (s : F14.Side) : MeasurableSet {q | CleanM s q} := by
  have lt : ∀ {f g : S12.PrimaryNode × ℝ≥0 → ℝ}, Measurable f → Measurable g → Measurable fun q => f q < g q := fun hf hg => (measurableSet_lt hf hg).mem
  have le : ∀ {f g : S12.PrimaryNode × ℝ≥0 → ℝ}, Measurable f → Measurable g → Measurable fun q => f q ≤ g q := fun hf hg => (measurableSet_le hf hg).mem
  have eq : ∀ {f g : S12.PrimaryNode × ℝ≥0 → ℝ}, Measurable f → Measurable g → Measurable fun q => f q = g q := fun hf hg => (measurableSet_eq_fun hf hg).mem
  have h0 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => 0 < q.2 := (measurableSet_lt measurable_const measurable_snd).mem
  have h1 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => (q.2 : ℝ≥0∞) < P1153.life q.1 :=
    (measurableSet_lt measurable_snd.coe_nnreal_ennreal (P1291.life_measurable.comp measurable_fst)).mem
  have h2 : ∀ m, Measurable fun q : S12.PrimaryNode × ℝ≥0 => lb q.1 m := fun m => (m_lb m).comp measurable_fst
  have h3 : ∀ m, Measurable fun q : S12.PrimaryNode × ℝ≥0 => hgt q.1 s m := fun m => (m_hgt s m).comp measurable_fst
  have h4 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => q.1.2.2.2.1 := by fun_prop
  have a1 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => ∃ m, lb q.1 m < 1 ∧ sideV (P1153.path q.1) s q.2 < hgt q.1 s m ∧
      hgt q.1 s m < P908.lowM (cor (P1153.path q.1) (P1153.life q.1)) (sideOf s) q.2 :=
    Measurable.exists fun m => (lt (h2 m) measurable_const).and ((lt (m_side s) (h3 m)).and (lt (h3 m) (m_low s)))
  have a2 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => ∃ n : ℕ, ∀ m, lb q.1 m < 1 → hgt q.1 s m ≤ sideV (P1153.path q.1) s q.2 - 1 / ((n : ℝ) + 1) :=
    Measurable.exists fun n => Measurable.forall fun m => (lt (h2 m) measurable_const).imp (le (h3 m) ((m_side s).sub measurable_const))
  exact measurableSet_setOfPred.2 (h0.imp (h1.imp ((lt (m_side s) (m_left s)).imp ((eq (m_side s) (m_low s)).not.and
    ((eq h4 measurable_const).imp ((lt (m_side s) (m_low s)).imp (a1.or a2)))))))

theorem clean_iff (v : S12.PrimaryNode) : Clean v ↔ ∀ s, (¬ ∃ t, sideV (P1153.path v) s t < 0) ∧ ¬ ∃ t, ¬ CleanM s (v, t) := by
  constructor
  · intro h s
    refine ⟨fun ⟨t, ht⟩ => absurd (h.nonneg s t) (not_le.2 ht), fun ⟨t, ht⟩ => ht fun q1 q2 q3 => ?_⟩
    dsimp only at q1 ⊢
    rw [← valley_cor h.nonneg _ s q1]
    exact h.at_ s t q1 q2 q3
  · intro h
    have hn : ∀ s t, 0 ≤ sideV (P1153.path v) s t := fun s t => not_lt.1 fun ht => (h s).1 ⟨t, ht⟩
    refine ⟨hn, fun s t => ?_⟩
    have h1 := not_not.1 (not_exists.1 (h s).2 t)
    intro q1 q2 q3
    have h2 := h1 q1 q2 q3
    dsimp only at h2
    rw [← valley_cor hn _ s q1] at h2
    exact h2

theorem clean_null (μ : Measure S12.PrimaryInput) [SFinite μ] : NullMeasurableSet {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Clean v} μ := by
  have hr : ∀ a, MeasurableSet {t : S12.PrimaryInput | (t a).isRight = true} := fun a =>
    (measurable_fun_sum (f := fun u : Unit ⊕ S12.PrimaryNode => u.isRight) measurable_const measurable_const).comp (measurable_pi_apply (X := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode) a) (measurableSet_singleton true)
  have hn : ∀ a, Measurable fun q : S12.PrimaryInput × ℝ≥0 => ((P661.nodePart (q.1 a), q.2) : S12.PrimaryNode × ℝ≥0) := fun a =>
    ((P661.nodePart_continuous.measurable.comp (measurable_pi_apply (X := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode) a)).comp measurable_fst).prodMk measurable_snd
  have proj : ∀ (a : S12.Address) (S : Set (S12.PrimaryNode × ℝ≥0)), MeasurableSet S →
      NullMeasurableSet {t : S12.PrimaryInput | ∃ τ, (P661.nodePart (t a), τ) ∈ S} μ := fun a S hS =>
    MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (hn a hS)
  have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Clean v} = ⋂ a, ({t | (t a).isRight = true}ᶜ ∪
      ⋂ s, ({t | ∃ τ, (P661.nodePart (t a), τ) ∈ {q : S12.PrimaryNode × ℝ≥0 | sideV (P1153.path q.1) s q.2 < 0}}ᶜ ∩
        {t | ∃ τ, (P661.nodePart (t a), τ) ∈ {q | CleanM s q}ᶜ}ᶜ)) := by
    ext t
    rw [mem_iInter]
    refine forall_congr' fun a => ?_
    cases hv : t a with
    | inl u => simp [hv]
    | inr v =>
      have h1 : (∀ v', Sum.inr v = (Sum.inr v' : Unit ⊕ S12.PrimaryNode) → Clean v') ↔ Clean v := ⟨fun h => h v rfl, fun h v' h' => Sum.inr.inj h' ▸ h⟩
      have h2 : t ∈ {t : S12.PrimaryInput | (t a).isRight = true} := by change (t a).isRight = true; rw [hv]; rfl
      rw [h1, clean_iff, mem_union, or_iff_right (a := t ∈ {t : S12.PrimaryInput | (t a).isRight = true}ᶜ) (fun h => h h2), mem_iInter]
      refine forall_congr' fun s => ?_
      have hp : P661.nodePart (t a) = v := by rw [hv]; rfl
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hp]
  rw [e]
  exact .iInter fun a => (hr a).compl.nullMeasurableSet.union (.iInter fun s =>
    (proj a _ (measurableSet_lt (m_side s) measurable_const)).compl.inter (proj a _ (m_clean s).compl).compl)

end CriticalFK.P2124
