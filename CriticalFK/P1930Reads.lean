import CriticalFK.P1930Read
import CriticalFK.P1930Slots
import CriticalFK.P1930Sets

/-! P1930: the record of an ordinary sample is the record of its stage (`Stage.Reads`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01 S03 ST1 P579 P1488

variable {e : PassageCase} {r P : ℝ} {y : TargetedSample} {q : Charge}

/-- The label of the first (`a = 0`) or second anchor. -/
def upLabel (e : PassageCase) (P : ℝ) : ℤ := if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ)

/-- The distances of the two anchors: positive, and in the arc `D P` after the displacement is taken away. -/
theorem anchor_bounds (h : Raw e r P y q) (he : e.regime.Valid) (hh : e.hasHelper = true) (hv : 1 ≤ (e.regime.v : ℝ)*P)
    (hR : RegularRecord e r P (passageRecord e r P (targetedView e r y))) (a : Fin 2) :
    let d := q.anchorDistance y.trace (y.trace.label y.base e.half.coordinate + if a = 0 then upLabel e P else -upLabel e P)
      (decide (a = 0))
    (passageRecord e r P (targetedView e r y)).helperOffsets a = q.run.trace.path (helperInner e r) a + d ∧
    (e.regime.v : ℝ)/10*P < d ∧ (d : ℝ) + (e.regime.v : ℝ)/10*P ≤ (e.regime.D : ℝ)*P := by
  intro d
  have h1 : (passageRecord e r P (targetedView e r y)).helperOffsets a = q.run.trace.path (helperInner e r) a + d := by
    rw [← P1504.run_path q.run q.tail ((cuts_le he h.hr).2.2.trans (h.long he))]
    simp only [passageRecord, hh, ite_true, h.charge, Option.map_some, Option.getD_some]
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h2⟩ := hR
  rw [ite_eq_left hh] at h2
  obtain ⟨-, -, -, -, h2, -⟩ := h2
  have h2 := abs_lt.1 (h2 a)
  have h3 := abs_lt.1 (h.helper he _ a le_rfl)
  have h4 : (e.regime.v : ℝ)*P ≤ seamNear e P := Nat.le_ceil _
  have h5 : (seamNear e P : ℝ) < (e.regime.v : ℝ)*P + 1 := Nat.ceil_lt_add_one (by linarith)
  have h6 := mul_lt_mul_of_pos_right (reals he).2.1 h.hP
  rw [h1] at h2
  push_cast at h2
  refine ⟨h1, ?_, ?_⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem reads_of {red : Bool} {J : JoinedDisk y.main.1 y.main.2} (h : Raw e r P y q) (he : e.regime.Valid)
    (hh : e.hasHelper = true) (hv : 1 ≤ (e.regime.v : ℝ)*P) (hs : y.source < (y.offspring e r).1)
    (hu : (stageOf red e r y J q).used.filling = y.offspring e r)
    (hR : RegularRecord e r P (passageRecord e r P (targetedView e r y))) :
    (stageOf red e r y J q).Reads e r P (passageRecord e r P (targetedView e r y)) := by
  have hx := slot_lt h.charge (h.intact he)
  have ho := offset_mod h.charge hs hx
  have hb := abs_lt.1 (h.shift he)
  obtain ⟨a1, a2, a3⟩ := anchor_bounds h he hh hv hR 0
  obtain ⟨b1, b2, b3⟩ := anchor_bounds h he hh hv hR 1
  simp only [ite_true, decide_true, one_ne_zero, ite_false, decide_false] at a1 a2 a3 b1 b2 b3
  have hv0 : 0 ≤ (e.regime.v : ℝ)/10*P := by linarith
  obtain ⟨x, x1, x2, x3⟩ := anchor_mod h.charge hs (Nat.cast_pos.1 (hv0.trans_lt a2))
  obtain ⟨z, z1, z2, z3⟩ := anchor_mod h.charge hs (Nat.cast_pos.1 (hv0.trans_lt b2))
  generalize q.anchorDistance y.trace (y.trace.label y.base e.half.coordinate + upLabel e P) true = d₀ at *
  generalize q.anchorDistance y.trace (y.trace.label y.base e.half.coordinate + -upLabel e P) false = d₁ at *
  simp only [ite_true, Bool.false_eq_true, ite_false] at x3 z3
  exact {
    before := rfl
    after := rfl
    offsets := fun j a => rfl
    helper := by simp only [passageRecord, hh, ite_true, h.charge, Option.map_some]; rfl
    seam := fun hk => by simp only [passageRecord, hk, ite_true]; rfl
    anchors := by
      refine ⟨d₀ - q.offset, d₁ + q.offset, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · have : (0:ℝ) < ((d₀ - q.offset : ℤ) : ℝ) := by push_cast; linarith [hb.2]
        exact_mod_cast this
      · push_cast; linarith [hb.1]
      · have : (0:ℝ) < ((d₁ + q.offset : ℤ) : ℝ) := by push_cast; linarith [hb.1]
        exact_mod_cast this
      · push_cast; linarith [hb.2]
      · rw [hu]
        refine x2.trans (congrArg some (slot_of_mod x1 ?_))
        have := (x3.sub ho).add_left (q.slot : ℤ)
        rwa [show (q.slot : ℤ) + ((x:ℤ) - y.source - (q.slot - y.source)) = x by ring] at this
      · rw [hu]
        refine z2.trans (congrArg some (slot_of_mod z1 ?_))
        have := (z3.add ho).neg.add_left (q.slot : ℤ)
        rw [show (q.slot : ℤ) + -((y.source:ℤ) - z + (q.slot - y.source)) = z by ring] at this
        exact this
      · rw [a1]; change _ = q.run.trace.path _ 0 + (q.offset + (d₀ - q.offset)); ring
      · rw [b1]; change _ = q.run.trace.path _ 1 + (d₁ + q.offset - q.offset); ring }

end CriticalFK.P1930
