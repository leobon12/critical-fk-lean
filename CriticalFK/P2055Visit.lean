import CriticalFK.P2055Roots
import CriticalFK.P1992Rim
import CriticalFK.P1996Move

/-! P2055, part 7: **visits.** A visit of the moved exploration is the old one with the new number of the caller and the start divided by t (`shr`): lengths, heights and places are divided by t,
labels are the same, cuts and staying targets go to cuts and staying targets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Pointwise
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Visit Met caller quantum branchOf rim source target)
open S07 (branchPath sidePath sideJump jumpComponent)
open P230 (fac RunScaled Rescaled fac_pos fac_coe)
open P701 (affineSphere)

variable {z a : ℂ} {t : ℝ} {ha : a ≠ 0} {σ σ' : Slice} {n n' : ℕ}

/-! ### The factor -/

/-- The factor of all lengths and times. -/
def rate (t : ℝ) : ℝ≥0 := fac (-Real.log t)

theorem rate_pos (t : ℝ) : 0 < rate t := fac_pos _
theorem rate_coe (ht : 0 < t) : (rate t : ℝ) = t⁻¹ := by unfold rate; rw [fac_coe, Real.exp_neg, Real.exp_log ht]
theorem rate_eq (ht : 0 < t) : rate t = (t.toNNReal)⁻¹ := by
  apply NNReal.eq; rw [rate_coe ht, NNReal.coe_inv, Real.coe_toNNReal _ ht.le]
theorem rate_mul (ht : 0 < t) (s : ℝ≥0) : rate t * (t.toNNReal * s) = s := by
  rw [rate_eq ht]; exact inv_mul_cancel_left₀ (Real.toNNReal_pos.2 ht).ne' s
theorem exists_rate (t : ℝ) (s : ℝ≥0) : ∃ u, s = rate t * u := ⟨(rate t)⁻¹ * s, (mul_inv_cancel_left₀ (rate_pos t).ne' s).symm⟩

theorem image_Iic (s : ℝ≥0) : (fun u => rate t * u) '' Iic s = Iic (rate t * s) := (P230.mulIso (rate t) (rate_pos t)).image_Iic s
theorem image_Iio (s : ℝ≥0) : (fun u => rate t * u) '' Iio s = Iio (rate t * s) := (P230.mulIso (rate t) (rate_pos t)).image_Iio s

theorem inf_image {f g : ℝ≥0 → ℝ} (h : ∀ s, g (rate t * s) = rate t * f s) (A : Set ℝ≥0) : sInf (g '' ((fun u => rate t * u) '' A)) = rate t * sInf (f '' A) := by
  have e : g '' ((fun u => rate t * u) '' A) = (rate t : ℝ) • (f '' A : Set ℝ) := by
    rw [image_image, ← image_smul, image_image]; exact image_congr fun u _ => h u
  rw [e, Real.sInf_smul_of_nonneg (NNReal.coe_nonneg _)]; rfl

theorem inf_Iic {f g : ℝ≥0 → ℝ} (h : ∀ s, g (rate t * s) = rate t * f s) (s : ℝ≥0) : sInf (g '' Iic (rate t * s)) = rate t * sInf (f '' Iic s) := by
  rw [← image_Iic]; exact inf_image h _
theorem inf_Iio {f g : ℝ≥0 → ℝ} (h : ∀ s, g (rate t * s) = rate t * f s) (s : ℝ≥0) : sInf (g '' Iio (rate t * s)) = rate t * sInf (f '' Iio s) := by
  rw [← image_Iio]; exact inf_image h _

theorem mul_lt_rate {x y : ℝ} : (rate t : ℝ) * x < rate t * y ↔ x < y := mul_lt_mul_iff_right₀ (NNReal.coe_pos.2 (rate_pos t))

/-! ### One branch -/

namespace Mate

theorem rim_eq (M : Mate t z ha σ σ' n n') : rim σ' n' = (rate t : ℝ≥0∞) • rim σ n := by unfold K13.rim; rw [M.disk, P467.resc_len]; rfl

theorem arc (M : Mate t z ha σ σ' n n') (x y : ℂ) : K13.arc (rim σ' n') x y = rate t * K13.arc (rim σ n) x y := by
  unfold K13.arc S04.arcMeasure
  rw [M.rim_eq, Measure.restrict_smul, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

theorem path (M : Mate t z ha σ σ' n n') (R : Runs σ n) (j : ℕ) : Rescaled (rate t) (branchPath (branchOf σ n j)) (branchPath (branchOf σ' n' j)) := (M.run R j).path

theorem jumps (M : Mate t z ha σ σ' n n') (R : Runs σ n) (j : ℕ) (u : ℝ≥0) (s : S07.Side) :
    S07.IsJump (branchPath (branchOf σ' n' j)) (rate t * u,s) ↔ S07.IsJump (branchPath (branchOf σ n j)) (u,s) := by
  have hb := rate_pos t
  have hb' : (0 : ℝ) < rate t := hb
  unfold S07.IsJump
  simp only [(M.path R j).lt_life hb, (M.path R j).jump hb, mul_pos_iff_of_pos_left hb, ne_eq, mul_eq_zero, hb'.ne', false_or]

/-- Pieces which are cut off have one chart. -/
theorem component (M : Mate t z ha σ σ' n n') (R : Runs σ n) (j : ℕ) {u : ℝ≥0} {s : S07.Side} {c : S05.PinchDisk S05.D} (h : jumpComponent (branchOf σ n j) u s = some c) :
    ∃ c', jumpComponent (branchOf σ' n' j) (rate t * u) s = some c' ∧ c'.chart = c.chart := by
  obtain ⟨c', h1, -, h2⟩ := (M.run R j).component (rate_pos t) h
  exact ⟨c', h1, h2⟩

theorem component_none (M : Mate t z ha σ σ' n n') (R : Runs σ n) (j : ℕ) {u : ℝ≥0} {s : S07.Side} (h : jumpComponent (branchOf σ n j) u s = none) :
    jumpComponent (branchOf σ' n' j) (rate t * u) s = none := by
  by_contra k
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 k
  have hb := rate_pos t
  obtain ⟨c', h1, -⟩ := ((M.run R j).symm hb).component (inv_pos.2 hb) hc
  rw [show (fac (-Real.log t))⁻¹ * (rate t * u) = u from inv_mul_cancel_left₀ hb.ne' u, h] at h1
  exact Option.some_ne_none _ h1.symm

end Mate

/-! ### One visit -/

/-- The visit in the moved exploration. -/
def shr (t : ℝ) (f : ℕ → ℕ) (V : Visit) : Visit := { V with caller := f V.caller, start := rate t * V.start }

variable {f : ℕ → ℕ} {V : Visit}

section Visit
variable (M : Mate t z ha σ σ' V.caller (f V.caller)) (R : Runs σ V.caller)
include M

theorem height_shr (s : S07.Side) (i : ℕ) : (shr t f V).height σ' s i = rate t * V.height σ s i := by
  cases s
  · show K13.arc (rim σ' (f V.caller)) (target σ' (f V.caller) i) (target σ' (f V.caller) V.goal) = _
    rw [M.arc, M.target, M.target]; rfl
  · show K13.arc (rim σ' (f V.caller)) (target σ' (f V.caller) V.goal) (target σ' (f V.caller) i) = _
    rw [M.arc, M.target, M.target]; rfl

theorem sourceNumber_shr : (shr t f V).sourceNumber σ' = V.sourceNumber σ := by
  unfold K13.Visit.sourceNumber
  show (if V.fresh then S04.lengthTurn (rim σ' (f V.caller)) V.touch (source σ' (f V.caller)) else 0) = _
  rw [M.rim_eq, M.source, P1992.turn_smul (ENNReal.coe_ne_zero.2 (rate_pos t).ne') ENNReal.coe_ne_top]

include R

theorem len_shr (s : S07.Side) (u : ℝ≥0) : (shr t f V).len σ' s (rate t * u) = rate t * V.len σ s u := (M.path R V.goal).side s u

theorem spot_shr (i : ℕ) : (shr t f V).spot σ' i = (V.spot σ i).map fun x : ℝ => (rate t : ℝ) * x := by
  unfold K13.Visit.spot
  rw [height_shr M, height_shr M, show (shr t f V).start = rate t * V.start from rfl, inf_Iic (len_shr M R .right), inf_Iic (len_shr M R .left), len_shr M R]
  simp only [mul_lt_rate]
  split_ifs
  · simp only [Option.map_some, mul_add]
  · simp only [Option.map_some, mul_sub]
  · rfl

theorem label_shr (i : ℕ) : (shr t f V).label σ' i = V.label σ i := by
  unfold K13.Visit.label
  rw [spot_shr M R, sourceNumber_shr M]
  cases V.spot σ i with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    rw [show (shr t f V).start = rate t * V.start from rfl, len_shr M R, len_shr M R, ← mul_add, mul_div_mul_left _ _ (NNReal.coe_ne_zero.2 (rate_pos t).ne')]

theorem later_shr (u : ℝ≥0) (s : S07.Side) : (shr t f V).Later σ' (rate t * u,s) ↔ V.Later σ (u,s) := by
  refine and_congr (M.jumps R V.goal u s) ?_
  show rate t * V.start < rate t * u ↔ V.start < u
  exact mul_lt_mul_iff_right₀ (rate_pos t)

theorem size_shr (u : ℝ≥0) (s : S07.Side) : (shr t f V).size σ' (rate t * u,s) = rate t * V.size σ (u,s) := by
  show |sideJump (branchPath (branchOf σ' (f V.caller) V.goal)) s (rate t * u)| = _
  rw [(M.path R V.goal).jump (rate_pos t), abs_mul, abs_of_pos (NNReal.coe_pos.2 (rate_pos t))]; rfl

theorem cut_shr (i : ℕ) (u : ℝ≥0) (s : S07.Side) : (shr t f V).Cut σ' i (rate t * u,s) ↔ V.Cut σ i (u,s) := by
  have hb := rate_pos t
  have inj : Function.Injective fun l : ℝ≥0 × S07.Side => (rate t * l.1,l.2) := fun l l' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (mul_left_cancel₀ hb.ne' e1) e2
  unfold K13.Visit.Cut
  refine and_congr (later_shr M R u s) (and_congr ?_ ?_)
  · have e : {l | (shr t f V).Later σ' l ∧ (shr t f V).size σ' (rate t * u,s) < (shr t f V).size σ' l} =
        (fun l : ℝ≥0 × S07.Side => (rate t * l.1,l.2)) '' {l | V.Later σ l ∧ V.size σ (u,s) < V.size σ l} := by
      ext ⟨x, k⟩
      obtain ⟨v, rfl⟩ := exists_rate t x
      simp only [mem_ofPred_eq, later_shr M R, size_shr M R, mul_lt_rate]
      constructor
      · exact fun h => ⟨(v,k), h, rfl⟩
      · rintro ⟨l, hl, e⟩
        obtain rfl : l = (v,k) := inj e
        exact hl
    rw [e, inj.encard_image]
  · constructor
    · intro h l h1 h2
      exact inj (h (rate t * l.1,l.2) ((later_shr M R _ _).2 h1) (by rw [size_shr M R, size_shr M R, h2]))
    · rintro h ⟨x, k⟩ h1 h2
      obtain ⟨v, rfl⟩ := exists_rate t x
      rw [size_shr M R, size_shr M R] at h2
      exact congrArg (fun l : ℝ≥0 × S07.Side => (rate t * l.1,l.2)) (h (v,k) ((later_shr M R _ _).1 h1) (mul_left_cancel₀ (NNReal.coe_ne_zero.2 hb.ne') h2))

theorem stays_shr (u : ℝ≥0) (s : S07.Side) (i : ℕ) : (shr t f V).Stays σ' (rate t * u,s) i ↔ V.Stays σ (u,s) i := by
  unfold K13.Visit.Stays
  dsimp only
  rw [len_shr M R, height_shr M, inf_Iio (len_shr M R s), mul_lt_rate, mul_lt_rate]

/-- **The node shows the visit.** -/
theorem shows_shr (ht : 0 < t) {b : S12.Address} {p : S12.PrimaryNode} (h : V.Shows σ b p) : (shr t f V).Shows σ' b (convertNode t p) := by
  have h1 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have hr : (rate t : ℝ≥0∞) = (ENNReal.ofReal t)⁻¹ := by
    rw [rate_eq ht, ENNReal.coe_inv (Real.toNNReal_pos.2 ht).ne']; rfl
  refine ⟨h.birth, h.sign, ?_, ?_, ?_, fun u => ?_, fun i => ?_, fun i => ?_⟩
  · rw [sourceNumber_shr M]; exact h.source
  · show K13.lifeOf p / ENNReal.ofReal t = (branchPath (branchOf σ' (f V.caller) V.goal)).1 - ((rate t * V.start : ℝ≥0) : ℝ≥0∞)
    rw [(M.path R V.goal).1, h.life, ENNReal.coe_mul, ← ENNReal.mul_sub (fun _ _ => ENNReal.coe_ne_top), hr, ENNReal.div_eq_inv_mul]; rfl
  · show p.2.2.2.2.2.1 / ENNReal.ofReal (t ^ 2) = ((quantum σ' (f V.caller)).disk.2.1 : Measure ℂ) V.part
    rw [M.disk, h.area]
    show _ = (((fac (2 * -Real.log t) • (quantum σ V.caller).disk.2.1 : FiniteMeasure ℂ)) : Measure ℂ) V.part
    rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.div_eq_inv_mul]
    congr 1
    show _ = ENNReal.ofReal (Real.exp (2 * -Real.log t))
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [mul_neg, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log ht, sq]
  · have hs := h.sides (t.toNNReal * u)
    have e : (shr t f V).start + u = rate t * (V.start + t.toNNReal * u) := by rw [mul_add, rate_mul ht]; rfl
    rw [e, len_shr M R, len_shr M R, ← hs.1, ← hs.2, rate_coe ht]
    exact ⟨P1996.side_unit ht p 0 u, P1996.side_unit ht p 1 u⟩
  · rw [label_shr M R]; exact h.labels i
  · rw [label_shr M R, label_shr M R]; exact h.order i

end Visit

/-- An entrance goes to an entrance. -/
theorem enters_shr (M : Mate t z ha σ σ' V.caller (f V.caller)) {p u : Bool} {w : Sph} (h : V.Enters σ n p u w) :
    (shr t f V).Enters σ' (f n) p u ((P1917.aff z a ha).symm w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨congrArg f h1, h2, ?_, h4, h5, h6, h7, h8, ?_⟩
  · show rate t * V.start = 0
    rw [h3, mul_zero]
  · subst h1
    show (quantum σ' (f V.caller)).embed V.touch = _
    rw [M.embed, h9]

end CriticalFK.P2055
#print axioms CriticalFK.P2055.shows_shr
#print axioms CriticalFK.P2055.cut_shr
