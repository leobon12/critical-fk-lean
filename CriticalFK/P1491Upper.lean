import CriticalFK.P1491Step

/-! P1491, law of the disk in use, second part: the expected contribution of the step number `u` of a targeted exploration of a critical disk,
from above, uniformly in the perimeter, the target and `u`. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1491
open CriticalFK.I01 F14 S03 P503 P578 P1498

abbrev Fil := S08.Filling

/-- Perimeter and target after the step `g`. -/
def next (p : ℕ) (g : Step) : ℕ := ((p:ℤ) + inc g 0 + inc g 1).toNat
def tgt (x : ℕ) (g : Step) : ℕ := ((x:ℤ) + inc g 0).toNat

theorem moves_next {p x p' x' : ℕ} {g : Step} (h : Moves p x g p' x') : p' = next p g ∧ x' = tgt x g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  unfold next tgt; omega

/-- The value of `φ` (next perimeter, child) at the step number `u`. -/
def hit (φ : ℕ → Fil → ℝ≥0∞) : ℕ → ℕ → List Move → ℝ≥0∞
  | _, _, [] => 0
  | 0, p, m :: _ => φ (next p m.1) m.2
  | u+1, p, m :: w => hit φ u (next p m.1) w

/-- The split `z = (g, C, N)` of `T` is possible for the coins which it needs. -/
def Comp (T : Fil) (x : ℕ) (z : Step × Fil × Fil) : Prop :=
  (∀ b, (uses z.1 = 1 → b = coinOf z.1) → TargetSplit T b x z.1 z.2.1 z.2.2) ∧ Moves T.1 x z.1 z.2.2.1 (tgt x z.1) ∧ z.2.1.1 = z.1.child

theorem steps_cases (n : ℕ) (T : Fil) (x : ℕ) (c : List Bool) : (targetedSteps (n+1) T x c).1 = [] ∨
    ∃ z, Comp T x z ∧ (uses z.1 = 1 → c.headD false = coinOf z.1) ∧
      (targetedSteps (n+1) T x c).1 = (z.1, z.2.1) :: (targetedSteps n z.2.2 (tgt x z.1) (c.drop (uses z.1))).1 := by
  by_cases h : ∃ w : Step × Fil × Fil, TargetSplit T (c.headD false) x w.1 w.2.1 w.2.2
  · obtain ⟨⟨g, C, N⟩, hz⟩ := h
    dsimp only at hz
    by_cases hs : ∃ y, slotDestination T.1 x [g] = some (1,y)
    · obtain ⟨y, hy⟩ := hs
      obtain ⟨h1, h2, h3⟩ := moves_of_split hz hy
      have h4 := (moves_next h1).2
      subst h4
      refine .inr ⟨(g, C, N), ⟨fun b hb => ?_, h1, h2⟩, h3, steps_split hz hy⟩
      dsimp only at hb ⊢
      rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
      · exact hz
      · exact hz
      · rw [hb rfl, ← h3 rfl]; exact hz
    · left
      have H : ∃ w : Step × Fil × Fil, TargetSplit T (c.headD false) x w.1 w.2.1 w.2.2 := ⟨(g,C,N), hz⟩
      have he : H.choose = (g,C,N) := by
        obtain ⟨e1, e2, e3⟩ := split_unique H.choose_spec hz
        exact Prod.ext e1 (Prod.ext e2 e3)
      rw [targetedSteps, dite_eq_left H]
      simp only [he]
      split
      · next y hy => exact absurd ⟨y, hy⟩ hs
      · rfl
  · left; rw [targetedSteps, dite_eq_right h]

/-- Splits of a fixed disk: a coin costs one half. -/
theorem split_integral {T : Fil} {x : ℕ} (Q : Step × Fil × Fil → List Bool → ℝ≥0∞) (R : Step × Fil × Fil → ℝ≥0∞)
    (hR : ∀ z, Comp T x z → ∀ m, diskLoops z.2.2.2 ≤ m → ∫⁻ c, Q z c ∂tape m ≤ R z) {m : ℕ} (hm : diskLoops T.2 ≤ m) :
    ∫⁻ c, ∑' z, (if Comp T x z ∧ (uses z.1 = 1 → c.headD false = coinOf z.1) then Q z (c.drop (uses z.1)) else 0) ∂tape m ≤
      ∑' z, if Comp T x z then (1/2) ^ uses z.1 * R z else 0 := by
  rw [lintegral_tsum fun z => (measurable_of_countable _).aemeasurable]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : Comp T x z
  swap
  · simp [hz]
  rw [ite_eq_left hz]
  have hst := (split_stats (T := T.2) (N := z.2.2.2) (hz.1 (coinOf z.1) fun _ => rfl)).1
  have hu : uses z.1 = 0 ∨ uses z.1 = 1 := by rcases z.1 with _ | _ <;> simp [uses]
  rcases hu with hu | hu
  · rw [hu, pow_zero, one_mul]
    simp only [hz, true_and, zero_ne_one, false_imp_iff, ite_true, List.drop_zero]
    exact hR z hz m (by omega)
  · obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    rw [hu, pow_one]
    simp only [hz, true_and, true_imp_iff]
    rw [tape_head m fun b c => if b = coinOf z.1 then Q z c else 0]
    have h1 := hR z hz m (by omega)
    cases coinOf z.1
    · simp only [ite_true, Bool.true_eq_false, ite_false, lintegral_zero, mul_zero, add_zero]
      gcongr
    · simp only [ite_true, Bool.false_eq_true, ite_false, lintegral_zero, mul_zero, zero_add]
      gcongr

/-- The mass of a step from `(p,x)`, with its child. -/
def stepW (p x : ℕ) (m : Move) : ℝ≥0∞ :=
  if Moves p x m.1 (next p m.1) (tgt x m.1) then moveMass m * ENNReal.ofReal (S03.f (next p m.1) / S03.f p) else 0

/-- Average over the critical disk: first the step and its child, then a critical disk. -/
theorem split_average (p x : ℕ) (R : Step × Fil × Fil → ℝ≥0∞) :
    ∫⁻ D, ∑' z, (if Comp ⟨p,D⟩ x z then (1/2) ^ uses z.1 * R z else 0) ∂criticalDisk p ≤
      ∑' m : Move, stepW p x m * ∫⁻ N, R (m.1, m.2, ⟨next p m.1, N⟩) ∂criticalDisk (next p m.1) := by
  have key : ∀ z : Step × Fil × Fil, ∑' D : Disk p, (if Comp ⟨p,D⟩ x z then (1/2) ^ uses z.1 * R z else 0) * criticalDisk p {D} ≤
      if h : z.2.2.1 = next p z.1 then stepW p x (z.1, z.2.1) * (R z * criticalDisk (next p z.1) {h ▸ z.2.2.2}) else 0 := by
    rintro ⟨g, C, ⟨q, N⟩⟩
    by_cases hD : ∃ D : Disk p, Comp ⟨p,D⟩ x (g, C, ⟨q,N⟩)
    · obtain ⟨D, hD⟩ := hD
      rw [tsum_eq_single D fun D' hD' => by
        rw [ite_eq_right fun h => hD' (split_same (h.1 (coinOf g) fun _ => rfl) (hD.1 (coinOf g) fun _ => rfl)), zero_mul]]
      obtain ⟨h1, h2, h3⟩ := hD
      have h2' : Moves p x g q (tgt x g) := h2
      obtain rfl := (moves_next h2').1
      rw [ite_eq_left ⟨h1, h2, h3⟩]
      simp only [dite_true]
      have hm := split_mass_ge h2 h3 (h1 (coinOf g) fun _ => rfl)
      rw [stepW, ite_eq_left h2']
      calc _ = R (g, C, ⟨next p g, N⟩) * (criticalDisk p {D} * (1/2) ^ uses g) := by ring
        _ ≤ R (g, C, ⟨next p g, N⟩) * _ := mul_le_mul_right hm _
        _ = _ := by dsimp only; ring
    · push Not at hD
      simp only [hD, ite_false, zero_mul, tsum_zero, zero_le]
  rw [lintegral_countable']
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine (ENNReal.tsum_le_tsum key).trans ?_
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun g => ENNReal.tsum_le_tsum fun C => ?_
  rw [ENNReal.tsum_sigma', tsum_eq_single (next p g)]
  · simp only [dite_true]
    rw [lintegral_countable', ← ENNReal.tsum_mul_left]
  · intro q hq
    simp [hq]

/-- The step law is a law. -/
theorem step_total (p x : ℕ) : ∑' m, stepW p x m ≤ 1 := by
  have : IsProbabilityMeasure (criticalDisk p) := P397.disk_probability p
  have h1 : ∀ m : Move, stepW p x m ≤ ∫⁻ D, coinTape D {c | [m] <+: (targetedTrace ⟨p,D⟩ x c).steps} ∂criticalDisk p := by
    intro m
    unfold stepW
    split_ifs with h
    · have hs : Survives p x [m] := by
        obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := h
        have w0 : ∀ a, wsum [m] a = inc m.1 a := fun a => by rw [wsum_cons]; simp [wsum]
        intro j hj
        have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases hj' with rfl | rfl
        · simp only [List.take_zero, wsum, List.map_nil, List.sum_nil]; omega
        · rw [List.take_of_length_le (by simp)]; rw [w0, w0]; omega
      have h2 := P1498.Gap1_of p x [m] hs
      have w0 : ∀ a, wsum [m] a = inc m.1 a := fun a => by rw [wsum_cons]; simp [wsum]
      rw [w0, w0] at h2
      simpa [wordMass, next] using h2
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [← lintegral_tsum fun m => (measurable_of_countable _).aemeasurable]
  refine (lintegral_mono (g := fun _ => 1) fun D => ?_).trans (by simp)
  have hp : IsProbabilityMeasure (coinTape D) := (inferInstance : IsProbabilityMeasure (tape (diskLoops D)))
  dsimp only
  rw [← measure_iUnion (μ := coinTape D) (fun m m' hmm => ?_) fun m => .of_discrete]
  · exact prob_le_one
  · refine Set.disjoint_left.2 fun c hc hc' => hmm ?_
    simp only [mem_ofPred_eq] at hc hc'
    rcases hl : (targetedTrace ⟨p,D⟩ x c).steps with _ | ⟨a, l⟩
    · rw [hl] at hc; simp at hc
    · rw [hl] at hc hc'
      rw [List.cons_prefix_cons] at hc hc'
      exact hc.1.trans hc'.1.symm

end CriticalFK.P1491
