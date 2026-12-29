import CriticalFK.P1491Hit
import CriticalFK.P579Limit

/-! P1491, law of the disk in use, fourth part: the mass of all steps with a child of order `P` is at most a constant over the number of steps `r`,
spread over the perimeters like a uniform law. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1491
open CriticalFK.I01 F14 S03 P503 P578 P1498

theorem runs_total (l : ℕ) : ∑' k : ℕ, (Nat.choose (k+l) l : ℝ≥0∞) * ENNReal.ofReal ((1/2:ℝ)^(k+1+l)) = 1 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one l (r := (1/2:ℝ)) (by norm_num)).mul_left ((1/2:ℝ)^(l+1))
  have e1 : (1/2:ℝ)^(l+1) * (1 / (1 - 1/2)^(l+1)) = 1 := by
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]; field_simp
  rw [e1] at h
  have h0 : ∀ k : ℕ, (0:ℝ) ≤ (1/2:ℝ)^(l+1) * ((Nat.choose (k+l) l : ℝ) * (1/2)^k) := fun k => by positivity
  have h2 : ∀ k : ℕ, (Nat.choose (k+l) l : ℝ≥0∞) * ENNReal.ofReal ((1/2:ℝ)^(k+1+l)) =
      ENNReal.ofReal ((1/2:ℝ)^(l+1) * ((Nat.choose (k+l) l : ℝ) * (1/2)^k)) := fun k => by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; rw [show k + 1 + l = (l+1) + k by omega, pow_add]; ring
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- All steps with a given child: two bridges, and rings of all lengths of total weight one. -/
theorem child_total (G : ℕ → ℝ≥0∞) : ∑' g : Step, S20.markedMass g * G g.child =
    4 * ∑' k : ℕ, ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f k) * G k := by
  set A := ∑' k : ℕ, ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f k) * G k with hA
  have hf : ∀ s, ∑' r : List ℕ, S20.markedMass (.face s r) * G (Step.face s r).child = A := by
    intro s
    have e : ∀ r : List ℕ, S20.markedMass (.face s r) * G (Step.face s r).child =
        if 0 < r.length then (fun k l => ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * (1/2:ℝ)^(k+l) * S03.f l) * G l) r.length r.sum else 0 := by
      intro r
      simp only [S20.markedMass, S08.markedWeight, Step.child]
      split_ifs <;> simp
    refine (tsum_congr e).trans ((P160.tsum_all_runs fun k l => ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * (1/2:ℝ)^(k+l) * S03.f l) * G l).trans ?_)
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun l => ?_
    have h2 : ∀ k : ℕ, (Nat.choose (k+l) l : ℝ≥0∞) * (ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * (1/2:ℝ)^(k+1+l) * S03.f l) * G l) =
        ((Nat.choose (k+l) l : ℝ≥0∞) * ENNReal.ofReal ((1/2:ℝ)^(k+1+l))) * (ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f l) * G l) := fun k => by
      rw [show S03.cStar⁻¹ ^ 2 * (1/2:ℝ)^(k+1+l) * S03.f l = (1/2:ℝ)^(k+1+l) * (S03.cStar⁻¹ ^ 2 * S03.f l) by ring,
        ENNReal.ofReal_mul (by positivity)]
      ring
    rw [tsum_congr h2, ENNReal.tsum_mul_right, runs_total, one_mul]
  have hb : ∀ s, ∑' j : ℕ, S20.markedMass (.bridge s j) * G (Step.bridge s j).child = A := fun s => rfl
  rw [P160.tsum_step, hb, hb, hf, hf]
  ring

theorem log_compare {A B L : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hL : 1 ≤ L) (h : B ≤ L * A) :
    Real.log (A+1) / A^2 ≤ L^2 * (Real.log (B+1) / B^2) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have l2 : 0 < Real.log (B+1) := Real.log_pos (by linarith)
  have l1 : 0 < Real.log (A+1) := Real.log_pos (by linarith)
  rcases le_total A B with h1 | h1
  · have h3 : Real.log (A+1) ≤ Real.log (B+1) := Real.log_le_log (by linarith) (by linarith)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : B^2 ≤ (L*A)^2 := by gcongr
    calc _ ≤ Real.log (B+1) * (L*A)^2 := by gcongr
      _ = _ := by ring
  · have h3 : Real.log (A+1) ≤ (A/B) * Real.log (B+1) := by
      have h4 := one_add_mul_self_le_rpow_one_add (s := B) (p := A/B) (by linarith) ((one_le_div hB0).2 h1)
      rw [div_mul_cancel₀ _ hB0.ne', add_comm 1 A, add_comm 1 B] at h4
      calc _ ≤ Real.log ((B+1)^(A/B)) := Real.log_le_log (by linarith) h4
        _ = _ := Real.log_rpow (by linarith) _
    have h5 : Real.log (A+1) / A^2 ≤ Real.log (B+1) / B^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (A/B) * Real.log (B+1) * B^2 := by gcongr
        _ = Real.log (B+1) * (A*B) := by field_simp
        _ ≤ _ := by gcongr; nlinarith
    refine h5.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))

/-- `f` is almost decreasing. -/
theorem f_compare {L : ℝ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, (p:ℝ) + 1 ≤ L * (q + 1) → S03.f q / S03.f p ≤ C := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, h⟩, -⟩ := P75.U3_criticalDisk_of P73.E3_3_of
  refine ⟨C₂ * L^2 / C₁, by positivity, fun p q hpq => ?_⟩
  rw [div_le_div_iff₀ (f_pos p) h1]
  have h3 := log_compare (A := (q:ℝ)+1) (B := (p:ℝ)+1) (by linarith [q.cast_nonneg (α := ℝ)]) (by linarith [p.cast_nonneg (α := ℝ)]) hL hpq
  rw [show (q:ℝ)+1+1 = q+2 by ring, show (p:ℝ)+1+1 = p+2 by ring] at h3
  calc _ ≤ C₂ * Real.log (q+2) / (q+1:ℝ)^2 * C₁ := by gcongr; exact (h q).2
    _ = C₂ * C₁ * (Real.log (q+2) / (q+1:ℝ)^2) := by ring
    _ ≤ C₂ * C₁ * (L^2 * (Real.log (p+2) / (p+1:ℝ)^2)) := by gcongr
    _ = C₂ * L^2 * (C₁ * Real.log (p+2) / (p+1:ℝ)^2) := by ring
    _ ≤ _ := by gcongr; exact (h p).1

theorem log_unit : ∀ᶠ r : ℝ in atTop, Real.log (unitPerimeter r + 1) ≤ 3 * Real.log r := by
  filter_upwards [eventually_ge_atTop 2] with r hr
  have h0 : 0 < Real.log r := Real.log_pos (by linarith)
  have h1 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpi : 2 / Real.pi^2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have h2 : unitPerimeter r ≤ r^2 := by
    unfold unitPerimeter
    calc _ ≤ 1 * r * r := by gcongr
      _ = _ := by ring
  have h3 : 0 ≤ unitPerimeter r := by unfold unitPerimeter; positivity
  have h4 : unitPerimeter r + 1 ≤ r^3 := by nlinarith
  calc _ ≤ Real.log (r^3) := Real.log_le_log (by linarith) h4
    _ = _ := by rw [Real.log_pow]; norm_num

/-- The step weight of a large child. -/
theorem f_upper {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ k : ℕ, a * unitPerimeter r ≤ k →
    S03.f k ≤ C / (r * unitPerimeter r) := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, h⟩, -⟩ := P75.U3_criticalDisk_of P73.E3_3_of
  set L : ℝ := max 1 (1/a) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  refine ⟨C₂ * L^2 * (3 * Real.pi^2 / 2), by positivity, ?_⟩
  filter_upwards [log_unit, eventually_ge_atTop 2, P579.tendsto_unitPerimeter.eventually_ge_atTop 1] with r g1 g2 g3 k hk
  set P := unitPerimeter r with hP
  have hr : 0 < r := by linarith
  have hB : P ≤ L * ((k:ℝ)+1) := by
    have : P ≤ 1/a * k := by rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
    calc P ≤ 1/a * k := this
      _ ≤ L * k := by gcongr; exact le_max_right _ _
      _ ≤ _ := by gcongr; linarith
  have h3 := log_compare (A := (k:ℝ)+1) (B := P) (by linarith [k.cast_nonneg (α := ℝ)]) g3 hL1 hB
  rw [show (k:ℝ)+1+1 = k+2 by ring] at h3
  have hlog : Real.log r = P * Real.pi^2 / (2 * r) := by
    rw [hP]; unfold unitPerimeter; field_simp
  have hP0 : 0 < P := by linarith
  calc S03.f k ≤ C₂ * Real.log (k+2) / (k+1:ℝ)^2 := (h k).2
    _ = C₂ * (Real.log (k+2) / (k+1:ℝ)^2) := by ring
    _ ≤ C₂ * (L^2 * (Real.log (P+1) / P^2)) := by gcongr
    _ ≤ C₂ * (L^2 * (3 * Real.log r / P^2)) := by gcongr
    _ = _ := by rw [hlog]; field_simp

/-- The window of perimeters of order `P`. -/
def win (a P : ℝ) : Finset ℕ := Finset.Icc ⌈a * P⌉₊ ⌊P / a⌋₊

theorem mem_win {a P : ℝ} (ha : 0 < a) (hP : 0 < P) {k : ℕ} : k ∈ win a P ↔ a * P ≤ k ∧ (k:ℝ) ≤ P / a := by
  rw [win, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity)]

/-- A child of order `P`, with a next perimeter of order at least `P`. -/
def big (a P : ℝ) (ψ : Fil → ℝ≥0∞) (p' : ℕ) (C : Fil) : ℝ≥0∞ := if a * P ≤ p' ∧ C.1 ∈ win a P then ψ C else 0

/-- **The bound for one step.** -/
theorem step_big {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ (ψ : Fil → ℝ≥0∞) (p x : ℕ),
    ∑' m : Move, stepW p x m * big a (unitPerimeter r) ψ (next p m.1) m.2 ≤
      ENNReal.ofReal (C / (r * unitPerimeter r)) * ∑ k ∈ win a (unitPerimeter r), ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k := by
  obtain ⟨C₁, hC₁, h1⟩ := f_compare (L := 3 + 1/a^2) (by linarith [show 0 < 1/a^2 by positivity])
  obtain ⟨C₂, hC₂, h2⟩ := f_upper ha
  have hc := P75.cStar_pos
  refine ⟨4 * (S03.cStar⁻¹ ^ 2 * C₂) * C₁, by positivity, ?_⟩
  filter_upwards [h2, eventually_ge_atTop 2, P579.tendsto_unitPerimeter.eventually_ge_atTop 1] with r g1 g2 g3 ψ p x
  set P := unitPerimeter r with hP
  have hP0 : 0 < P := by linarith
  have hr : 0 < r := by linarith
  have key : ∀ m : Move, stepW p x m * big a P ψ (next p m.1) m.2 ≤
      moveMass m * (ENNReal.ofReal C₁ * if m.2.1 ∈ win a P then ψ m.2 else 0) := by
    rintro ⟨g, C⟩
    unfold stepW big
    dsimp only
    by_cases hM : Moves p x g (next p g) (tgt x g)
    swap
    · rw [ite_eq_right hM, zero_mul]; exact zero_le
    by_cases hb : a * P ≤ (next p g : ℕ) ∧ C.1 ∈ win a P
    swap
    · rw [ite_eq_right hb, mul_zero]; exact zero_le
    by_cases hz : moveMass (g, C) = 0
    · simp [hz]
    have hC : C.1 = g.child := by
      by_contra hne
      exact hz (by rw [moveMass_eq, dite_eq_right hne])
    rw [ite_eq_left hM, ite_eq_left hb, ite_eq_left hb.2, mul_assoc]
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨w1, w2⟩ := (mem_win ha hP0).1 hb2
    gcongr
    refine h1 _ _ ?_
    generalize next p g = q at hM hb1 ⊢
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hM
    have hq0 : (0:ℝ) ≤ q := q.cast_nonneg
    have hsq : (0:ℝ) < 1/a^2 := by positivity
    rcases g with ⟨s, j⟩ | ⟨s, runs⟩
    · have hq : p = q + j + 2 := by
        cases s <;> simp [inc, Step.side, Step.increment] at m3 m4 <;> omega
      have hj : (j:ℝ) ≤ P / a := by rw [show j = C.1 from hC.symm]; exact w2
      have h5 : P / a ≤ 1/a^2 * q := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ ha (by positivity), one_mul]
        nlinarith
      rw [hq]; push_cast; nlinarith
    · have hq : p ≤ q + 1 := by
        have := m7 s runs rfl
        cases s <;> simp [inc, Step.side, Step.increment] at m3 m4 <;> omega
      have hq' : (p:ℝ) ≤ q + 1 := by exact_mod_cast hq
      nlinarith
  refine (ENNReal.tsum_le_tsum key).trans ?_
  rw [tsum_moves fun m : Move => ENNReal.ofReal C₁ * if m.2.1 ∈ win a P then ψ m.2 else 0]
  have e1 : ∀ g : Step, S20.markedMass g * ∫⁻ D, (ENNReal.ofReal C₁ * if (⟨g.child,D⟩ : Fil).1 ∈ win a P then ψ ⟨g.child,D⟩ else 0) ∂criticalDisk g.child =
      S20.markedMass g * (fun k => ENNReal.ofReal C₁ * if k ∈ win a P then ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k else 0) g.child := by
    intro g
    dsimp only
    rw [lintegral_const_mul _ .of_discrete]
    split_ifs <;> simp
  refine le_trans (le_of_eq ((tsum_congr e1).trans
    (child_total fun k => ENNReal.ofReal C₁ * if k ∈ win a P then ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k else 0))) ?_
  have e2 : ∀ k : ℕ, ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f k) * (ENNReal.ofReal C₁ * if k ∈ win a P then ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k else 0) ≤
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * C₂ * C₁ / (r * P)) * if k ∈ win a P then ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k else 0 := by
    intro k
    split_ifs with hk
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (f_pos k).le)]
      gcongr
      calc _ ≤ S03.cStar⁻¹ ^ 2 * (C₂ / (r * P)) * C₁ := by gcongr; exact g1 k ((mem_win ha hP0).1 hk).1
        _ = _ := by ring
    · simp
  calc _ ≤ 4 * ∑' k : ℕ, ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * C₂ * C₁ / (r * P)) * (if k ∈ win a P then ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k else 0) := by
        exact mul_le_mul_right (ENNReal.tsum_le_tsum e2) _
    _ = ENNReal.ofReal (4 * (S03.cStar⁻¹ ^ 2 * C₂) * C₁ / (r * P)) * ∑' k : ℕ, (if k ∈ win a P then ∫⁻ D, ψ ⟨k,D⟩ ∂criticalDisk k else 0) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring
    _ = _ := by
        congr 1
        rw [tsum_eq_sum (s := win a P) fun k hk => ite_eq_right hk]
        exact Finset.sum_congr rfl fun k hk => ite_eq_left hk

end CriticalFK.P1491
