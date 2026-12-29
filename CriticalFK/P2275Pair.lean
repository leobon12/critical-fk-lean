import CriticalFK.P2275Clear
import CriticalFK.P2055Visit
import CriticalFK.P2029Sign

/-! P2275, part 3: **one caller of two explorations** (`Shared`, `RunAlike` of P2028): heights and lengths have the factor `unit i` = 2^i, turns are the same (`height_scaled`, `turn_same`); if the branches are alike before the end of the
first, they have the same end up to the unit (`Whole`, `whole_of`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding jump
open scoped ENNReal NNReal Classical Pointwise
namespace CriticalFK.P2275
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557
open K13 (Data Visit Met)
open P1552 (Full Visits Visited life track side jump piece)
open P1553 (aim height)
open P1602 (shellShift shellSphere)
open P1899 (ratio size)
open P1991 (Fine)
open P2028 (slow Shared RunAlike)
open S04 (boundaryCircle autMap DiskAut)

/-- Lengths and times of the prototype are those of the shell, times this. -/
def unit (i : ℕ) : ℝ≥0 := 2 ^ i

theorem unit_pos (i : ℕ) : 0 < unit i := pow_pos two_pos i
theorem unit_ne (i : ℕ) : unit i ≠ 0 := (unit_pos i).ne'
theorem slow_eq (i : ℕ) (u : ℝ≥0) : slow i u = unit i * u := rfl
theorem unit_coe (i : ℕ) : (unit i : ℝ) = 2 ^ i := by unfold unit; push_cast; rfl
theorem unit_real (i : ℕ) : (0 : ℝ) < unit i := unit_pos i
theorem ratio_pos (i : ℕ) : 0 < ratio i := by unfold P1899.ratio; positivity
theorem ratio_inv (i : ℕ) : (ratio i)⁻¹ = unit i := by rw [unit_coe]; exact inv_inv _
theorem div_ratio (i : ℕ) (x : ℝ) : x / ratio i = unit i * x := by rw [div_eq_mul_inv, ratio_inv, mul_comm]
theorem exists_unit (i : ℕ) (s : ℝ≥0) : ∃ u, s = unit i * u := ⟨(unit i)⁻¹ * s,(mul_inv_cancel_left₀ (unit_ne i) s).symm⟩
theorem unit_lt {i : ℕ} {x y : ℝ} : (unit i : ℝ) * x < unit i * y ↔ x < y := mul_lt_mul_iff_right₀ (unit_real i)

theorem inf_unit {i : ℕ} {f g : ℝ≥0 → ℝ} {A : Set ℝ≥0} (h : ∀ s ∈ A, g (unit i * s) = unit i * f s) : sInf (g '' ((fun u => unit i * u) '' A)) = unit i * sInf (f '' A) := by
  have e : g '' ((fun u => unit i * u) '' A) = (unit i : ℝ) • (f '' A : Set ℝ) := by
    rw [image_image, ← image_smul, image_image]; exact image_congr h
  rw [e, Real.sInf_smul_of_nonneg (NNReal.coe_nonneg _)]; rfl
theorem unit_Iic (i : ℕ) (s : ℝ≥0) : (fun u => unit i * u) '' Iic s = Iic (unit i * s) := (P230.mulIso (unit i) (unit_pos i)).image_Iic s
theorem unit_Iio (i : ℕ) (s : ℝ≥0) : (fun u => unit i * u) '' Iio s = Iio (unit i * s) := (P230.mulIso (unit i) (unit_pos i)).image_Iio s

theorem shell_inj (c : GridCode) : Function.Injective (shellSphere c) := by
  have := (P1991.move (shellShift c) (size c) (P1897.rad_ne c)).injective
  rwa [P1991.move_coe] at this

variable {c : GridCode} {i : ℕ} {r r' : Full} {V V' : Visits} {n n' j : ℕ}

/-! ### Lengths on the rim -/

section Rim
variable (F : Fine r V) (F' : Fine r' V') (hn : Met r.2.1 n) (hn' : Met r'.2.1 n') (S : Shared c i r r' n n')
include F F' hn hn' S

/-- The change of the chart, with what it does to sources and targets. -/
theorem change : ∃ A : DiskAut, (∀ v ∈ Metric.closedBall (0 : ℂ) 1, shellSphere c ((K13.quantum r'.2.1 n').embed v) = (K13.quantum r.2.1 n).embed (autMap A v)) ∧
    (K13.rim r'.2.1 n').map (autMap A) = (unit i : ℝ≥0∞) • K13.rim r.2.1 n ∧ autMap A (K13.source r'.2.1 n') = K13.source r.2.1 n ∧
    ∀ l, autMap A (K13.target r'.2.1 n' l) = K13.target r.2.1 n l := by
  obtain ⟨A,h1,h2⟩ := S.chart
  have N := F.nice n hn
  have N' := F'.nice n' hn'
  refine ⟨A,h1,?_,P1991.point_of F hn h1 N.ends.1 N'.ends.1 S.source,fun l => P1991.point_of F hn h1 (N.ends.2.2 l).1 (N'.ends.2.2 l).1 (S.target l)⟩
  rw [h2, ratio_inv]; congr 1; exact ENNReal.ofReal_coe_nnreal

omit F hn S in
theorem arc_scaled {A : DiskAut} (h : (K13.rim r'.2.1 n').map (autMap A) = (unit i : ℝ≥0∞) • K13.rim r.2.1 n) {x y : ℂ} (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) :
    K13.arc (K13.rim r'.2.1 n') x y = unit i * K13.arc (K13.rim r.2.1 n) (autMap A x) (autMap A y) := by
  obtain ⟨s',-,H'⟩ := (F'.nice n' hn').disk
  have e := P1863.arc_move h.symm H'.1 hx hy
  unfold K13.arc S04.arcMeasure
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← e, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

theorem height_scaled (j : ℕ) (σ : S07.Side) (l : ℕ) : height r'.2 n' j σ l = unit i * height r.2 n j σ l := by
  obtain ⟨A,-,h2,-,h4⟩ := change F F' hn hn' S
  have N' := F'.nice n' hn'
  have key := fun x y => arc_scaled (r := r) (n := n) F' hn' h2 (x := K13.target r'.2.1 n' x) (y := K13.target r'.2.1 n' y) (N'.ends.2.2 x).1 (N'.ends.2.2 y).1
  simp only [h4] at key
  cases σ
  · exact key l j
  · exact key j l

/-- **The source number.** -/
theorem turn_same {x x' : ℂ} (hx : x ∈ boundaryCircle) (hx' : x' ∈ boundaryCircle) (h : shellSphere c ((K13.quantum r'.2.1 n').embed x') = (K13.quantum r.2.1 n).embed x) :
    S04.lengthTurn (K13.rim r'.2.1 n') x' (K13.source r'.2.1 n') = S04.lengthTurn (K13.rim r.2.1 n) x (K13.source r.2.1 n) := by
  obtain ⟨A,h1,h2,h3,-⟩ := change F F' hn hn' S
  obtain ⟨s',-,H'⟩ := (F'.nice n' hn').disk
  rw [P1992.turn_moved (ENNReal.coe_ne_zero.2 (unit_ne i)) ENNReal.coe_ne_top h2 H'.1 hx' (F'.nice n' hn').ends.1, h3, P1991.point_of F hn h1 hx hx' h]
end Rim

/-! ### Whole branches -/

/-- **The branch (n',j) of r' is the branch (n,j) of r up to its end**, with the factor `unit i` for times and lengths. -/
structure Whole (c : GridCode) (i : ℕ) (r r' : Full) (n n' j : ℕ) : Prop where
  life : life r'.2 n' j = unit i * life r.2 n j
  track : ∀ u : ℝ≥0, (u : ℝ≥0∞) < P1552.life r.2 n j → shellSphere c (track r'.2 n' j (unit i * u)) = track r.2 n j u
  side : ∀ (u : ℝ≥0) σ, side r'.2 n' j σ (unit i * u) = unit i * side r.2 n j σ u
  jump : ∀ (u : ℝ≥0) σ, 0 < u → (u : ℝ≥0∞) < P1552.life r.2 n j → jump r'.2 n' j σ (unit i * u) = unit i * jump r.2 n j σ u
  piece : ∀ (u : ℝ≥0) σ, 0 < u → (u : ℝ≥0∞) < P1552.life r.2 n j → P1552.jump r.2 n j σ u ≠ 0 → piece r'.2 n' j σ (unit i * u) = shellSphere c ⁻¹' piece r.2 n j σ u

theorem Whole.lt_life (W : Whole c i r r' n n' j) (u : ℝ≥0) : ((unit i * u : ℝ≥0) : ℝ≥0∞) < P1552.life r'.2 n' j ↔ (u : ℝ≥0∞) < P1552.life r.2 n j := by
  rw [W.life, ENNReal.coe_mul]
  exact ENNReal.mul_lt_mul_iff_right (ENNReal.coe_ne_zero.2 (unit_ne i)) ENNReal.coe_ne_top

theorem whole_of (F : Fine r V) (F' : Fine r' V') (hv : Visited V n) (hv' : Visited V' n') (K : Fork r.2 n) (K' : Fork r'.2 n') (S : Shared c i r r' n n')
    (h0 : 0 < life r.2 n j) (R : ∀ T : ℝ≥0, (T : ℝ≥0∞) < life r.2 n j → RunAlike c i r r' n n' j T) : Whole c i r r' n n' j := by
  obtain ⟨L,hL⟩ : ∃ L : ℝ≥0, (L : ℝ≥0∞) = life r.2 n j := ⟨_,ENNReal.coe_toNNReal (F.finish.finite n hv j).ne⟩
  obtain ⟨L',hL'⟩ : ∃ L : ℝ≥0, (L : ℝ≥0∞) = life r'.2 n' j := ⟨_,ENNReal.coe_toNNReal (F'.finish.finite n' hv' j).ne⟩
  have lt : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < life r.2 n j ↔ u < L := by intro u; rw [← hL]; exact ENNReal.coe_lt_coe
  have lt' : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < life r'.2 n' j ↔ u < L' := by intro u; rw [← hL']; exact ENNReal.coe_lt_coe
  have hL0 : 0 < L := by exact lt.1 (by simpa using h0)
  have tr : ∀ u : ℝ≥0, (u : ℝ≥0∞) < life r.2 n j → shellSphere c (track r'.2 n' j (unit i * u)) = track r.2 n j u := fun u hu => (R u hu).track u le_rfl
  have e : L' = unit i * L := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) ?_
    · have hlt' := lt'.2 hlt
      have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hL0⟩
      have c1 : Tendsto (fun u => shellSphere c (track r'.2 n' j (unit i * u))) (𝓝[<] L) (𝓝 (shellSphere c (track r'.2 n' j (unit i * L)))) := by
        have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life r'.2 n' j} := isOpen_lt ENNReal.continuous_coe continuous_const
        have h1 := (K'.cont j).continuousAt (ho.mem_nhds hlt')
        have h2 : ContinuousAt (fun u : ℝ≥0 => unit i * u) L := by fun_prop
        exact ((P2028.shell_continuous c).continuousAt.comp (ContinuousAt.comp (f := fun u : ℝ≥0 => unit i * u) h1 h2)).tendsto.mono_left nhdsWithin_le_nhds
      have c2 := F.finish.arrives n hv j
      rw [← hL, ENNReal.toNNReal_coe] at c2
      have c3 := tendsto_nhds_unique (c1.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu using tr u (lt.2 hu))) c2
      rw [show aim r.2 n j = _ from (S.target j).symm] at c3
      exact F'.finish.avoids n' hv' j j _ hlt' (shell_inj c c3)
    · by_contra hlt
      obtain ⟨v,hv1,hv2⟩ := exists_between (not_le.1 hlt)
      obtain ⟨u,rfl⟩ := exists_unit i v
      have hu : u < L := lt_of_mul_lt_mul_left hv2 (zero_le)
      exact absurd (lt'.1 ((R u (lt.2 hu)).life u le_rfl)) (not_lt.2 hv1.le)
  have hlife : life r'.2 n' j = unit i * life r.2 n j := by rw [← hL, ← hL', e, ENNReal.coe_mul]
  refine ⟨hlife,tr,fun u σ => ?_,fun u σ h1 h2 => ?_,fun u σ h1 h2 h3 => (R u h2).piece u le_rfl h1 σ h3⟩
  · by_cases hu : (u : ℝ≥0∞) < life r.2 n j
    · exact ((R u hu).side u le_rfl σ).trans (div_ratio i _)
    · rw [K.dead j σ u hu, mul_zero]
      refine K'.dead j σ _ fun h => hu (lt.2 ?_)
      have := lt'.1 h
      rw [e] at this
      exact lt_of_mul_lt_mul_left this zero_le
  · exact ((R u h2).jump u le_rfl h1 σ).trans (div_ratio i _)

end CriticalFK.P2275
#print axioms CriticalFK.P2275.whole_of
#print axioms CriticalFK.P2275.height_scaled
#print axioms CriticalFK.P2275.turn_same
