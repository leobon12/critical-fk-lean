import CriticalFK.P516Topology
import CriticalFK.P571Modulus
import CriticalFK.P30Clock
import CriticalFK.P30Sph
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! P542: density budgets bound the extremal lengths of round rings from below; a curve with a fixed spherical
advance crosses one of finitely many rings (p. 148). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- The curves of the chart which run through a ring, for one comparison chart f. -/
def ringFam (f : ST1.Sphere ≃ₜ ST1.Sphere) (R : ℝ) (r : RoundRing) : Set (Curve ST1.Sphere) :=
  {γ | range γ ⊆ f '' (pt '' Metric.ball 0 R) ∧
    ((planeExtension R).comp ⟨f.symm, f.symm.continuous⟩).comp γ ∈ r.through}

/-- The slightly smaller ring inside the ring with radii s and 2s. -/
def narrow (z : ℂ) (s : ℝ) : RoundRing := ⟨z, s, 6 / 5, 9 / 5⟩

/-- A lower bound from one density. -/
theorem le_extremalLength {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {A : Measure X}
    (hA : ∃ ρ, AdmissibleDensity A ρ) {Γ : Set (Curve X)} {g : X → ℝ≥0∞} (hg : Measurable g)
    {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (h1 : ∀ γ ∈ Γ, ENNReal.ofReal l ≤ lineIntegral g γ)
    (h2 : energy A g ≤ ENNReal.ofReal E) : ENNReal.ofReal (l ^ 2 / E) ≤ extremalLength A Γ := by
  rw [P571.extremalLength_eq hA, ENNReal.le_inv_iff_le_inv]
  have hl0 : ENNReal.ofReal l ≠ 0 := by simpa using hl
  refine (P571.mod_le (ρ := fun x => (ENNReal.ofReal l)⁻¹ * g x) (hg.const_mul _) fun γ hγ => ?_).trans ?_
  · rw [P571.lineIntegral_smul _ hg]
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal l)⁻¹ * ENNReal.ofReal l :=
          (ENNReal.inv_mul_cancel hl0 ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by gcongr; exact h1 γ hγ
  · rw [P571.energy_smul A _ hg, ← ENNReal.ofReal_inv_of_pos hl,
      ← ENNReal.ofReal_inv_of_pos (show 0 < l ^ 2 / E by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

/-- Endpoints and range of a curve through a ring. -/
theorem through_bounds {r : RoundRing} (h : r.innerRatio * r.radius ≤ r.outerRatio * r.radius)
    {p : Curve ℂ} (hp : p ∈ r.through) :
    dist (p ⟨0, by norm_num⟩) r.center = r.innerRatio * r.radius ∧
    dist (p ⟨1, by norm_num⟩) r.center = r.outerRatio * r.radius ∧
    ∀ t, r.innerRatio * r.radius ≤ dist (p t) r.center ∧ dist (p t) r.center ≤ r.outerRatio * r.radius := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨h0, h1, fun t => ?_⟩
  by_cases ht0 : (t : ℝ) = 0
  · have ht : t = ⟨0, by norm_num⟩ := Subtype.ext ht0
    rw [ht]; exact ⟨h0.ge, h0.le.trans h⟩
  by_cases ht1 : (t : ℝ) = 1
  · have ht : t = ⟨1, by norm_num⟩ := Subtype.ext ht1
    rw [ht]; exact ⟨h.trans h1.ge, h1.le⟩
  have := h2 t (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) (lt_of_le_of_ne t.2.2 ht1)
  exact ⟨this.1.le, this.2.le⟩

/-- The constant of C8.4 in terms of the constants of the budget. -/
def ringConst (c C : ℝ) : ℝ := c ^ 2 / (256 * Real.pi * C)

theorem ringConst_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : 0 < ringConst c C := by
  unfold ringConst; positivity

/-- A budget on the ball of radius 3s bounds every ring with radii between s and 2s. -/
theorem ring_of_budget {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {R c C a : ℝ} (hc : 0 < c) (hC : 0 < C) (ha : 0 < a)
    {z : ℂ} {s : ℝ} (hs : 0 < s)
    (h : DensityBudgetOn (fun _ => roundArea)
      (fun j => (planeExtension R).comp ⟨(f j).symm, (f j).symm.continuous⟩)
      (fun j => f j '' (pt '' Metric.ball 0 R)) (fun _ => 1) (Metric.ball z (3 * s)) c C a)
    {u v : ℝ} (huv : u + 1 / 2 ≤ v) (hv : v ≤ 2) :
    ∀ᶠ j in atTop, ENNReal.ofReal (ringConst c C) ≤
      extremalLength roundArea (ringFam (f j) R ⟨z, s, u, v⟩) := by
  have hlim : Tendsto (fun N : ℕ => C * Real.exp (-a * N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => a * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    simpa [Function.comp_def] using h2
  obtain ⟨N, ⟨g, hg⟩, hN⟩ := (h.and (hlim.eventually_lt_const
    (show (0 : ℝ) < min (c * s / 4) s by positivity))).exists
  have hN1 := hN.trans_le (min_le_left _ _)
  have hN2 := hN.trans_le (min_le_right _ _)
  filter_upwards [hg] with j hj
  obtain ⟨hm, -, hE, hγ⟩ := hj
  have hvol : energy roundArea (g j) ≤ ENNReal.ofReal (C * (Real.pi * (4 * s) ^ 2)) := by
    have h1 : enlargement (Metric.ball z (3 * s)) (C * Real.exp (-a * N)) ⊆ Metric.ball z (4 * s) := by
      refine iUnion₂_subset fun w hw y hy => ?_
      have h2 := dist_triangle y w z
      rw [Metric.mem_ball] at hw hy ⊢
      linarith
    rw [ENNReal.ofReal_one, one_mul] at hE
    refine hE.trans ?_
    rw [ENNReal.ofReal_mul hC.le]
    gcongr
    refine (measure_mono h1).trans (le_of_eq ?_)
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (by positivity), mul_comm]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have hl : ∀ γ ∈ ringFam (f j) R ⟨z, s, u, v⟩, ENNReal.ofReal (c * s / 4) ≤ lineIntegral (g j) γ := by
    intro γ hγr
    have hb := through_bounds (r := ⟨z, s, u, v⟩) (by
      change u * s ≤ v * s; exact mul_le_mul_of_nonneg_right (by linarith) hs.le) hγr.2
    set p := ((planeExtension R).comp ⟨(f j).symm, (f j).symm.continuous⟩).comp γ with hp
    have h3 : range (((planeExtension R).comp ⟨(f j).symm, (f j).symm.continuous⟩) ∘ γ) ⊆
        Metric.ball z (3 * s) := by
      rintro _ ⟨t, rfl⟩
      have h4 := (hb.2.2 t).2
      change dist (p t) z ≤ v * s at h4
      change dist (p t) z < 3 * s
      nlinarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hγ γ hγr.1 h3).1
    have h5 : s / 2 ≤ projectedDiameter
        ((planeExtension R).comp ⟨(f j).symm, (f j).symm.continuous⟩) γ := by
      have h6 := Metric.dist_le_diam_of_mem (Metric.isBounded_ball.subset h3)
        (mem_range_self (⟨1, by norm_num⟩ : Time)) (mem_range_self (⟨0, by norm_num⟩ : Time))
      refine le_trans ?_ h6
      change s / 2 ≤ dist (p ⟨1, by norm_num⟩) (p ⟨0, by norm_num⟩)
      have h7 := dist_triangle (p ⟨1, by norm_num⟩) (p ⟨0, by norm_num⟩) z
      have h8 : dist (p ⟨0, by norm_num⟩) z = u * s := hb.1
      have h9 : dist (p ⟨1, by norm_num⟩) z = v * s := hb.2.1
      rw [h8, h9] at h7
      nlinarith
    nlinarith
  have := le_extremalLength P30.exists_density_round hm (by positivity) (by positivity) hl hvol
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) this
  unfold ringConst
  field_simp
  ring

/-- Extremal length of a finite union. -/
theorem extremalLength_biUnion {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {A : Measure X}
    (hA : ∃ ρ, AdmissibleDensity A ρ) {ι : Type*} (F : Finset ι) (hF : F.Nonempty) (Γ : ι → Set (Curve X))
    {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ F, ENNReal.ofReal c ≤ extremalLength A (Γ i)) :
    ENNReal.ofReal (c / F.card) ≤ extremalLength A (⋃ i ∈ F, Γ i) := by
  classical
  have key : P571.mod A (⋃ i ∈ F, Γ i) ≤ ∑ i ∈ F, P571.mod A (Γ i) := by
    clear h hF
    induction F using Finset.induction_on with
    | empty =>
      refine (P571.mod_le (ρ := fun _ => 0) measurable_const (by simp)).trans (by simp)
    | insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
      refine le_trans ?_ (add_le_add_right ih _)
      refine ENNReal.le_of_forall_pos_le_add fun e he hlt => ?_
      have h1 := (ENNReal.add_lt_top.1 hlt)
      have he' : ((e / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (half_pos he).ne'
      obtain ⟨ρ, h2⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right h1.1.ne he')
      obtain ⟨h2, h3⟩ := iInf_lt_iff.1 h2
      obtain ⟨σ, h4⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right h1.2.ne he')
      obtain ⟨h4, h5⟩ := iInf_lt_iff.1 h4
      refine (P571.mod_le (ρ := fun x => max (ρ x) (σ x)) (h2.1.max h4.1) ?_).trans ?_
      · rintro γ (hγ | hγ)
        · exact (h2.2 γ hγ).trans (lintegral_mono fun x => le_max_left _ _)
        · exact (h4.2 γ hγ).trans (lintegral_mono fun x => le_max_right _ _)
      · have h6 : energy A (fun x => max (ρ x) (σ x)) ≤ energy A ρ + energy A σ := by
          unfold S15.energy
          rw [← lintegral_add_left (h2.1.pow_const 2)]
          refine lintegral_mono fun x => ?_
          rcases max_cases (ρ x) (σ x) with h | h <;> simp [h.1]
        refine h6.trans ((add_le_add h3.le h5.le).trans (le_of_eq ?_))
        have : (e : ℝ≥0∞) = ((e / 2 : ℝ≥0) : ℝ≥0∞) + ((e / 2 : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, add_halves]
        rw [this]; unfold P571.mod; ring
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  rw [P571.extremalLength_eq hA, ENNReal.le_inv_iff_le_inv]
  refine key.trans ((Finset.sum_le_sum fun i hi => ?_).trans
    (le_of_eq (Finset.sum_const (ENNReal.ofReal c)⁻¹))) |>.trans ?_
  · have := h i hi
    rwa [P571.extremalLength_eq hA, ENNReal.le_inv_iff_le_inv] at this
  · rw [nsmul_eq_mul, ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

end CriticalFK.P542
