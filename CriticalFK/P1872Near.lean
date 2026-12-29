import CriticalFK.P1872Field
import CriticalFK.P1872Length

/-! P1872: the density of the two fields, for one sample: after a smooth shift in a small disk with centre in a compact set it is
at least one half of the old value. Finitely many loops carry two thirds of the sum; their lengths and the height change little. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open ST2 I01 S10
open ST3 (Occurrence occurrenceLoop)

abbrev Sample := (State × ℝ) × AuxiliaryField

/-- The density of the two fields against `P567.refFields`, before it is read from the fields. -/
def fieldDens (b p c κ : ℝ) (ℓ : State × ST3.Loop → ℝ) (x : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-2 * x.1.2)) * loopSum (weight b p c κ) ℓ ((x.1.1,loopsOf x.2),x.1.2)

/-- What is used of one sample. -/
structure Fine (b p c κ : ℝ) (ℓ : State × ST3.Loop → ℝ) (x : Sample) : Prop where
  area : P569.AreaRead (realField x.1.1 x.1.2) x.1.2
  loops : ∀ i : Occurrence (loopsOf x.2), (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
    P1818.Cuts (x.1.1,occurrenceLoop i) ∧ ℓ (x.1.1,occurrenceLoop i) = S09.intrinsicLength x.1.1 (occurrenceLoop i) ∧
      0 < S09.intrinsicLength x.1.1 (occurrenceLoop i)
  fin : fieldDens b p c κ ℓ x ≠ ⊤

/-- The term of a loop: v is its length on the surface with height t. -/
def value (b p c κ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * q.2) * (c * Real.exp (b * q.2) * (κ * q.1) ^ p * Real.exp (-(κ * q.1) - (κ * q.1)⁻¹))

theorem value_eq (b p c κ l t : ℝ) :
    ENNReal.ofReal (Real.exp (-2 * t)) * weight b p c κ l t = ENNReal.ofReal (value b p c κ (Real.exp t * l,t)) := by
  rw [weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, value]
  simp only [show κ * l * Real.exp t = κ * (Real.exp t * l) by ring]

theorem value_pos {b p c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {v : ℝ} (hv : 0 < v) (t : ℝ) : 0 < value b p c κ (v,t) := by
  unfold value; positivity

theorem value_near {b p c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v' t', |v' - v| ≤ δ → |t' - t| ≤ δ → value b p c κ (v,t) ≤ 4/3 * value b p c κ (v',t') := by
  have h0 := value_pos (b := b) (p := p) hc hκ hv t
  have hne : κ * v ≠ 0 := (mul_pos hκ hv).ne'
  have h1 : ContinuousAt (fun q : ℝ × ℝ => κ * q.1) (v,t) := by fun_prop
  have hc : ContinuousAt (value b p c κ) (v,t) := by
    have h2 : ContinuousAt (fun q : ℝ × ℝ => (κ * q.1) ^ p) (v,t) := h1.rpow_const (Or.inl hne)
    have h3 : ContinuousAt (fun q : ℝ × ℝ => (κ * q.1)⁻¹) (v,t) := h1.inv₀ hne
    have h4 : ContinuousAt (fun q : ℝ × ℝ => Real.exp (-(κ * q.1) - (κ * q.1)⁻¹)) (v,t) :=
      Real.continuous_exp.continuousAt.comp (h1.neg.sub h3)
    have h5 : ContinuousAt (fun q : ℝ × ℝ => Real.exp (-2 * q.2)) (v,t) := by fun_prop
    have h6 : ContinuousAt (fun q : ℝ × ℝ => c * Real.exp (b * q.2)) (v,t) := by fun_prop
    exact h5.mul ((h6.mul h2).mul h4)
  have h7 : ∀ᶠ q in 𝓝 (v,t), 3/4 * value b p c κ (v,t) < value b p c κ q := hc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, h8⟩ := Metric.eventually_nhds_iff.1 h7
  refine ⟨δ / 2, half_pos hδ, fun v' t' hv' ht' => ?_⟩
  have h9 : dist (v',t') (v,t) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le hv' ht').trans_lt (half_lt_self hδ)
  linarith [h8 h9]

/-- The height changes little. -/
theorem height_near {h : PlaneField} {t : ℝ} (hA : P569.AreaRead h t) {K : Set ℂ} (hK : IsCompact K) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : ℂ → ℝ) (c : ℂ) (t' : ℝ), Continuous f → (∀ z, |f z| ≤ M) → c ∈ K →
      (∀ z ∉ Metric.closedBall c r, f z = 0) → P569.AreaRead (h + regular ⊤ f) t' → |t' - t| ≤ δ := by
  have hfin : IsFiniteMeasure (P569.areaOf h) := ⟨by rw [hA.mass]; exact ENNReal.ofReal_lt_top⟩
  have hlog : ContinuousAt Real.log (Real.exp (2 * t)) := Real.continuousAt_log (Real.exp_pos _).ne'
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 hlog (2 * δ) (by linarith)
  set k := Real.exp (2 * |M|) with hk
  have hk0 : 0 < k := Real.exp_pos _
  obtain ⟨r, hr, h2⟩ := P569.small_balls hA.no_atoms hK (ε := ENNReal.ofReal (η / (2 * k))) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨r, hr, fun f c t' hf hM hc hs hA' => ?_⟩
  obtain ⟨a1, a2⟩ := P569.area_change hf h (c := c) (R := r) (M := |M|)
    (fun z => (le_abs_self _).trans ((hM z).trans (le_abs_self _))) (abs_nonneg _) hs
  have a3 : ENNReal.ofReal k * P569.areaOf h (Metric.closedBall c r) ≤ ENNReal.ofReal (η / 2) := by
    refine (mul_le_mul_right (h2 c hc) _).trans ?_
    rw [← ENNReal.ofReal_mul hk0.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  rw [hA.mass, hA'.mass] at a1 a2
  have b1 := a1.trans (add_le_add_right a3 _)
  have b2 := a2.trans (add_le_add_right a3 _)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at b1 b2
  have h3 := @h1 (Real.exp (2 * t')) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.log_exp, Real.log_exp, Real.dist_eq, ← mul_sub, abs_mul, abs_two] at h3
  linarith

/-- Finitely many terms carry two thirds of a finite sum. -/
theorem finite_part {ι : Type*} (a : ι → ℝ≥0∞) (h : ∑' i, a i ≠ ⊤) : ∃ F : Finset ι, ∑' i, a i ≤ 3/2 * ∑ i ∈ F, a i := by
  by_cases h0 : ∑' i, a i = 0
  · exact ⟨∅, by rw [h0]; exact zero_le⟩
  have h1 : (2/3 : ℝ≥0∞) * ∑' i, a i < ∑' i, a i := by
    have h2 : (2/3 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num
    calc _ < 1 * ∑' i, a i := ENNReal.mul_lt_mul_left h0 h h2
      _ = _ := one_mul _
  rw [ENNReal.tsum_eq_iSup_sum] at h1
  obtain ⟨F, hF⟩ := lt_iSup_iff.1 h1
  rw [← ENNReal.tsum_eq_iSup_sum] at hF
  refine ⟨F, ?_⟩
  have h3 : (3/2 : ℝ≥0∞) * (2/3) = 1 := by
    rw [show (3/2 : ℝ≥0∞) = ((3/2 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_div (by norm_num)]; norm_num,
      show (2/3 : ℝ≥0∞) = ((2/3 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_div (by norm_num)]; norm_num, ← ENNReal.coe_mul]
    norm_num
  calc ∑' i, a i = 3/2 * (2/3 * ∑' i, a i) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ _ := mul_le_mul_right hF.le _

theorem dens_tsum {b p c κ : ℝ} {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ) (x : Sample) :
    fieldDens b p c κ ℓ x = ∑' i : Occurrence (loopsOf x.2), if P705.Splits (occurrenceLoop i) then
      ENNReal.ofReal (value b p c κ (Real.exp x.1.2 * ℓ (x.1.1,occurrenceLoop i),x.1.2)) else 0 := by
  have h2 : Measurable fun L : ST3.Loop => ℓ (x.1.1,L) := hℓ.comp (measurable_const.prodMk measurable_id)
  have h3 : Measurable fun l : ℝ => weight b p c κ l x.1.2 := (measurable_weight b p c κ).comp (measurable_id.prodMk measurable_const)
  have h1 : Measurable fun L : ST3.Loop => if P705.Splits L then weight b p c κ (ℓ (x.1.1,L)) x.1.2 else 0 :=
    Measurable.ite P705.splits_measurable (h3.comp h2) measurable_const
  rw [fieldDens, loopSum, P1758.counting_int h1, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  split_ifs
  · exact value_eq _ _ _ _ _ _
  · exact mul_zero _

/-- **Stability of the density**, for one sample. -/
theorem dens_near {b p c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ) {x : Sample}
    (hx : Fine b p c κ ℓ x) {K : Set ℂ} (hK : IsCompact K) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : ℂ → ℝ) (z₀ : ℂ) (s' : State) (t' : ℝ), Continuous f → HasCompactSupport f → (∀ z, |f z| ≤ M) → z₀ ∈ K →
      (∀ z ∉ Metric.closedBall z₀ r, f z = 0) → Fine b p c κ ℓ ((s',t'),x.2) →
      realField s' t' = realField x.1.1 x.1.2 + regular ⊤ f → fieldDens b p c κ ℓ x ≤ 2 * fieldDens b p c κ ℓ ((s',t'),x.2) := by
  obtain ⟨⟨s, t⟩, J⟩ := x
  have hfin := hx.fin
  rw [dens_tsum hℓ] at hfin
  obtain ⟨F, hF⟩ := finite_part _ hfin
  -- one loop
  have key (i : Occurrence (loopsOf J)) : ∃ r : ℝ, 0 < r ∧ ∀ (f : ℂ → ℝ) (z₀ : ℂ) (s' : State) (t' : ℝ), Continuous f → HasCompactSupport f →
      (∀ z, |f z| ≤ M) → z₀ ∈ K → (∀ z ∉ Metric.closedBall z₀ r, f z = 0) → Fine b p c κ ℓ ((s',t'),J) →
      realField s' t' = realField s t + regular ⊤ f →
      value b p c κ (Real.exp t * ℓ (s,occurrenceLoop i),t) ≤ 4/3 * value b p c κ (Real.exp t' * ℓ (s',occurrenceLoop i),t') := by
    obtain ⟨h1, h2, h3, h4⟩ := hx.loops i
    change ℓ (s,_) = S09.intrinsicLength s _ at h3
    change 0 < S09.intrinsicLength s _ at h4
    obtain ⟨δ, hδ, h5⟩ := value_near (b := b) (p := p) hc hκ (mul_pos (Real.exp_pos t) h4) t
    obtain ⟨r1, hr1, h6⟩ := length_near h1 h2 t hK M hδ
    obtain ⟨r2, hr2, h7⟩ := height_near hx.area hK M hδ
    refine ⟨min r1 r2, lt_min hr1 hr2, fun f z₀ s' t' hf hfc hM hz hs hg he => ?_⟩
    have hs1 : ∀ z ∉ Metric.closedBall z₀ r1, f z = 0 := fun z hz => hs z fun h => hz (Metric.closedBall_subset_closedBall (min_le_left _ _) h)
    have hs2 : ∀ z ∉ Metric.closedBall z₀ r2, f z = 0 := fun z hz => hs z fun h => hz (Metric.closedBall_subset_closedBall (min_le_right _ _) h)
    obtain ⟨g1, g2, g3, g4⟩ := hg.loops i
    change ℓ (s',_) = S09.intrinsicLength s' _ at g3
    rw [h3, g3]
    refine h5 _ _ (h6 f z₀ s' t' hf hfc hM hz hs1 g2 he) (h7 f z₀ t' hf hM hz hs2 ?_)
    have := hg.area
    change P569.AreaRead (realField s' t') t' at this
    rw [he] at this
    exact this
  choose r hr h using key
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i ∈ F, ρ ≤ r i := by
    by_cases hne : F.Nonempty
    · exact ⟨F.inf' hne r, (Finset.lt_inf'_iff hne).2 fun i _ => hr i, fun i hi => Finset.inf'_le r hi⟩
    · exact ⟨1, one_pos, fun i hi => (hne ⟨i, hi⟩).elim⟩
  refine ⟨ρ, hρ, fun f z₀ s' t' hf hfc hM hz hs hg he => ?_⟩
  rw [dens_tsum hℓ, dens_tsum hℓ]
  refine hF.trans ?_
  have h43 : (3/2 : ℝ≥0∞) * ENNReal.ofReal (4/3) = 2 := by
    rw [show (3/2 : ℝ≥0∞) = ENNReal.ofReal (3/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine le_trans (mul_le_mul' (le_refl (3/2 : ℝ≥0∞)) ?_) (le_of_eq (by rw [← mul_assoc, h43]))
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal (4/3))) (ENNReal.sum_le_tsum F))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (h i f z₀ s' t' hf hfc hM hz
      (fun z hz' => hs z fun k => hz' (Metric.closedBall_subset_closedBall (hρr i hi) k)) hg he)
  · exact zero_le

end CriticalFK.P1872
