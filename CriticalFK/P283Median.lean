import CriticalFK.P283Circle
import CriticalFK.P285Bead

/-! P283: weak convergence of the length on the circle gives convergence of both lengths and of the median radius. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P283
open CriticalFK.S41
open CriticalFK.S04 (compactify stripBoundary finiteVersion cayley)

/-- The length in the units of S04 on the disk. -/
def disc (γ : ℝ) (h : HField) : Measure ℂ := (lenM γ h).map fun x => compactify (stripBoundary x)

theorem meas_bdm : Measurable fun x : ℝ => compactify (stripBoundary x) :=
  P98.measurable_compactify.comp P90.measurable_stripBoundary

theorem disc_set (γ : ℝ) (h : HField) {A : Set ℂ} (hA : MeasurableSet A) {T : Set ℝ}
    (e : ∀ x : ℝ, x ≠ 0 → (cayley x ∈ A ↔ x ∈ T)) : disc γ h A = lenM γ h T := by
  have key : ∀ T' : Set ℝ, lenM γ h T' = lenM γ h (T' ∩ {0}ᶜ) := fun T' => by
    refine le_antisymm ((measure_mono fun x hx => ?_).trans ((measure_union_le (T' ∩ {0}ᶜ) {0}).trans ?_)) (measure_mono inter_subset_left)
    · by_cases h0 : x = 0
      · exact Or.inr h0
      · exact Or.inl ⟨hx, h0⟩
    · rw [P285.lenM_zero, add_zero]
  rw [disc, Measure.map_apply meas_bdm hA, key, key T]
  congr 1
  ext x
  refine and_congr_left fun hx => ?_
  show compactify (stripBoundary x) ∈ A ↔ _
  rw [P98.compactify_boundary hx, e x hx]

theorem disc_univ (γ : ℝ) (h : HField) : disc γ h univ = lenM γ h univ := disc_set γ h MeasurableSet.univ fun _ _ => by simp

/-- Sets with a null frontier. -/
theorem tendsto_null {m : ℕ → Measure ℂ} {μ : Measure ℂ} (hm : ∀ n, m n univ < ⊤) (hμ : μ univ < ⊤) (h0 : 0 < μ univ)
    (H : Tendsto (fun n => finiteVersion (m n)) atTop (𝓝 (finiteVersion μ))) {A : Set ℂ} (hA : μ (frontier A) = 0) :
    Tendsto (fun n => m n A) atTop (𝓝 (μ A)) := by
  have hne : finiteVersion μ ≠ 0 := fun h => by
    have h1 := coe_fv hμ
    rw [h] at h1
    rw [← h1] at h0
    simp at h0
  have hf : (finiteVersion μ).normalize (frontier A) = 0 := by
    have h1 := (finiteVersion μ).self_eq_mass_mul_normalize (frontier A)
    have h2 : (finiteVersion μ) (frontier A) = 0 := by
      rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, coe_fv hμ]; exact hA
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left ((finiteVersion μ).mass_nonzero_iff.2 hne)
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (FiniteMeasure.tendsto_normalize_of_tendsto H hne) hf
  have h2 := (H.mass).mul h1
  simp only [← FiniteMeasure.self_eq_mass_mul_normalize] at h2
  have h3 := (ENNReal.continuous_coe.tendsto _).comp h2
  simp only [Function.comp_def, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, coe_fv hμ, fun n => coe_fv (hm n)] at h3
  exact h3

theorem cayley_real (x : ℝ) : cayley x = ⟨(x ^ 2 - 1) / (x ^ 2 + 1), -(2 * x) / (x ^ 2 + 1)⟩ := by
  have hd : (x : ℂ) + Complex.I ≠ 0 := P98.cayley_den (by simp)
  have hp : (x ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  rw [S04.cayley, div_eq_iff hd]
  apply Complex.ext
  · simp; field_simp; ring
  · simp; field_simp; ring

/-- The half of the circle which belongs to a bank. -/
def bow (s : Side) : Set ℂ := {w | 0 < s.sign * -w.im}
/-- The part of the disk with the points `|x| ≤ a`. -/
def cap (a : ℝ) : Set ℂ := {w | w.re ≤ (a ^ 2 - 1) / (a ^ 2 + 1)}

theorem bow_iff (s : Side) (x : ℝ) : cayley x ∈ bow s ↔ x ∈ s.ray := by
  have hp : (0 : ℝ) < x ^ 2 + 1 := by positivity
  rw [cayley_real]
  show 0 < s.sign * -(-(2 * x) / (x ^ 2 + 1)) ↔ 0 < s.sign * x
  rw [show s.sign * -(-(2 * x) / (x ^ 2 + 1)) = s.sign * x * (2 / (x ^ 2 + 1)) by ring]
  exact mul_pos_iff_of_pos_right (by positivity)

theorem cap_iff {a : ℝ} (ha : 0 < a) (x : ℝ) : cayley x ∈ cap a ↔ x ∈ Icc (-a) a := by
  have hp : (0 : ℝ) < x ^ 2 + 1 := by positivity
  have ha' : (0 : ℝ) < a ^ 2 + 1 := by positivity
  rw [cayley_real]
  show (x ^ 2 - 1) / (x ^ 2 + 1) ≤ (a ^ 2 - 1) / (a ^ 2 + 1) ↔ _
  rw [div_le_div_iff₀ hp ha', mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg x) ha.le, sq_abs]
  constructor <;> intro h <;> nlinarith

theorem meas_bow (s : Side) : MeasurableSet (bow s) :=
  (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im.neg)).measurableSet
theorem meas_cap (a : ℝ) : MeasurableSet (cap a) := (isClosed_le Complex.continuous_re continuous_const).measurableSet

section limit
variable {u : ℕ → ℝ} {h : ℕ → HField} {h₀ : HField}

theorem univ_tendsto (hg : ∀ n, P285.Good (u n) (h n)) (hg₀ : P285.Good 2 h₀)
    (H : Tendsto (fun n => finiteVersion (disc (u n) (h n))) atTop (𝓝 (finiteVersion (disc 2 h₀)))) {A : Set ℂ}
    (hA : disc 2 h₀ (frontier A) = 0) : Tendsto (fun n => disc (u n) (h n) A) atTop (𝓝 (disc 2 h₀ A)) := by
  have hfin : ∀ {γ : ℝ} {k : HField}, P285.Good γ k → 0 < disc γ k univ ∧ disc γ k univ < ⊤ := fun hk => by
    rw [disc_univ, P285.lenM_univ]
    exact ⟨(hk _).1.trans_le le_self_add, ENNReal.add_lt_top.2 ⟨(hk _).2, (hk _).2⟩⟩
  exact tendsto_null (fun n => (hfin (hg n)).2) (hfin hg₀).2 (hfin hg₀).1 H hA

theorem len_tendsto (hg : ∀ n, P285.Good (u n) (h n)) (hg₀ : P285.Good 2 h₀)
    (H : Tendsto (fun n => finiteVersion (disc (u n) (h n))) atTop (𝓝 (finiteVersion (disc 2 h₀)))) (s : Side) :
    Tendsto (fun n => len (u n) s (h n)) atTop (𝓝 (len 2 s h₀)) := by
  have hf : disc 2 h₀ (frontier (bow s)) = 0 := by
    refine measure_mono_null (frontier_lt_subset_eq continuous_const (continuous_const.mul Complex.continuous_im.neg)) ?_
    have hm : MeasurableSet {w : ℂ | 0 = s.sign * -w.im} :=
      (isClosed_eq continuous_const (continuous_const.mul Complex.continuous_im.neg)).measurableSet
    rw [disc_set 2 h₀ hm (T := ∅) fun x hx => ?_, measure_empty]
    have hp : (0 : ℝ) < x ^ 2 + 1 := by positivity
    have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    rw [cayley_real]
    show 0 = s.sign * -(-(2 * x) / (x ^ 2 + 1)) ↔ x ∈ (∅ : Set ℝ)
    refine iff_of_false (fun h' => ?_) (notMem_empty x)
    exact mul_ne_zero hs (by rw [neg_div, neg_neg]; exact div_ne_zero (mul_ne_zero two_ne_zero hx) hp.ne') h'.symm
  have h1 := univ_tendsto hg hg₀ H hf
  simp only [disc_set _ _ (meas_bow s) fun x _ => bow_iff s x] at h1
  exact h1

theorem icc_tendsto (hg : ∀ n, P285.Good (u n) (h n)) (hg₀ : P285.Good 2 h₀)
    (H : Tendsto (fun n => finiteVersion (disc (u n) (h n))) atTop (𝓝 (finiteVersion (disc 2 h₀))))
    (ha : ∀ x, lenM 2 h₀ {x} = 0) {a : ℝ} (h0 : 0 < a) :
    Tendsto (fun n => lenM (u n) (h n) (Icc (-a) a)) atTop (𝓝 (lenM 2 h₀ (Icc (-a) a))) := by
  have hf : disc 2 h₀ (frontier (cap a)) = 0 := by
    refine measure_mono_null (frontier_le_subset_eq Complex.continuous_re continuous_const) ?_
    have hm : MeasurableSet {w : ℂ | w.re = (a ^ 2 - 1) / (a ^ 2 + 1)} := (isClosed_eq Complex.continuous_re continuous_const).measurableSet
    rw [disc_set 2 h₀ hm (T := {a, -a}) fun x hx => ?_]
    · refine le_antisymm ((measure_union_le {a} {-a}).trans ?_) bot_le
      rw [ha, ha, add_zero]
    · have hp : (x ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      have hp' : (a ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      rw [cayley_real]
      show (x ^ 2 - 1) / (x ^ 2 + 1) = (a ^ 2 - 1) / (a ^ 2 + 1) ↔ x = a ∨ x = -a
      rw [div_eq_div_iff hp hp', ← sq_eq_sq_iff_eq_or_eq_neg]
      constructor <;> intro h <;> nlinarith
  have h1 := univ_tendsto hg hg₀ H hf
  simp only [disc_set _ _ (meas_cap a) fun x _ => cap_iff h0 x] at h1
  exact h1

/-- **The median radius converges.** -/
theorem med_tendsto (hg : ∀ n, P285.Good (u n) (h n)) (hg₀ : P285.Good 2 h₀)
    (H : Tendsto (fun n => finiteVersion (disc (u n) (h n))) atTop (𝓝 (finiteVersion (disc 2 h₀))))
    (ha : ∀ x, lenM 2 h₀ {x} = 0) (hs : ∀ a b : ℝ, 0 < a → a < b → 0 < lenM 2 h₀ (Ioo a b)) :
    Tendsto (fun n => medianRadius (u n) (h n)) atTop (𝓝 (medianRadius 2 h₀)) := by
  have hU : Tendsto (fun n => lenM (u n) (h n) univ) atTop (𝓝 (lenM 2 h₀ univ)) := by
    have := univ_tendsto hg hg₀ H (A := univ) (by rw [frontier_univ, measure_empty])
    simpa only [disc_univ] using this
  have hfin : lenM 2 h₀ univ < ⊤ := by
    rw [P285.lenM_univ]; exact ENNReal.add_lt_top.2 ⟨(hg₀ _).2, (hg₀ _).2⟩
  have h2 : ∀ {a : ℝ}, 0 < a → Tendsto (fun n => 2 * lenM (u n) (h n) (Icc (-a) a)) atTop (𝓝 (2 * lenM 2 h₀ (Icc (-a) a))) :=
    fun h0 => ENNReal.Tendsto.const_mul (icc_tendsto hg hg₀ H ha h0) (Or.inr (by simp))
  have bdd : ∀ (γ : ℝ) (k : HField), BddBelow {a | P285.Big γ k a} := fun γ k => ⟨0, fun a ha => ha.1.le⟩
  have ne : ∀ {γ : ℝ} {k : HField}, P285.Good γ k → {a | P285.Big γ k a}.Nonempty := fun {γ k} hk => by
    by_contra hn
    have h1 := P285.med_pos hk
    rw [medianRadius, show {a | 0 < a ∧ lenM γ k univ ≤ 2 * lenM γ k (Icc (-a) a)} = ∅ from not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty] at h1
    exact lt_irrefl _ h1
  refine tendsto_order.2 ⟨fun a hlt => ?_, fun b hlt => ?_⟩
  · obtain ⟨a', h3, h4⟩ := exists_between (max_lt hlt (P285.med_pos hg₀))
    have h0 : 0 < a' := (le_max_right _ _).trans_lt h3
    have h5 : ¬ P285.Big 2 h₀ a' := fun hb => absurd (csInf_le (bdd 2 h₀) hb) (not_le.2 h4)
    have h6 : 2 * lenM 2 h₀ (Icc (-a') a') < lenM 2 h₀ univ := not_le.1 fun h' => h5 ⟨h0, h'⟩
    filter_upwards [(h2 h0).eventually_lt hU h6] with n hn
    refine ((le_max_left _ _).trans_lt h3).trans_le (le_csInf (ne (hg n)) fun x hx => ?_)
    by_contra hc
    exact absurd (P285.Big.mono hx (not_le.1 hc).le).2 (not_le.2 hn)
  · obtain ⟨a', h3, h4⟩ := (csInf_lt_iff (bdd 2 h₀) (ne hg₀)).1 hlt
    obtain ⟨b', h5, h6⟩ := exists_between h4
    have h0 : 0 < a' := h3.1
    have h7 : lenM 2 h₀ univ < 2 * lenM 2 h₀ (Icc (-b') b') := by
      have hd : Disjoint (Icc (-a') a') (Ioo a' b') := Set.disjoint_left.2 fun x h h' => absurd h.2 (not_le.2 h'.1)
      have h8 : lenM 2 h₀ (Icc (-a') a') + lenM 2 h₀ (Ioo a' b') ≤ lenM 2 h₀ (Icc (-b') b') := by
        rw [← measure_union hd measurableSet_Ioo]
        refine measure_mono (union_subset (Icc_subset_Icc (neg_le_neg h5.le) h5.le) fun x hx => ⟨?_, hx.2.le⟩)
        linarith [hx.1]
      have h9 : lenM 2 h₀ (Icc (-a') a') < lenM 2 h₀ (Icc (-b') b') :=
        (ENNReal.lt_add_right ((measure_mono (subset_univ _)).trans_lt hfin).ne (hs a' b' h0 h5).ne').trans_le h8
      exact h3.2.trans_lt ((ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).2 h9)
    filter_upwards [hU.eventually_lt (h2 (h0.trans h5)) h7] with n hn
    exact (csInf_le (bdd _ _) (show P285.Big (u n) (h n) b' from ⟨h0.trans h5, hn.le⟩)).trans_lt h6

end limit
end CriticalFK.P283
