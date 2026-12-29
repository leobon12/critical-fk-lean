import CriticalFK.S41StatementsBeads
import CriticalFK.P99Critical
import CriticalFK.P129Mass
import CriticalFK.P223Critical
import CriticalFK.P149BoundaryLaw
import MoT.S04C1H
import MoT.S04C3B

/-! P280, 1: the lengths of a bead for all `√3 < γ ≤ 2` at once: Borel functions of the field, the rule for constants, and
the length of a bank as an integral over the lateral field weighted by the radial path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P280
open CriticalFK.S41

theorem near_pos {γ : ℝ} (h : Near γ) : 0 < γ := (Real.sqrt_nonneg _).trans_lt h.1

theorem near_sub {γ : ℝ} (h : Near γ) : S04.Subcritical γ ∨ γ = 2 := by
  rcases h.2.lt_or_eq with h2 | h2
  · exact Or.inl ⟨(Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans h.1, h2⟩
  · exact Or.inr h2

theorem near_sq {γ : ℝ} (h : Near γ) : 3 < γ ^ 2 ∧ γ ^ 2 ≤ 4 := by
  refine ⟨(Real.sqrt_lt' (near_pos h)).1 h.1, ?_⟩
  have := near_pos h
  nlinarith [h.2]

theorem scale_pos {γ : ℝ} (h : Near γ) : 0 < S04.boundaryScale γ :=
  P99.scale_pos P149.untilted_limit P149.vanishing_tilt (near_sub h)

/-! ## Lengths as functions of the field -/

theorem measurable_lenM (γ : ℝ) : Measurable (lenM γ) := by
  by_cases h : γ = 2
  · subst h; exact P99.measurable_halfLength_two
  · have e : lenM γ = fun h => ENNReal.ofReal (S04.boundaryScale γ) • S04.boundaryBelow γ {0}ᶜ h := by
      funext k; unfold lenM S04.halfLength S04.boundaryInitial; rw [ite_eq_right h]
    rw [e]
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hB).comp (P53.measurable_boundaryBelow γ S08L.flat_zero)).const_mul _

theorem measurableSet_ray (s : Side) : MeasurableSet s.ray := (S04C1.ray_open s).measurableSet

theorem measurable_len (γ : ℝ) (s : Side) : Measurable (len γ s) :=
  (Measure.measurable_coe (measurableSet_ray s)).comp (measurable_lenM γ)

theorem measurable_sideLens (γ : ℝ) : Measurable (sideLens γ) :=
  (measurable_len γ .left).ennreal_toReal.prodMk (measurable_len γ .right).ennreal_toReal

theorem lenM_shift (γ : ℝ) (h : HField) (c : ℝ) : lenM γ (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • lenM γ h := by
  unfold lenM S04.halfLength S04.boundaryInitial
  split_ifs with e
  · subst e
    rw [P99.critical_shift, smul_comm]; norm_num
  · rw [P99.below_shift, smul_comm]

theorem len_shift (γ : ℝ) (s : Side) (h : HField) (c : ℝ) :
    len γ s (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) * len γ s h := by
  unfold len; rw [lenM_shift]; rfl

theorem shift_shift (h : HField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := S04C3.shift_shift h a b
theorem shift_zero (h : HField) : shift h 0 = h := by
  have h1 := P99.shift_back h 0
  rw [shift_shift] at h1
  simpa using h1

theorem measurable_shift₂ : Measurable fun p : HField × ℝ => shift p.1 p.2 := S04C3.meas_shift measurable_fst measurable_snd
theorem measurable_shift (c : ℝ) : Measurable fun h : HField => shift h c := S04C3.meas_shift measurable_id measurable_const

theorem lenM_zero (γ : ℝ) (h : HField) : lenM γ h {0} = 0 := by
  have h1 := P129.initial_compl (I := {0}ᶜ) γ h
  rw [compl_compl] at h1
  unfold lenM S04.halfLength
  rw [Measure.smul_apply, h1, smul_zero]

theorem lenM_univ (γ : ℝ) (h : HField) : lenM γ h univ = len γ .left h + len γ .right h := by
  have hd : Disjoint Side.left.ray Side.right.ray := Set.disjoint_left.2 fun x h1 h2 => by
    simp only [Side.ray, Side.sign, mem_ofPred_eq] at h1 h2; linarith
  unfold len
  rw [← measure_union hd (measurableSet_ray _)]
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  calc lenM γ h univ ≤ lenM γ h ((Side.left.ray ∪ Side.right.ray) ∪ {0}) := measure_mono fun x _ => by
        rcases lt_trichotomy x 0 with h0 | h0 | h0
        · exact Or.inl (Or.inl (by simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith))
        · exact Or.inr h0
        · exact Or.inl (Or.inr (by simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith))
    _ ≤ _ := (measure_union_le _ _).trans (by rw [lenM_zero, add_zero])

/-! ## The lateral field -/

/-- The law of the lateral field. -/
abbrev lat : Measure HField := gaussField hWin latH

/-- Length of the lateral field. -/
def nu (γ : ℝ) (Y : HField) : Measure ℝ := lenM γ (latField γ Y)

/-- Where the functions which are added are continuous. -/
abbrev Dom : Set ℂ := points hWin ∪ onLine {0}ᶜ

/-- What almost every lateral field satisfies. -/
structure Rule (γ : ℝ) (Y : HField) : Prop where
  add : ∀ F : ℂ → ℝ, ContinuousOn F Dom → lenM γ (latField γ Y + regular hWin F) =
    (nu γ Y).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * F (x : ℂ)))
  pos : ∀ s : Side, 0 < nu γ Y s.ray

theorem ray_nonempty (s : Side) : s.ray.Nonempty := by
  cases s
  · exact ⟨-1, by show 0 < Side.sign _ * _; norm_num [Side.sign]⟩
  · exact ⟨1, by show 0 < Side.sign _ * _; norm_num [Side.sign]⟩

theorem lat_prob (γ : ℝ) : IsProbabilityMeasure (lat.map (latField γ)) :=
  (Measure.isProbabilityMeasure_map_iff (S04C1.aem_lat γ)).2 inferInstance

theorem scale_lt {γ : ℝ} (h : Near γ) : ENNReal.ofReal (S04.boundaryScale γ) ≠ 0 := (ENNReal.ofReal_pos.2 (scale_pos h)).ne'

/-- **The rule**, for all parameters. -/
theorem rule_ae {γ : ℝ} (hγ : Near γ) : ∀ᵐ Y ∂lat, Rule γ Y := by
  have hs := scale_lt hγ
  have hm := S04C1.aem_lat γ
  obtain ⟨-, h2⟩ := S04C1.lat_class γ
  rcases hγ.2.lt_or_eq with hlt | rfl
  · have hmem : γ ∈ Ioo (0 : ℝ) 2 := ⟨near_pos hγ, hlt⟩
    have e : ∀ h, lenM γ h = ENNReal.ofReal (S04.boundaryScale γ) • S04.boundaryBelow γ {0}ᶜ h := fun k => by
      unfold lenM S04.halfLength S04.boundaryInitial; rw [ite_eq_right hlt.ne]
    filter_upwards [ae_of_ae_map hm (S03A9A.edge_good hmem S08L.flat_zero h2), S04C1.base_ae hmem] with Y h3 h4
    refine ⟨fun F hF => ?_, fun s => ?_⟩
    · rw [nu, e, e, P53.boundaryBelow_add S08L.flat_zero h3 hF, withDensity_smul_measure]
    · rw [nu, e, Measure.smul_apply, S04.boundaryBelow, Measure.smul_apply, ← S04C1.qLen_eq]
      exact ENNReal.mul_pos hs (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (h4.edge_pos s).ne').ne'
  · have e : ∀ h, lenM 2 h = ENNReal.ofReal (S04.boundaryScale 2) • S04.boundaryCritical hWin {0}ᶜ h := fun k => by
      unfold lenM S04.halfLength S04.boundaryInitial; rw [ite_eq_left rfl]
    have hP := lat_prob 2
    filter_upwards [ae_of_ae_map hm (P223.crit_ae P149.local_chaos S08L.flat_zero ⟨1, by simp⟩ hP h2),
      ae_of_ae_map hm ((P149.local_chaos.1 hWin {0}ᶜ S08L.flat_zero).2 _ hP h2)] with Y h3 h4
    refine ⟨fun F hF => ?_, fun s => ?_⟩
    · rw [nu, e, e, P129.critical_eq S08L.flat_zero (P129.limit_add S08L.flat_zero h3.edge h3.spec hF), withDensity_smul_measure]
      norm_num
    · rw [nu, e, Measure.smul_apply]
      exact ENNReal.mul_pos hs (h4.2 _ (S04C1.ray_open s) (ray_nonempty s) (S04C1.ray_ne s)).ne'

/-- What almost every sample satisfies. -/
theorem sample_ae {γ : ℝ} (hγ : Near γ) : ∀ᵐ ω ∂noise, S06O2.GoodTwo ω.1 ∧ Rule γ ω.2 :=
  (SRO3.ae_good_sample latH).and (Measure.quasiMeasurePreserving_snd.ae (rule_ae hγ))

/-- Length of the bank `s` for the maximum 0. -/
def size (γ c : ℝ) (s : Side) (ω : Noise) : ℝ≥0∞ := ∫⁻ x in s.ray, S04C1.wt c (γ / 2) ω.1 x ∂nu γ ω.2

theorem len_bead {γ : ℝ} (c m : ℝ) (s : Side) {ω : Noise} (h : S06O2.GoodTwo ω.1 ∧ Rule γ ω.2) :
    len γ s (beadOf γ c 2 (ω, m)) = ENNReal.ofReal (Real.exp (γ / 2 * m)) * size γ c s ω := by
  obtain ⟨b, Y⟩ := ω
  unfold len size
  rw [S04C1.bead_eq c h.1, h.2.add _ (S04C1.u_cont c m h.1), withDensity_apply _ (measurableSet_ray s),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [S04C1.ofReal_split, S04C1.wt, Complex.norm_real]

theorem len_shape {γ W : ℝ} (s : Side) {ω : Noise} (h : S06O2.GoodTwo ω.1 ∧ Rule γ ω.2) :
    len γ s (beadShape γ W ω) = size γ (wedgeDrift γ W) s ω := by
  unfold beadShape
  rw [len_bead _ _ _ h, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

theorem bead_shift {γ W : ℝ} {ω : Noise} (h : S06O2.GoodTwo ω.1) (m : ℝ) :
    beadOf γ (wedgeDrift γ W) 2 (ω, m) = shift (beadShape γ W ω) m := by
  have h1 := S04C3.bead_shift (γ := γ) (v := 2) (by norm_num) (c := wedgeDrift γ W) h 0 m
  rw [zero_add] at h1
  exact h1.symm

theorem size_pos {γ : ℝ} (c : ℝ) (s : Side) {ω : Noise} (h : Rule γ ω.2) : 0 < size γ c s ω :=
  S04C1.wt_pos c (γ / 2) measurable_norm fun h0 => (h.pos s).ne' (Measure.restrict_eq_zero.1 h0)

theorem aem_shape (γ W : ℝ) : AEMeasurable (beadShape γ W) noise := S04C1.aem_zero γ _

end CriticalFK.P280
