import CriticalFK.P53BoundaryWeyl
import CriticalFK.P62SelectorBasic
import CriticalFK.S04DefsLimits

/-! P129. A continuous function which is added to the field multiplies the boundary mass by at least the
exponential of its infimum, for all parameters up to two. At two only the case where the limit along the fixed
sequence exists has content; if it does not exist, the mass of the first field is zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P129
open CriticalFK.S04

variable {U : Window} {I : Set ℝ}

/-- The parameters of the fixed sequence. -/
def par (n : ℕ) : ℝ := S01.nearParameter (boundarySubsequence n)

theorem par_mem (n : ℕ) : par n ∈ Ioo (0 : ℝ) 2 := P62.nearParameter_mem _

theorem par_tendsto : Tendsto par atTop (𝓝 2) := by
  have h1 : StrictMono boundarySubsequence := by
    unfold boundarySubsequence
    split_ifs with h
    · exact h.choose_spec.1
    · exact strictMono_id
  exact (tendsto_nhds_of_tendsto_nhdsWithin P62.nearParameter_tendsto).comp h1.tendsto_atTop

theorem edge_cont {F : ℂ → ℝ} (hF : ContinuousOn F (points U ∪ onLine I)) :
    ContinuousOn (fun x : ℝ => F (x : ℂ)) I :=
  hF.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩

theorem aem_edge (hI : IsOpen I) {μ : Measure ℝ} (hμ : μ Iᶜ = 0) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    AEMeasurable f μ := by
  have he : μ.restrict I = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ)
  rw [← he]; exact hf.aemeasurable hI.measurableSet

theorem edgeLen_compl (γ : ℝ) (h : Fld U) : edgeLen γ I h Iᶜ = 0 := by
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.1
  · simp

theorem below_compl (γ : ℝ) (h : Fld U) : boundaryBelow γ I h Iᶜ = 0 := by
  rw [boundaryBelow, Measure.smul_apply, edgeLen_compl, smul_zero]

theorem below_fin {γ : ℝ} (hγ : γ < 2) (h : Fld U) {k : Set ℝ} (hk : IsCompact k) (hkI : k ⊆ I) :
    boundaryBelow γ I h k < ⊤ := by
  have h1 : (ENNReal.ofReal (gap γ))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hγ))
  refine ENNReal.mul_lt_top h1 ?_
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.2.1 k hk hkI
  · simp

theorem initial_compl (γ : ℝ) (h : Fld U) : boundaryInitial γ I h Iᶜ = 0 := by
  unfold boundaryInitial
  split_ifs
  · unfold boundaryCritical
    split_ifs with H
    · exact H.choose_spec.1
    · simp
  · exact below_compl γ h

/-- The limit along the sequence, for the field with a continuous function added. -/
theorem limit_add (hI : FlatEdge U I) {h : Fld U} {μ : Measure ℝ} (hg : ∀ n, MoT.Sk03.EdgeGood (par n) I h)
    (H : BoundarySequenceLimit I par h μ) {F : ℂ → ℝ} (hF : ContinuousOn F (points U ∪ onLine I)) :
    BoundarySequenceLimit I par (h + regular U F)
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (F (x : ℂ)))) := by
  have hc := edge_cont hF
  refine ⟨withDensity_absolutelyContinuous _ _ H.1, fun K hK hKI => ?_, fun f hf hfc hfI => ?_⟩
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKI)
    rw [withDensity_apply _ hK.measurableSet]
    refine (setLIntegral_mono' hK.measurableSet (g := fun _ => ENNReal.ofReal (Real.exp M)) fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hM x hx)))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKI)
  · have key : ∀ (ν : Measure ℝ) (_ : ν Iᶜ = 0) (c : ℝ),
        ∫ x, f x ∂ν.withDensity (fun x => ENNReal.ofReal (Real.exp (c * F (x : ℂ)))) =
          ∫ x, Real.exp (c * F (x : ℂ)) * f x ∂ν := by
      intro ν hν c
      have hm : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (c * F (x : ℂ)))) ν :=
        (aem_edge hI.1 hν (f := fun x => c * F (x : ℂ)) (continuousOn_const.mul hc)).exp.ennreal_ofReal
      simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
    have hconv := QuantumZipper.GoodSample.tendsto_integral_exp_mul hI.1
      (Eventually.of_forall fun n K hK hKI => below_fin (par_mem n).2 h hK hKI) H.2.2
      (v := fun n x => par n / 2 * F (x : ℂ)) (v0 := fun x => 1 * F (x : ℂ)) (continuousOn_const.mul hc)
      (Eventually.of_forall fun n => continuousOn_const.mul hc) ?_ hf hfc hfI
    · have e1 := key μ H.1 1
      simp only [one_mul] at e1 hconv
      rw [e1]
      refine hconv.congr fun n => ?_
      show _ = ∫ t, f t ∂boundaryBelow (par n) I (h + regular U F)
      rw [P53.boundaryBelow_add hI (hg n) hF, key _ (below_compl _ h)]
    · intro K hK hKI ε hε
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKI)
      have he : 0 < ε / (|M| + 1) := div_pos hε (by positivity)
      have ht : Tendsto (fun n => |par n / 2 - 1|) atTop (𝓝 0) := by
        have := ((par_tendsto.div_const 2).sub_const 1).abs
        simpa using this
      filter_upwards [(tendsto_order.1 ht).2 _ he] with n hn x hx
      have hx' : |F (x : ℂ)| ≤ |M| + 1 := by
        have := hM x hx
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self M]
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hx' (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < |M| + 1)).1 hn)

theorem critical_eq (hI : FlatEdge U I) {h : Fld U} {μ : Measure ℝ} (H : BoundarySequenceLimit I par h μ) :
    boundaryCritical U I h = μ := by
  have hex : ∃ μ, BoundarySequenceLimit I (fun n => S01.nearParameter (boundarySubsequence n)) h μ := ⟨μ, H⟩
  unfold boundaryCritical
  rw [dite_eq_left hex]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique hI.1 hex.choose_spec H

theorem density_ge {μ : Measure ℝ} (hμ : μ Iᶜ = 0) (hI : IsOpen I) {c a : ℝ} (ha : 0 ≤ a) {F : ℂ → ℝ} {J : Set ℝ}
    (hJ : MeasurableSet J) (hF : ∀ x ∈ J, x ∈ I → c ≤ F (x : ℂ)) :
    ENNReal.ofReal (Real.exp (a * c)) * μ J ≤
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (a * F (x : ℂ)))) J := by
  have hJI := hJ.inter hI.measurableSet
  have h1 : μ J ≤ μ (J ∩ I) := by
    calc μ J ≤ μ ((J ∩ I) ∪ Iᶜ) := measure_mono fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
      _ ≤ μ (J ∩ I) + μ Iᶜ := measure_union_le _ _
      _ = _ := by rw [hμ, add_zero]
  refine (mul_le_mul_right h1 _).trans (le_trans ?_ (measure_mono (inter_subset_left (t := I))))
  rw [withDensity_apply _ hJI, ← setLIntegral_const]
  exact setLIntegral_mono' hJI fun x hx => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hF x hx.1 hx.2) ha))

/-- **Lower bound for the boundary mass** after a continuous function has been added. -/
theorem initial_ge {γ : ℝ} (hγ : γ ∈ Ioc 0 2) (hI : FlatEdge U I) {P : Measure (Fld U)} (hP : LocGFFEdge U I P) :
    ∀ᵐ h ∂P, ∀ F : ℂ → ℝ, ContinuousOn F (points U ∪ onLine I) → ∀ (c : ℝ) (J : Set ℝ), MeasurableSet J →
      (∀ x ∈ J, x ∈ I → c ≤ F (x : ℂ)) →
      ENNReal.ofReal (Real.exp (γ / 2 * c)) * boundaryInitial γ I h J ≤ boundaryInitial γ I (h + regular U F) J := by
  by_cases h2 : γ = 2
  · subst h2
    filter_upwards [ae_all_iff.2 fun n => MoT.S03A9A.edge_good (par_mem n) hI hP] with h hg F hF c J hJ hc
    have e : ∀ g : Fld U, boundaryInitial 2 I g = boundaryCritical U I g := fun g => ite_eq_left rfl
    rw [e, e]
    by_cases H : ∃ μ, BoundarySequenceLimit I par h μ
    · obtain ⟨μ, hμ⟩ := H
      rw [critical_eq hI hμ, critical_eq hI (limit_add hI hg hμ hF)]
      have := density_ge hμ.1 hI.1 (a := 1) (c := c) zero_le_one hJ hc
      simpa using this
    · have : boundaryCritical U I h = 0 := by
        unfold boundaryCritical; exact dite_eq_right H
      rw [this]; simp
  · filter_upwards [MoT.S03A9A.edge_good ⟨hγ.1, lt_of_le_of_ne hγ.2 h2⟩ hI hP] with h hg F hF c J hJ hc
    have e : ∀ g : Fld U, boundaryInitial γ I g = boundaryBelow γ I g := fun g => ite_eq_right h2
    rw [e, e, P53.boundaryBelow_add hI hg hF]
    exact density_ge (below_compl γ h) hI.1 (by linarith [hγ.1]) hJ hc

end CriticalFK.P129
