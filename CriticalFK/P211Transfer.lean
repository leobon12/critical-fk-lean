import CriticalFK.P211Good

/-! P211: transfer of almost sure properties to the random windows of the past. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

theorem meas_mem_pt (z : ℂ) : MeasurableSet {V : Window | z ∈ points V} := by
  have := MoT.S05M2.meas_sub (isCompact_singleton (x := z))
  simpa only [singleton_subset_iff] using this

theorem meas_good : MeasurableSet {x : (Window × Layer) × ℝ × ℝ × ℝ | Good x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2} := by
  have hV : Measurable fun x : (Window × Layer) × ℝ × ℝ × ℝ => x.1.1 := measurable_fst.comp measurable_fst
  have hA : Measurable fun x : (Window × Layer) × ℝ × ℝ × ℝ => x.1.2 := measurable_snd.comp measurable_fst
  have hci : ∀ i, MeasurableSet {x : (Window × Layer) × ℝ × ℝ × ℝ | CellIndex x.1.1 x.1.2 i} := fun i =>
    measurable_fst (P202.measurableSet_cellIndex i)
  have e : {x : (Window × Layer) × ℝ × ℝ × ℝ | Good x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2} =
      (⋂ i : ℕ, {x | CellIndex x.1.1 x.1.2 i → x.1.2.label i = x.2.1 - x.2.2.1 ∨ x.1.2.label i = x.2.1 + x.2.2.2}) ∩
      (⋂ q : ℚ × ℚ, ⋂ r : ℚ, {x | 0 < r → ¬ (closedBall (MoT.S05M2.rpt q) (r : ℝ) ∩ x.1.2.trace).Nonempty →
        closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points x.1.1 ∨ ∀ n, rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
        rationalPoint n ∉ points x.1.1}) ∩
      (⋂ q : ℚ × ℚ, ⋂ r : ℚ, {x | 0 < r → (x.1.2.trace ∩ ball (MoT.S05M2.rpt q) (r : ℝ)).Nonempty →
        ∃ n, rationalPoint n ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧ rationalPoint n ∈ points x.1.1}) ∩
      (⋂ i : ℕ, {x | CellIndex x.1.1 x.1.2 i → MoT.S05M2.Disky (cell x.1.1 x.1.2 i) (rationalPoint i)}) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨h.lab, h.bdry⟩, h.sub⟩, h.disky⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine (((MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_)).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_)).inter (MeasurableSet.iInter fun i => ?_)
  · have hl : Measurable fun x : (Window × Layer) × ℝ × ℝ × ℝ => x.1.2.label i :=
      (P202.measurable_label_apply i).comp hA
    refine (hci i).imp ((measurableSet_eq_fun hl ?_).union (measurableSet_eq_fun hl ?_)) <;> fun_prop
  · refine (MeasurableSet.const _).imp (MeasurableSet.imp (hA (P202.measurable_layer_hit_closedBall _ _)).compl ?_)
    refine (hV (MoT.S05M2.meas_sub (isCompact_closedBall _ _))).union ?_
    have e2 : {x : (Window × Layer) × ℝ × ℝ × ℝ | ∀ n, rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
        rationalPoint n ∉ points x.1.1} = ⋂ n, {x | rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
        rationalPoint n ∉ points x.1.1} := by ext; simp
    show MeasurableSet {x : (Window × Layer) × ℝ × ℝ × ℝ | ∀ n, _}
    rw [e2]
    exact MeasurableSet.iInter fun n => (MeasurableSet.const _).imp (hV (meas_mem_pt _)).compl
  · refine (MeasurableSet.const _).imp (MeasurableSet.imp (hA (P202.measurable_layer_hit isOpen_ball)) ?_)
    have e2 : {x : (Window × Layer) × ℝ × ℝ × ℝ | ∃ n, rationalPoint n ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧
        rationalPoint n ∈ points x.1.1} = ⋃ n, {x | rationalPoint n ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧
        rationalPoint n ∈ points x.1.1} := by ext; simp
    show MeasurableSet {x : (Window × Layer) × ℝ × ℝ × ℝ | ∃ n, _}
    rw [e2]
    exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (hV (meas_mem_pt _))
  · refine (hci i).imp ?_
    have hc : Measurable fun x : (Window × Layer) × ℝ × ℝ × ℝ => cell x.1.1 x.1.2 i := meas_cell hV hA i
    have h2 : Measurable fun x : (Window × Layer) × ℝ × ℝ × ℝ => (cell x.1.1 x.1.2 i, rationalPoint i) :=
      hc.prodMk measurable_const
    exact h2 MoT.S05M2.measurableSet_disky

variable {U : Window} {ι Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {alive : ι → Set Ω} {D : ι → Ω → Window} {μ : ι → Ω → ℝ} {X : Ω → Fld U}

/-- **Transfer.** A measurable property which holds almost surely in every fixed free window of the class
`𝒱` holds at all windows of the past. -/
theorem transfer [Countable ι] [StandardBorelSpace Ω] [IsProbabilityMeasure P] (hX : Measurable X)
    (hU : ZBAdmissible U) (H : Past U 𝒢 alive D μ) (hF : FreshId P 𝒢 X alive D μ) {𝒱 : Window → Prop}
    (h𝒱 : ∀ᵐ ω ∂P, ∀ i, ω ∈ alive i → 𝒱 (D i ω)) {Γ : Set (Window × ℝ × Fld U)} (hΓ : MeasurableSet Γ)
    (h : ∀ V, V ≤ U → 𝒱 V → ∀ c : ℝ, ∀ ν : Measure (Fld U), IsProbabilityMeasure ν →
      ν.map (restrictField V) = gffLaw V (fun _ => c) → ∀ᵐ T ∂ν, (V, c, T) ∈ Γ) :
    ∀ᵐ ω ∂P, ∀ i, ω ∈ alive i → (D i ω, μ i ω, X ω) ∈ Γ := by
  refine ae_all_iff.2 fun i => ?_
  have hD : Measurable (D i) := fun B hB => H.le _ (H.mD i hB)
  have hμ : Measurable (μ i) := fun B hB => H.le _ (H.mμ i hB)
  have hm : MeasurableSet {ω | ω ∈ alive i → (D i ω, μ i ω, X ω) ∈ Γ} :=
    (H.le _ (H.malive i)).imp (hD.prodMk (hμ.prodMk hX) hΓ)
  refine Lib.CondKernelAe.ae_of_ae_ae_condExpKernel (m := 𝒢) (P := P) hm.compl.nullMeasurableSet ?_
  filter_upwards [frozen (P := P) H, fresh_kernel hU hX H hF, h𝒱] with ω₀ h1 h2 h3
  by_cases hal : ω₀ ∈ alive i
  · have h4 := h2 1 (fun _ => i) (fun x y _ => Subsingleton.elim x y) fun _ => hal
    have hd : Disj fun _ : Fin 1 => D i ω₀ := fun x y hxy => absurd (Subsingleton.elim x y) hxy
    have hle : (un fun _ : Fin 1 => D i ω₀) ≤ U := iSup_le fun _ => H.sub _ _
    have h5 := (parts hd hU hle (fun _ => μ i ω₀) h4).1 0
    have hKp : IsProbabilityMeasure ((condExpKernel P 𝒢 ω₀).map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have h6 := ae_of_ae_map hX.aemeasurable (h (D i ω₀) (H.sub _ _) (h3 i hal) (μ i ω₀) _ hKp h5)
    filter_upwards [h1, h6] with ω h7 h8 _
    rw [(h7 i).2.1, (h7 i).2.2]
    exact h8
  · filter_upwards [h1] with ω h7 h8
    exact absurd ((h7 i).1.1 h8) hal

/-- The layer of a window inside `U`, read from the field of `U`; empty for other windows. -/
def lay (U : Window) (α β : ℝ) (x : Window × ℝ × Fld U) : Layer :=
  if x.1 ≤ U then twoValued x.1 x.2.1 α β (restrictField x.1 x.2.2) else emptyLayer

theorem meas_lay (hs : TwoValuedFamilySpec twoValuedFamily) (U : Window) (α β : ℝ) : Measurable (lay U α β) := by
  have h := hs.2 U
  have h1 : Measurable fun x : Window × ℝ × Fld U => (x.1, x.2.1, α, β, x.2.2) := by fun_prop
  exact h.comp h1

theorem lay_of_le {U V : Window} (hV : V ≤ U) (α β c : ℝ) (T : Fld U) :
    lay U α β (V, c, T) = twoValued V c α β (restrictField V T) := ite_eq_left hV

/-- **Goodness at all windows of the past.** -/
theorem good_nodes (hs : TwoValuedFamilySpec twoValuedFamily) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : 2 * heightGap ≤ α + β) [Countable ι] [StandardBorelSpace Ω] [IsProbabilityMeasure P] (hX : Measurable X)
    (hU : ZBAdmissible U) (H : Past U 𝒢 alive D μ) (hF : FreshId P 𝒢 X alive D μ)
    (h𝒱 : ∀ᵐ ω ∂P, ∀ i, ω ∈ alive i → DW (D i ω)) :
    ∀ᵐ ω ∂P, ∀ i, ω ∈ alive i →
      Good (D i ω) (twoValued (D i ω) (μ i ω) α β (restrictField (D i ω) (X ω))) (μ i ω) α β := by
  have hm : MeasurableSet {x : Window × ℝ × Fld U | Good x.1 (lay U α β x) x.2.1 α β} := by
    have h1 : Measurable fun x : Window × ℝ × Fld U => ((x.1, lay U α β x), x.2.1, α, β) :=
      (measurable_fst.prodMk (meas_lay hs U α β)).prodMk (by fun_prop)
    exact h1 meas_good
  have h := transfer hX hU H hF h𝒱 hm fun V hV hVD c ν _ hν => by
    have h1 := good_of_map hVD (hs.1 V hVD.1 c α β hα hβ hαβ)
    rw [← hν] at h1
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField hV).aemeasurable h1] with T hT
    show Good V (lay U α β (V, c, T)) c α β
    rw [lay_of_le hV]; exact hT
  filter_upwards [h] with ω h i hi
  have h1 := h i hi
  change Good (D i ω) (lay U α β (D i ω, μ i ω, X ω)) (μ i ω) α β at h1
  rwa [lay_of_le (H.sub _ _)] at h1

end CriticalFK.P211
