import CriticalFK.P210Nodes
import CriticalFK.P210Pull
import IGBlueprint.Lib.N5_3FinSplit
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N80_5FinGrfHul

/-! P210 (Lemma 6.5): the mean at depth `n`, and the characteristic function of a field whose
readings in the pieces of depth `n` are independent with the laws of their types. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF)

/-- The mean at depth `n`. -/
def mn (z : Cvs) (n : ℕ) (w : ℂ) : ℝ :=
  if h : ∃ i v, ok z n i ∧ v ∈ H ∧ localCoord (cht z n i) v = w then (ty n h.choose).mean h.choose_spec.choose else 0

variable {z : Cvs} {n : ℕ}

theorem mn_at (h : Fine z n) {i : Idx n} (hi : ok z n i) {v : ℂ} (hv : v ∈ H) : mn z n (localCoord (cht z n i) v) = (ty n i).mean v := by
  have hx : ∃ j u, ok z n j ∧ u ∈ H ∧ localCoord (cht z n j) u = localCoord (cht z n i) v := ⟨i, v, hi, hv, rfl⟩
  unfold mn
  rw [dite_eq_left hx]
  obtain ⟨h1, h2, h3⟩ := hx.choose_spec.choose_spec
  have e : hx.choose = i := by
    by_contra hne
    exact disjoint_left.1 (pc_disjoint h h1 hi hne) ⟨_, h2, h3⟩ ⟨v, hv, rfl⟩
  have e2 : hx.choose_spec.choose = v := by
    refine (cht_ok h hi).coord_inj h2 hv (Eq.trans ?_ h3)
    exact congrArg (fun j => localCoord (cht z n j) hx.choose_spec.choose) e.symm
  rw [e2, e]

theorem mn_off {w : ℂ} (hw : w ∉ out z n) : mn z n w = 0 := by
  unfold mn
  rw [dite_eq_right]
  rintro ⟨i, v, h1, h2, h3⟩
  exact hw (mem_iUnion₂.2 ⟨i, h1, v, h2, h3⟩)

theorem abs_mn_le (z : Cvs) (n : ℕ) (w : ℂ) : |mn z n w| ≤ lam 4 := by
  unfold mn
  split_ifs with h
  · exact (ty n _).abs_mean_le h.choose_spec.choose_spec.2.1
  · rw [abs_zero]; exact Ty.lam_pos.le

theorem mn_cont (h : Fine z n) : ContinuousOn (mn z n) (out z n) := by
  intro w hw
  obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hw
  have hF := cht_ok h hi
  refine ContinuousAt.continuousWithinAt ?_
  have hd : HasStrictDerivAt (localCoord (cht z n i)) (deriv (localCoord (cht z n i)) v) v :=
    (hF.hol.analyticAt (hWin.isOpen.mem_nhds hv)).hasStrictDerivAt
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hF.hol hF.coord_inj hv
  show Tendsto _ _ _
  rw [← hd.map_nhds_eq hne, tendsto_map'_iff, mn_at h hi hv]
  have h1 := ((ty n i).mean_cont.continuousAt (hWin.isOpen.mem_nhds hv)).tendsto
  refine h1.congr' ?_
  filter_upwards [hWin.isOpen.mem_nhds hv] with u hu
  exact (mn_at h hi hu).symm

theorem mn_meas (h : Fine z n) : AEStronglyMeasurable (mn z n) volume := by
  have h1 := (mn_cont h).aestronglyMeasurable (μ := volume) (isOpen_out h).measurableSet
  have h2 := (aestronglyMeasurable_indicator_iff (isOpen_out h).measurableSet).2 h1
  refine h2.congr (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ out z n
  · exact indicator_of_mem hw _
  · rw [indicator_of_notMem hw, mn_off hw]

theorem mn_loc (h : Fine z n) (S : Set ℂ) : LocallyIntegrableOn (mn z n) S :=
  ((locallyIntegrable_const (lam 4)).mono (mn_meas h) (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Ty.lam_pos]; exact abs_mn_le z n w)).locallyIntegrableOn S

/-- The part covered at depth `n`, as a window. -/
def outW (z : Cvs) (n : ℕ) : Window := win (out z n)

theorem coe_outW (h : Fine z n) : (outW z n : Set ℂ) = out z n := (isOpen_out h).interior_eq

theorem ev_meas (φ : HTest) : Measurable fun T : HField => Complex.exp (Complex.I * (T φ : ℂ)) :=
  Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp (N25_2.measurable_eval φ)).const_mul _)

theorem out_diff (h : Fine z n) {i : Idx n} (hi : ok z n i) : IsOpen (out z n \ pc z n i) := by
  have : out z n \ pc z n i = ⋃ j, ⋃ (_ : ok z n j ∧ j ≠ i), pc z n j := by
    ext w
    constructor
    · rintro ⟨hw, hn⟩
      obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hw
      exact mem_iUnion₂.2 ⟨j, ⟨hj, fun e => hn (e ▸ hwj)⟩, hwj⟩
    · intro hw
      obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hw
      exact ⟨mem_iUnion₂.2 ⟨j, hj.1, hwj⟩, fun hh => disjoint_left.1 (pc_disjoint h hj.1 hi hj.2) hwj hh⟩
  rw [this]; exact isOpen_iUnion fun j => isOpen_iUnion fun hj => (cht_ok h hj.1).isOpen_reg

theorem pc_out {i : Idx n} (hi : ok z n i) : pc z n i ⊆ out z n := fun _ hw => mem_iUnion₂.2 ⟨i, hi, hw⟩

/-- One piece. -/
theorem piece_char (h : Fine z n) {i : Idx n} (hi : ok z n i) {ψ : HTest} (hs : tsupport ψ ⊆ pc z n i) :
    ∃ χ : HTest, (∀ T : HField, pul (cht z n i) T χ = T ψ) ∧
      ∫ T, Complex.exp (Complex.I * (T χ : ℂ)) ∂(ty n i).law = gCF (outW z n) (mn z n) ψ := by
  obtain ⟨χ, c1, c2, c3, -⟩ := pul_back (cht_ok h hi) hs
  refine ⟨χ, c1, ?_⟩
  have g1 : ∫ w, mn z n w * ψ w = ∫ v, (ty n i).mean v * χ v := by
    rw [c2]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ H
    · show mn z n _ * _ = _; rw [mn_at h hi hv]
    · have : χ v = 0 := image_eq_zero_of_notMem_tsupport fun hh => hv (χ.tsupport_subset hh)
      simp [this]
  have off : ∀ w ∉ pc z n i, ψ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport fun hh => hw (hs hh)
  have g2 : greenCov (out z n) ψ ψ = greenCov H χ χ := by
    rw [N80_5FinGrf.green_clopen (cht_ok h hi).isOpen_reg (pc_out hi) (out_diff h hi) off off]
    exact c3 H Subset.rfl hWin.isOpen
  have g3 : QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) χ χ = QuantumZipper.zeroGFFTestCov (outW z n : Set ℂ) ψ ψ := by
    rw [coe_outW h]; exact g2.symm
  have g4 := N37_3.integral_exp_gffLaw (ty n i).mean_loc χ
  rw [← g1, g3] at g4
  exact g4

/-- The product over pieces. -/
theorem prod_char (n : ℕ) (S : Finset (Idx n)) (χ : Idx n → HTest) :
    ∫ g, ∏ i ∈ S, Complex.exp (Complex.I * (g i (χ i) : ℂ)) ∂lev n = ∏ i ∈ S, ∫ T, Complex.exp (Complex.I * (T (χ i) : ℂ)) ∂(ty n i).law := by
  have hi0 : iIndepFun (fun (i : Idx n) (g : Idx n → HField) => g i) (lev n) :=
    iIndepFun_infinitePi (P := fun i => (ty n i).law) (X := fun _ => id) fun _ => measurable_id
  have hi1 : iIndepFun (fun (i : S) (g : Idx n → HField) => g i.1) (lev n) := hi0.precomp (g := fun i : S => i.1) Subtype.val_injective
  have e2 := hi1.integral_fun_prod_comp (f := fun (i : S) (T : HField) => Complex.exp (Complex.I * (T (χ i.1) : ℂ)))
    (fun i => (measurable_pi_apply _).aemeasurable) fun i => (ev_meas _).aestronglyMeasurable
  have e3 : ∀ i : Idx n, ∫ g : Idx n → HField, Complex.exp (Complex.I * (g i (χ i) : ℂ)) ∂lev n = ∫ T, Complex.exp (Complex.I * (T (χ i) : ℂ)) ∂(ty n i).law := fun i => by
    have h1 : (lev n).map (fun g => g i) = (ty n i).law := Measure.infinitePi_map_eval (fun i => (ty n i).law) i
    rw [← h1]
    exact (integral_map (φ := fun g : Idx n → HField => g i) (measurable_pi_apply i).aemeasurable (ev_meas (χ i)).aestronglyMeasurable).symm
  rw [← Finset.prod_coe_sort S fun i => ∫ T, Complex.exp (Complex.I * (T (χ i) : ℂ)) ∂(ty n i).law]
  refine Eq.trans ?_ (e2.trans (Finset.prod_congr rfl fun i _ => e3 i.1))
  exact integral_congr_ae (ae_of_all _ fun g => (Finset.prod_coe_sort S fun i => Complex.exp (Complex.I * (g i (χ i) : ℂ))).symm)

/-- Tests inside the pieces. -/
theorem couple_in (h : Fine z n) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → HField} {G : Ω → Idx n → HField}
    (hG : Measurable G) (h1 : P.map G = lev n)
    (h2 : ∀ᵐ x ∂P, ∀ i, ok z n i → G x i = pul (cht z n i) (X x)) {φ : HTest} (hφ : tsupport φ ⊆ out z n) :
    ∫ x, Complex.exp (Complex.I * (X x φ : ℂ)) ∂P = gCF (outW z n) (mn z n) φ := by
  let D : Idx n → Set ℂ := fun i => if ok z n i then pc z n i else ∅
  have dok : ∀ {i}, ok z n i → D i = pc z n i := fun hi => ite_eq_left hi
  have dno : ∀ {i}, ¬ ok z n i → D i = ∅ := fun hi => ite_eq_right hi
  have hD : ∀ i, IsOpen (D i) := fun i => by
    by_cases hi : ok z n i
    · rw [dok hi]; exact (cht_ok h hi).isOpen_reg
    · rw [dno hi]; exact isOpen_empty
  have hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j hij => by
    by_cases hi : ok z n i
    · by_cases hj : ok z n j
      · rw [dok hi, dok hj]; exact pc_disjoint h hi hj hij
      · rw [dno hj]; exact disjoint_empty _
    · rw [dno hi]; exact empty_disjoint _
  have hsub : ∀ i, D i ⊆ out z n := fun i => by
    by_cases hi : ok z n i
    · rw [dok hi]; exact pc_out hi
    · rw [dno hi]; exact empty_subset _
  have hun : ∀ i, IsOpen (out z n \ D i) := fun i => by
    by_cases hi : ok z n i
    · rw [dok hi]; exact out_diff h hi
    · rw [dno hi, sdiff_empty]; exact isOpen_out h
  obtain ⟨S, ψ, s1, s2, s3⟩ := split_test φ hD hdis (fun w hw => by
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hφ hw)
    exact mem_iUnion.2 ⟨i, by rw [dok hi]; exact hwi⟩)
  have hW := coe_outW h
  have hc : ∀ i, ∃ χ : HTest, (ok z n i → ∀ T : HField, pul (cht z n i) T χ = T (ψ i)) ∧ (¬ ok z n i → χ = 0) ∧
      ∫ T, Complex.exp (Complex.I * (T χ : ℂ)) ∂(ty n i).law = gCF (outW z n) (mn z n) (ψ i) := fun i => by
    by_cases hi : ok z n i
    · obtain ⟨χ, a, b⟩ := piece_char h hi (dok hi ▸ s1 i)
      exact ⟨χ, fun _ => a, fun hn => absurd hi hn, b⟩
    · have : ψ i = 0 := DFunLike.ext _ _ fun w => by rw [s2, dno hi]; simp
      refine ⟨0, fun hh => absurd hh hi, fun _ => rfl, ?_⟩
      rw [this, N5_3Fin.gCF_zero (outW z n) (by rw [hW]; exact out_sub h)]
      simp
  choose χ c1 c0 c2 using hc
  have cz : ∀ i, ¬ ok z n i → ψ i = 0 := fun i hi => DFunLike.ext _ _ fun w => by rw [s2, dno hi]; simp
  have e1 : ∀ᵐ x ∂P, Complex.exp (Complex.I * (X x φ : ℂ)) = ∏ i ∈ S, Complex.exp (Complex.I * (G x i (χ i) : ℂ)) := by
    filter_upwards [h2] with x hx
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [s3, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ok z n i
    · rw [hx _ hi, c1 i hi]
    · rw [cz i hi, c0 i hi]; simp
  have hmG : Measurable fun g : Idx n → HField => ∏ i ∈ S, Complex.exp (Complex.I * (g i (χ i) : ℂ)) :=
    Finset.measurable_prod _ fun i _ => (ev_meas _).comp (measurable_pi_apply _)
  rw [integral_congr_ae e1, ← integral_map (φ := G) hG.aemeasurable (f := fun g => ∏ i ∈ S, Complex.exp (Complex.I * (g i (χ i) : ℂ))) hmG.aestronglyMeasurable,
    h1, prod_char]
  have e4 := N5_3Fin.gCF_sum (U := outW z n) (by rw [hW]; exact out_sub h) S (D := D) (fun i _ => hD i) (fun i _ => by rw [hW]; exact hsub i)
    (fun i _ => by rw [hW]; exact hun i) (fun i _ j _ hij => hdis i j hij) (mn_loc h _) fun i _ => s1 i
  rw [s3, e4]
  exact Finset.prod_congr rfl fun i _ => c2 i

/-- **The field at depth `n`.** If the readings of a field in the pieces are independent with the laws of
the types, then its characteristic function is the one of the layer of depth `n`, for all tests. -/
theorem couple (h : Fine z n) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → HField} {G : Ω → Idx n → HField}
    (hX : Measurable X) (hG : Measurable G) (h1 : P.map G = lev n)
    (h2 : ∀ᵐ x ∂P, ∀ i, ok z n i → G x i = pul (cht z n i) (X x)) {S : Set HField} (hS : MeasurableSet S) (hSN : ∀ u ∈ S, NegSobolev (1 / 8) u)
    (hN : ∀ᵐ x ∂P, X x ∈ S) (Φ : HTest) :
    ∫ x, Complex.exp (Complex.I * (X x Φ : ℂ)) ∂P = gCF (outW z n) (mn z n) Φ := by
  have hP : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hW := coe_outW h
  have h3 := gauss_all (P := P.map X) (((ae_map_iff hX.aemeasurable hS).2 hN).mono hSN) (W := outW z n) (by rw [hW]; exact out_sub h)
    (by rw [hW]; exact (out_dim h).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))) (mn_meas h) (abs_mn_le z n)
    (fun φ hφ => by
      rw [integral_map hX.aemeasurable (ev_meas φ).aestronglyMeasurable]
      exact couple_in h hG h1 h2 (by rw [hW] at hφ; exact hφ)) Φ
  rw [← h3, integral_map hX.aemeasurable (ev_meas Φ).aestronglyMeasurable]

end CriticalFK.P210
