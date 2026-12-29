import CriticalFK.P131Data
import MoT.S08JH

/-! P131: two marks sampled from the boundary length. In the centered chart of the two marks the disk has the law of the disk;
the chart is a Borel function of the sample and does not depend on the perimeter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

/-- The first marginal of a product with a kernel of almost all probability measures. -/
theorem compProd_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {κ : Kernel X Y}
    [IsSFiniteKernel κ] (h : ∀ᵐ x ∂μ, κ x univ = 1) : (μ ⊗ₘ κ).map Prod.fst = μ := by
  ext B hB
  rw [Measure.map_apply measurable_fst hB, Measure.compProd_apply (measurable_fst hB)]
  have e : ∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' (Prod.fst ⁻¹' B)) = B.indicator (fun _ => 1) x := by
    filter_upwards [h] with x hx
    by_cases hb : x ∈ B
    · rw [indicator_of_mem hb, ← hx]; congr 1; ext y; simp [hb]
    · rw [indicator_of_notMem hb]
      have : Prod.mk x ⁻¹' (Prod.fst ⁻¹' B) = (∅ : Set Y) := by ext y; simp [hb]
      rw [this, measure_empty]
  rw [lintegral_congr_ae e, lintegral_indicator_const hB, one_mul]

theorem lint_ind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {E : Set Y} (hE : MeasurableSet E) {c : X → Y}
    (hc : Measurable c) : ∫⁻ q, E.indicator (fun _ => (1 : ℝ≥0∞)) (c q) ∂μ = μ (c ⁻¹' E) := by
  rw [← lintegral_map (f := E.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator hE) hc, lintegral_indicator_const hE, one_mul,
    Measure.map_apply hc hE]

theorem Data.two_fst (H : Data γ s) : (twoLaw γ s).map Prod.fst = sampledRootLaw γ s := by
  have := H.root; exact compProd_fst H.one

theorem Data.root_fst (H : Data γ s) : (sampledRootLaw γ s).map Prod.fst = diskLaw γ s := by
  have := H.prob
  rw [sampled_comp]
  exact compProd_fst (H.circle.mono fun d hd => (lengthProbability_prob H.s_pos hd).measure_univ)

/-- The length off the opening mark has no atom there. -/
theorem half_zero {L : Measure ℝ} (H : CircleLength (L.map bd) s) : ∀ᵐ x ∂L, x ≠ 0 := by
  have h : L {0} = 0 := by
    refine le_antisymm (le_trans ?_ (H.2.2.1 (bd 0)).le) bot_le
    rw [Measure.map_apply measurable_bd (measurableSet_singleton _)]
    refine measure_mono fun x hx => ?_
    rw [mem_singleton_iff.1 hx]; rfl
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- A length sample is a point of the line sampled from the length of the half plane. -/
theorem sample_line {L : Measure ℝ} (H : CircleLength (L.map bd) s) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f (co q) ∂lengthProbability (L.map bd) = (ENNReal.ofReal s)⁻¹ * ∫⁻ x, f x ∂L := by
  rw [lengthProbability, lintegral_smul_measure, H.2.1, smul_eq_mul, lintegral_map (f := fun q => f (co q)) (hf.comp measurable_co) measurable_bd]
  congr 1
  refine lintegral_congr_ae ((half_zero H).mono fun x hx => ?_)
  show f (co (bd x)) = f x
  rw [co_bd hx]

/-- The coordinates of the sample: the field of the half plane and the two marks on the line. -/
def coords (γ : ℝ) (q : RootedState × ℂ) : HField × (ℝ × ℝ) := (ofStrip γ q.1.1.1, (co q.2, co q.1.2))

theorem measurable_coords (γ : ℝ) : Measurable (coords γ) :=
  ((measurable_ofStrip γ).comp measurable_fst.fst.fst).prodMk
    ((measurable_co.comp measurable_snd).prodMk (measurable_co.comp measurable_fst.snd))

theorem Data.halfCircle (H : Data γ s) : ∀ᵐ h ∂diskHalfLaw γ s, CircleLength ((halfLength γ h).map bd) s ∧
    (lenM γ (toStrip γ h) : Measure ℂ) = (halfLength γ h).map bd := by
  have := H.shape
  refine ae_push ((measurable_ofStrip γ).comp H.field) ?_
  filter_upwards [ae_of_ae_map H.meas.aemeasurable H.circle] with ω h
  have e : toStrip γ (ofStrip γ (S04.diskField γ s ω)) = S04.diskField γ s ω := S06P9.toStrip_ofStrip γ _
  have h1 : CircleLength (lenM γ (S04.diskField γ s ω)) s := by rw [← state_len]; exact h
  have h2 : (lenM γ (S04.diskField γ s ω) : Measure ℂ) = (halfLength γ (ofStrip γ (S04.diskField γ s ω))).map bd :=
    (finiteVersion_pos (by
      intro h0
      have h3 : (lenM γ (S04.diskField γ s ω) : Measure ℂ) univ = 0 := h0
      rw [h1.2.1] at h3
      exact absurd h3 (ENNReal.ofReal_pos.2 H.s_pos).ne')).2
  show CircleLength ((halfLength γ (ofStrip γ (S04.diskField γ s ω))).map bd) s ∧
    (lenM γ (toStrip γ (ofStrip γ (S04.diskField γ s ω))) : Measure ℂ) = (halfLength γ (ofStrip γ (S04.diskField γ s ω))).map bd
  rw [e]; exact ⟨h2 ▸ h1, h2⟩

/-- **The law of the coordinates.** -/
theorem Data.two_law (H : Data γ s) {F : HField × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (coords γ q) ∂twoLaw γ s = ∫⁻ h, (ENNReal.ofReal s)⁻¹ ^ 2 *
      ∫⁻ b, ∫⁻ a, F (h, (a, b)) ∂halfLength γ h ∂halfLength γ h ∂diskHalfLaw γ s := by
  have := H.root; have := H.prob
  have mm : Measurable fun h : HField => lenM γ (toStrip γ h) := (measurable_lenM γ).comp (measurable_toStrip γ)
  let κ : Kernel HField ℂ := lenKer.comap _ mm
  let κ₂ : Kernel (HField × ℂ) ℂ := κ.comap Prod.fst measurable_fst
  have m1 : Measurable fun p : (HField × ℂ) × ℂ => F (p.1.1, (co p.2, co p.1.2)) :=
    hF.comp (measurable_fst.fst.prodMk ((measurable_co.comp measurable_snd).prodMk (measurable_co.comp measurable_fst.snd)))
  have m2 : Measurable fun p : HField × ℂ => ∫⁻ a, F (p.1, (co a, co p.2)) ∂κ₂ p := m1.lintegral_kernel_prod_right'
  let G : HField → ℝ≥0∞ := fun h => ∫⁻ b, ∫⁻ a, F (h, (co a, co b)) ∂κ h ∂κ h
  have mG : Measurable G := m2.lintegral_kernel_prod_right' (κ := κ)
  have e1 : ∫⁻ q, F (coords γ q) ∂twoLaw γ s = ∫⁻ d, G (ofStrip γ d.1) ∂diskLaw γ s := by
    have m0 : Measurable fun p : RootedState => ∫⁻ a, F (coords γ (p, a)) ∂markKer p :=
      (hF.comp (measurable_coords γ)).lintegral_kernel_prod_right'
    rw [twoLaw, Measure.lintegral_compProd (f := fun q => F (coords γ q)) (hF.comp (measurable_coords γ)), sampled_comp, Measure.lintegral_compProd m0]
    refine lintegral_congr_ae (H.state.mono fun d hd => ?_)
    have e : (lenOf id measurable_id : Kernel DiskState ℂ) d = κ (ofStrip γ d.1) := by
      show lengthProbability (d.2.2 : Measure ℂ) = lengthProbability (lenM γ (toStrip γ (ofStrip γ d.1)) : Measure ℂ)
      rw [S06P9.toStrip_ofStrip, hd]
    show ∫⁻ b, ∫⁻ a, F (coords γ ((d, b), a)) ∂(lenOf id measurable_id : Kernel DiskState ℂ) d ∂(lenOf id measurable_id : Kernel DiskState ℂ) d = _
    rw [e]; rfl
  have e2 : (diskLaw γ s).map (fun d => ofStrip γ d.1) = diskHalfLaw γ s := by
    rw [H.half, ← H.fst, Measure.map_map (measurable_ofStrip γ) measurable_fst]; rfl
  have e5 : ∫⁻ d, G (ofStrip γ d.1) ∂diskLaw γ s = ∫⁻ h, G h ∂diskHalfLaw γ s := by
    rw [← e2]; exact (lintegral_map (g := fun d : DiskState => ofStrip γ d.1) mG ((measurable_ofStrip γ).comp measurable_fst)).symm
  rw [e1, e5]
  refine lintegral_congr_ae (H.halfCircle.mono fun h hh => ?_)
  have hfin : IsFiniteMeasure (halfLength γ h) := ⟨by
    have h2 := hh.1.2.1
    rw [Measure.map_apply measurable_bd MeasurableSet.univ, preimage_univ] at h2
    rw [h2]; exact ENNReal.ofReal_lt_top⟩
  have e3 : κ h = lengthProbability ((halfLength γ h).map bd) := by
    show lengthProbability (lenM γ (toStrip γ h) : Measure ℂ) = _
    rw [hh.2]
  have m3 : Measurable fun p : ℝ × ℝ => F (h, (p.2, p.1)) := hF.comp (measurable_const.prodMk measurable_swap)
  have e4 : ∀ b : ℝ, ∫⁻ a, F (h, (co a, b)) ∂κ h = (ENNReal.ofReal s)⁻¹ * ∫⁻ a, F (h, (a, b)) ∂halfLength γ h := fun b => by
    rw [e3]
    exact sample_line hh.1 (f := fun a => F (h, (a, b))) (hF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  show ∫⁻ b, ∫⁻ a, F (h, (co a, co b)) ∂κ h ∂κ h = _
  simp_rw [e4]
  have m4 : Measurable fun b : ℝ => (ENNReal.ofReal s)⁻¹ * ∫⁻ a, F (h, (a, b)) ∂halfLength γ h :=
    (m3.lintegral_prod_right' (ν := halfLength γ h)).const_mul _
  rw [e3, sample_line hh.1 (f := fun b => (ENNReal.ofReal s)⁻¹ * ∫⁻ a, F (h, (a, b)) ∂halfLength γ h) m4,
    lintegral_const_mul _ (m3.lintegral_prod_right' (ν := halfLength γ h)), ← mul_assoc, sq]

/-! ## The centered chart -/

/-- The additive constant of the perimeter `s`. -/
def lev (γ s : ℝ) : ℝ := 2 / γ * Real.log s

theorem dil_shift (t c : ℝ) (h : HField) : dil γ t (IGBlueprint.shift h c) = IGBlueprint.shift (dil γ t h) c :=
  S08J.chg_shift (conf_mul_half (Real.exp_pos t)) h c

theorem shift_neg' (h : HField) (c : ℝ) : IGBlueprint.shift (IGBlueprint.shift h (-c)) c = h := by
  rw [S04C3.shift_shift, neg_add_cancel, shift_zero']

theorem shift_neg'' (h : HField) (c : ℝ) : IGBlueprint.shift (IGBlueprint.shift h c) (-c) = h := by
  rw [S04C3.shift_shift, add_neg_cancel, shift_zero']

/-- The field in the chart of the two marks. -/
def marked (γ : ℝ) (q : RootedState × ℂ) : HField := mv γ (ofStrip γ q.1.1.1) (co q.2) (co q.1.2)

theorem measurable_marked (γ : ℝ) : Measurable (marked γ) := (measurable_mv γ).comp (measurable_coords γ)

/-- The field in the centered chart of the two marks, with the perimeter normalized. -/
def cent (Φ : HField → ℝ × HField) (γ s : ℝ) (q : RootedState × ℂ) : ℝ × HField := Φ (IGBlueprint.shift (marked γ q) (-lev γ s))

theorem ofStrip_shift (h : StripField) (c : ℝ) : ofStrip γ (IGBlueprint.shift h c) = IGBlueprint.shift (ofStrip γ h) c :=
  S08J.chg_shift S06P9.conf_log h c

theorem toStrip_shift (h : HField) (c : ℝ) : toStrip γ (IGBlueprint.shift h c) = IGBlueprint.shift (toStrip γ h) c :=
  S08J.chg_shift S06P9.conf_exp h c

/-- Changing the perimeter is a shift of the field of the half plane. -/
theorem half_shift (D1 : Data γ 1) (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw γ,
    ofStrip γ (S04.diskField γ s ω) = IGBlueprint.shift (ofStrip γ (S04.diskField γ 1 ω)) (lev γ s) := by
  filter_upwards [ae_of_ae_map D1.meas.aemeasurable D1.circle] with ω h
  rw [shift_eq (γ := γ) (s₀ := 1) (by rw [h.2.1]; simp) hs one_pos, Real.log_one, sub_zero, ofStrip_shift]; rfl

theorem centered (D1 : Data γ 1) : ∃ Φ : HField → ℝ × HField, Measurable Φ ∧ ∀ s, Data γ s →
    (twoLaw γ s).map (fun q => IGBlueprint.shift (cent Φ γ s q).2 (lev γ s)) = diskHalfLaw γ s ∧
    ∀ᵐ q ∂twoLaw γ s, marked γ q = dil γ (cent Φ γ s q).1 (IGBlueprint.shift (cent Φ γ s q).2 (lev γ s)) := by
  have := D1.shape
  have hT : ∀ᵐ h ∂diskHalfLaw γ 1, S24N1D.Top γ h :=
    ae_push ((measurable_ofStrip γ).comp D1.field) ((shape_ac γ).ae_le (disk_top ⟨D1.pos, D1.le⟩ 1))
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null hT
  let S : Set HField := Nᶜ
  have hST : ∀ k ∈ S, S24N1D.Top γ k := fun k hk => by_contra fun h => hk (hN h)
  have hS1 : ∀ᵐ ω ∂shapeLaw γ, ofStrip γ (S04.diskField γ 1 ω) ∈ S :=
    ae_of_ae_map ((measurable_ofStrip γ).comp D1.field).aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0 : ∀ᵐ h ∂diskHalfLaw γ 1, h ∉ N)
  obtain ⟨U, Φ, mU, mΦ, h1, h2⟩ := exists_center (γ := γ) mN.compl hST
  refine ⟨Φ, mΦ, fun s D => ?_⟩
  set c := lev γ s with hc
  have msh : ∀ c : ℝ, Measurable fun h : HField => IGBlueprint.shift h c := fun c => S04C3.meas_shift measurable_id measurable_const
  let Us : Set HField := {h | IGBlueprint.shift h (-c) ∈ U}
  let Φs : HField → ℝ × HField := fun h => ((Φ (IGBlueprint.shift h (-c))).1, IGBlueprint.shift (Φ (IGBlueprint.shift h (-c))).2 c)
  let Ss : Set HField := {h | IGBlueprint.shift h (-c) ∈ S}
  have mUs : MeasurableSet Us := msh (-c) mU
  have mΦs : Measurable Φs := (mΦ.comp (msh (-c))).fst.prodMk ((msh c).comp (mΦ.comp (msh (-c))).snd)
  have k1 : ∀ h ∈ Us, (Φs h).2 ∈ Ss ∧ h = dil γ (Φs h).1 (Φs h).2 := fun h hh => by
    obtain ⟨a, b⟩ := h1 _ hh
    refine ⟨?_, ?_⟩
    · show IGBlueprint.shift (IGBlueprint.shift _ c) (-c) ∈ S
      rw [shift_neg'']; exact a
    · show h = dil γ _ (IGBlueprint.shift _ c)
      rw [dil_shift, ← b, shift_neg']
  have k2 : ∀ t, ∀ k ∈ Ss, dil γ t k ∈ Us ∧ Φs (dil γ t k) = (t, k) := fun t k hk => by
    obtain ⟨a, b⟩ := h2 t _ hk
    rw [dil_shift] at a b
    refine ⟨a, ?_⟩
    show ((Φ _).1, IGBlueprint.shift (Φ _).2 c) = _
    rw [b, shift_neg']
  have k3 : ∀ᵐ h ∂diskHalfLaw γ s, h ∈ Ss := by
    refine ae_push ((measurable_ofStrip γ).comp D.field) ?_
    filter_upwards [hS1, half_shift D1 D.s_pos] with ω a b
    show IGBlueprint.shift (ofStrip γ (S04.diskField γ s ω)) (-c) ∈ S
    rw [b, shift_neg'']; exact a
  have key : ∀ B : Set HField, MeasurableSet B → twoLaw γ s {q | marked γ q ∈ Us ∧ (Φs (marked γ q)).2 ∈ B} = diskHalfLaw γ s B := by
    intro B hB
    have mE : MeasurableSet {p : HField × (ℝ × ℝ) | mv γ p.1 p.2.1 p.2.2 ∈ Us ∧ (Φs (mv γ p.1 p.2.1 p.2.2)).2 ∈ B} :=
      (measurable_mv γ mUs).inter (((measurable_snd.comp mΦs).comp (measurable_mv γ)) hB)
    have h5 := D.two_law (F := indicator {p : HField × (ℝ × ℝ) | mv γ p.1 p.2.1 p.2.2 ∈ Us ∧ (Φs (mv γ p.1 p.2.1 p.2.2)).2 ∈ B} fun _ => 1)
      (measurable_const.indicator mE)
    rw [marking_center D.mark mUs mΦs k1 k2 k3 hB]
    have h6 : ∫⁻ q, indicator {p : HField × (ℝ × ℝ) | mv γ p.1 p.2.1 p.2.2 ∈ Us ∧ (Φs (mv γ p.1 p.2.1 p.2.2)).2 ∈ B} (fun _ => (1 : ℝ≥0∞)) (coords γ q) ∂twoLaw γ s =
        twoLaw γ s {q | marked γ q ∈ Us ∧ (Φs (marked γ q)).2 ∈ B} := by
      exact lint_ind mE (measurable_coords γ)
    rw [← h6, h5]
    refine lintegral_congr fun h => ?_
    congr 1
    refine lintegral_congr fun b => ?_
    have mb : Measurable fun a : ℝ => (h, (a, b)) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    exact lint_ind mE mb
  have hP := D.two
  have hP2 : IsProbabilityMeasure (diskHalfLaw γ s) := by
    have := D.shape
    exact prob_map ((measurable_ofStrip γ).comp D.field)
  have hU : ∀ᵐ q ∂twoLaw γ s, marked γ q ∈ Us := by
    have h7 := key univ MeasurableSet.univ
    rw [measure_univ] at h7
    have h8 : twoLaw γ s {q | marked γ q ∈ Us} = 1 := by rw [← h7]; congr 1; ext q; simp
    exact (prob_compl_eq_zero_iff ((measurable_marked γ) mUs)).2 h8
  refine ⟨?_, hU.mono fun q hq => (k1 _ hq).2⟩
  ext B hB
  have mk : Measurable fun q => IGBlueprint.shift (cent Φ γ s q).2 (lev γ s) := (measurable_snd.comp mΦs).comp (measurable_marked γ)
  rw [Measure.map_apply mk hB, ← key B hB]
  exact measure_congr (hU.mono fun q hq => propext ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩)

end CriticalFK.P131
