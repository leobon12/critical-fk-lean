import CriticalFK.P104Rep
import CriticalFK.P104Slice

/-! P104: the law of the disk with prescribed split is the image of one fixed law, for all splits; the facts on its samples. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open S04 P91
open S05 (Split MarkedD total positiveSplits J)

variable {γ : ℝ} {k : HField}

theorem shift_add' {U : Window} (f : Fld U) (a b : ℝ) : IGBlueprint.shift (IGBlueprint.shift f a) b = IGBlueprint.shift f (a + b) := by
  refine S03S2.fext fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem ofStrip_shift (f : StripField) (c : ℝ) : ofStrip γ (IGBlueprint.shift f c) = IGBlueprint.shift (ofStrip γ f) c :=
  S08J.chg_shift S06P9.conf_log f c

theorem exp_ne (c : ℝ) : ENNReal.ofReal (Real.exp c) ≠ 0 ∧ ENNReal.ofReal (Real.exp c) ≠ ⊤ :=
  ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩

theorem AM_shift (h : S04.Subcritical γ) (H : Fine γ k) (c : ℝ) :
    AM γ (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp (γ * c)) • AM γ k := by
  have e : qArea γ (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp (γ * c)) • qArea γ k := Measure.ext fun B _ => by
    rw [(S09D2.area_shift (P90.sub_mem h) H.area c B).2]; rfl
  unfold AM; rw [e, Measure.map_smul _ P88.measurable_cayley.aemeasurable, smul_comm]

theorem LM_shift (h : S04.Subcritical γ) (H : Fine γ k) (c : ℝ) :
    LM γ (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • LM γ k := by
  have hγ := P90.sub_mem h
  have e : For.rootLen γ (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • For.rootLen γ k := by
    rw [S34J1.rootLen_eq, S34J1.rootLen_eq]
    show Anc.edgeLen γ univ (k + regular hWin fun _ => c) = _
    rw [(Sk03.A2d_of hγ (S34J1.flat isOpen_univ) H.full.1.1 (u := fun _ => c) continuousOn_const).2, withDensity_const]
  rw [LM_eq h (H.shift hγ c), LM_eq h H, e, Measure.map_smul _ meas_cay.aemeasurable, smul_comm]

theorem lenProb_smul {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (ν : Measure ℂ) : lengthProbability (c • ν) = lengthProbability ν := by
  unfold lengthProbability
  rw [Measure.smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (Or.inl h0) (Or.inl h1), mul_right_comm, ENNReal.inv_mul_cancel h0 h1, one_mul]

theorem label_smul {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (ν : Measure ℂ) (x : ℂ) (t : ℝ) : boundaryLabel (c • ν) x t = boundaryLabel ν x t := by
  unfold boundaryLabel
  have : ∀ u, ENNReal.ofReal (Int.fract t) * (c • ν) univ ≤ (c • ν) (initialArc x u) ↔ ENNReal.ofReal (Int.fract t) * ν univ ≤ ν (initialArc x u) := fun u => by
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, ENNReal.mul_le_mul_iff_right h0 h1]
  simp only [this]

/-! ### Good samples -/

/-- The disk of the sample `ω`, of perimeter `s`. -/
def smp (γ s : ℝ) (ω : StripNoise) : DiskState := diskState γ (S04.diskField γ s ω)

structure GoodW (γ : ℝ) (A : Set HField) (s : ℝ) (ω : StripNoise) : Prop where
  mem : ofStrip γ (S04.diskField γ s ω) ∈ A
  circ : CircleLength (smp γ s ω).2.2 s
  shift : S04.diskField γ s ω = IGBlueprint.shift (S04.diskField γ 1 ω) (2 / γ * Real.log s)

theorem circ_ae (h : S04.Subcritical γ) {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw γ, CircleLength (smp γ s ω).2.2 s :=
  (below_good h hs).mono fun _ k => state_circle k

theorem goodW_ae (h : S04.Subcritical γ) {A : Set HField} (hA : ∀ s : ℝ, ∀ᵐ ω ∂shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂shapeLaw γ, GoodW γ A s ω := by
  filter_upwards [hA s, circ_ae h hs, circ_ae h one_pos, circ_ae h two_pos] with ω h1 h2 h3 h4
  refine ⟨h1, h2, ?_⟩
  have hb : 0 < boundaryScale γ := by rw [scale_eq h.2.ne]; exact scale_pos γ
  have hV : (shapePerimeter γ ω).toReal ≠ 0 := fun h0 => by
    have h5 : S04.diskField γ 1 ω = S04.diskField γ 2 ω := by unfold S04.diskField perimeterShift; rw [h0, div_zero, div_zero]
    have h6 := h3.2.1
    unfold smp at h6 h4
    rw [h5, h4.2.1] at h6
    exact absurd ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h6) (by norm_num)
  unfold S04.diskField
  rw [shift_add']
  congr 1
  unfold perimeterShift
  rw [show s / boundaryScale γ / (shapePerimeter γ ω).toReal = s * (1 / boundaryScale γ / (shapePerimeter γ ω).toReal) by ring,
    Real.log_mul hs.ne' (div_ne_zero (div_ne_zero one_ne_zero hb.ne') hV)]
  ring

variable {A : Set HField}

theorem GoodW.len (h : S04.Subcritical γ) (hAF : ∀ k ∈ A, Fine γ k) {s : ℝ} {ω : StripNoise} (H1 : GoodW γ A 1 ω) (H : GoodW γ A s ω) :
    ((smp γ s ω).2.2 : Measure ℂ) = ENNReal.ofReal (Real.exp (γ / 2 * (2 / γ * Real.log s))) • ((smp γ 1 ω).2.2 : Measure ℂ) := by
  unfold smp
  rw [state_len h (hAF _ H.mem), state_len h (hAF _ H1.mem), H.shift, ofStrip_shift, LM_shift h (hAF _ H1.mem)]

theorem GoodW.area (h : S04.Subcritical γ) (hAF : ∀ k ∈ A, Fine γ k) {s : ℝ} {ω : StripNoise} (H1 : GoodW γ A 1 ω) (H : GoodW γ A s ω) :
    ((smp γ s ω).2.1 : Measure ℂ) = ENNReal.ofReal (Real.exp (γ * (2 / γ * Real.log s))) • ((smp γ 1 ω).2.1 : Measure ℂ) := by
  unfold smp
  rw [state_area h (hAF _ H.mem), state_area h (hAF _ H1.mem), H.shift, ofStrip_shift, AM_shift h (hAF _ H1.mem)]

/-! ### One law for all splits -/

/-- A disk of perimeter one with a sampled root. -/
def lam (γ : ℝ) : Measure (StripNoise × ℂ) := (shapeLaw γ).bind fun ω => (lengthProbability (smp γ 1 ω).2.2).map (Prod.mk ω)

/-- The disk with split `z` of the sample. -/
def thet (γ : ℝ) (z : Split) (q : StripNoise × ℂ) : MarkedD :=
  ((smp γ (total z) q.1, q.2), boundaryLabel (smp γ (total z) q.1).2.2 q.2 (z.1 / total z))

theorem measurable_smp (h : S04.Subcritical γ) (s : ℝ) : Measurable (smp γ s) := measurable_sample h s

theorem measurable_thet (h : S04.Subcritical γ) (z : Split) : Measurable (thet γ z) := by
  have h1 : Measurable fun q : StripNoise × ℂ => smp γ (total z) q.1 := (measurable_smp h _).comp measurable_fst
  exact (h1.prodMk measurable_snd).prodMk (measurable_label.comp (h1.snd.snd.prodMk (measurable_snd.prodMk measurable_const)))

theorem lam_eq (h : S04.Subcritical γ) :
    lam γ = (shapeLaw γ).bind fun ω => (lenOf (smp γ 1) (measurable_smp h 1) ω).map (Prod.mk ω) := rfl

theorem len_one (h : S04.Subcritical γ) : ∀ᵐ ω ∂shapeLaw γ, lenOf (smp γ 1) (measurable_smp h 1) ω univ = 1 :=
  (circ_ae h one_pos).mono fun _ k => lenOf_one one_pos _ _ k

theorem lam_prob (h : S04.Subcritical γ) : IsProbabilityMeasure (lam γ) := by
  have := P101.shape_prob (Or.inl h)
  rw [lam_eq h]; exact graph_prob _ (len_one h)

theorem lam_fst (h : S04.Subcritical γ) {p : StripNoise → Prop} (hp : ∀ᵐ ω ∂shapeLaw γ, p ω) : ∀ᵐ q ∂lam γ, p q.1 := by
  have e : (lam γ).map Prod.fst = shapeLaw γ := by rw [lam_eq h]; exact graph_fst _ (len_one h)
  rw [← e] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

theorem lam_circle (h : S04.Subcritical γ) : ∀ᵐ q ∂lam γ, q.2 ∈ boundaryCircle := by
  rw [lam_eq h]
  exact ae_graph _ (measurableSet_circle.preimage measurable_snd) ((circ_ae h one_pos).mono fun ω k => lengthProbability_circle k)

theorem total_pos {z : Split} (hz : z ∈ positiveSplits) : 0 < total z := add_pos hz.1 hz.2

theorem lint_J (h : S04.Subcritical γ) {z : Split} (hz : z ∈ positiveSplits) {F : MarkedD → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, F d ∂J γ z = ∫⁻ q, F (thet γ z q) ∂lam γ := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine h
  have hs := total_pos hz
  have m1 : Measurable fun p : RootedState => F (p, boundaryLabel p.1.2.2 p.2 (z.1 / total z)) := hF.comp (measurable_mark _)
  have m2 := measurable_graph (lenOf id measurable_id)
  have m3 := measurable_graph (lenOf (smp γ 1) (measurable_smp h 1))
  have m4 : Measurable fun d : DiskState => ∫⁻ x, F (x, boundaryLabel x.1.2.2 x.2 (z.1 / total z)) ∂((lenOf id measurable_id d).map (Prod.mk d)) :=
    (Measure.measurable_lintegral m1).comp m2
  have m5 : Measurable fun q : StripNoise × ℂ => F (thet γ z q) := hF.comp (measurable_thet h z)
  show ∫⁻ d, F d ∂(sampledRootLaw γ (total z)).map _ = _
  rw [lintegral_map hF (measurable_mark _), sampled_eq, Measure.lintegral_bind m2.aemeasurable m1.aemeasurable]
  unfold diskLaw
  rw [lintegral_map m4 (measurable_sample h _), lam_eq h,
    Measure.lintegral_bind m3.aemeasurable m5.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [goodW_ae h hA one_pos, goodW_ae h hA hs] with ω H1 H
  rw [lintegral_map m1 measurable_prodMk_left, lintegral_map m5 measurable_prodMk_left, lenOf_apply, lenOf_apply]
  have e : lengthProbability ((smp γ (total z) ω).2.2 : Measure ℂ) = lengthProbability ((smp γ 1 ω).2.2 : Measure ℂ) := by
    rw [GoodW.len h hAF H1 H, lenProb_smul (exp_ne _).1 (exp_ne _).2]
  rw [← e]; rfl

/-! ### The facts on one sample -/

theorem thet_facts {z : Split} (hz : z ∈ positiveSplits) {q : StripNoise × ℂ} (H : CircleLength (smp γ (total z) q.1).2.2 (total z))
    (hx : q.2 ∈ boundaryCircle) :
    ‖(thet γ z q).2‖ = 1 ∧ (thet γ z q).1.2 ≠ (thet γ z q).2 ∧
      (S04.arcMeasure ((thet γ z q).1.1.2.2 : Measure ℂ) (thet γ z q).1.2 (thet γ z q).2 univ).toReal = z.1 ∧
      (((thet γ z q).1.1.2.2 : Measure ℂ) univ).toReal = total z := by
  have hs := total_pos hz
  have ht : z.1 / total z ∈ Ico (0 : ℝ) 1 := ⟨(div_pos hz.1 hs).le, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have h1 := turn_label hs H hx ht
  refine ⟨label_mem _ hx _, fun h0 => ?_, ?_, ?_⟩
  · have h2 : turn q.2 q.2 = 0 := by
      have := turn_circleFrom hx (u := 0) ⟨le_rfl, one_pos⟩; rwa [circleFrom_zero] at this
    change q.2 = boundaryLabel _ q.2 _ at h0
    rw [← h0, h2, P91.cdf_zero] at h1
    exact (div_pos hz.1 hs).ne h1
  · show (S04.arcMeasure ((smp γ (total z) q.1).2.2 : Measure ℂ) q.2 (boundaryLabel _ q.2 _) univ).toReal = z.1
    unfold S04.arcMeasure
    rw [Measure.restrict_apply_univ, arc_eq hs H, h1, div_mul_cancel₀ _ hs.ne', ENNReal.toReal_ofReal hz.1.le]
  · show (((smp γ (total z) q.1).2.2 : Measure ℂ) univ).toReal = _
    rw [H.2.1, ENNReal.toReal_ofReal hs.le]

end CriticalFK.P104
