import CriticalFK.P110Raw
import CriticalFK.P110Law
import CriticalFK.P105Split
import CriticalFK.P101DiskLaw
import CriticalFK.P91Marking

/-! The disk kernel `J` and the strip: translation invariant functions of the quotient of the disk
strip are integrated by the split intensity and `J`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open S04 (lengthProbability prescribedTargetLaw sampledRootLaw diskState diskLaw)

/-- the disk seen from its two marks -/
def seenFrom (γ : ℝ) (d : MarkedD) : S04.StripField := P110.mk γ d.1.1.1 d.1.2 d.2

theorem measurable_seenFrom (γ : ℝ) : Measurable (seenFrom γ) := by
  have e : Measurable fun d : MarkedD => ((d.1.1.1, (d.1.2, d.2)) : S04.StripField × (ℂ × ℂ)) :=
    measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have := (P110.measurable_mk γ).comp e
  exact this

/-! ### Two changes of variables -/

theorem lintegral_scale {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ l in Ioi (0 : ℝ), f l = ENNReal.ofReal k * ∫⁻ s in Ioi (0 : ℝ), f (k * s) := by
  have h1 : ∫⁻ s in Ioi (0 : ℝ), f (k * s) = ∫⁻ s, (Ioi (0 : ℝ)).indicator f (k * s) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), indicator_of_mem (show k * s ∈ Ioi (0 : ℝ) from mul_pos hk hs)]
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), indicator_of_notMem (show k * s ∉ Ioi (0 : ℝ) from fun h => hs ((mul_pos_iff_of_pos_left hk).1 h))]
  have h2 : ∫⁻ s, (Ioi (0 : ℝ)).indicator f (k * s) = ENNReal.ofReal k⁻¹ * ∫⁻ l, (Ioi (0 : ℝ)).indicator f l := by
    have h3 := Real.map_volume_mul_left hk.ne'
    rw [abs_of_pos (inv_pos.2 hk)] at h3
    rw [← lintegral_map (hf.indicator measurableSet_Ioi) (measurable_const_mul k), h3, lintegral_smul_measure, smul_eq_mul]
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul,
    lintegral_indicator measurableSet_Ioi]

/-- Total length and relative length as coordinates of a split. -/
theorem lintegral_polar {F : Split → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in positiveSplits, F z = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ∫⁻ t in Ioo (0 : ℝ) 1, F (s * t, s * (1 - t)) := by
  have e0 : positiveSplits = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := rfl
  have mG : Measurable fun q : ℝ × ℝ => {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => F (q.2, q.1 - q.2)) q :=
    (hF.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst))
  have h1 : ∫⁻ z in positiveSplits, F z = ∫⁻ x, ∫⁻ s, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => F (q.2, q.1 - q.2)) (s, x) := by
    rw [e0, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_sub_right_eq_self _ x]
      refine lintegral_congr fun s => ?_
      by_cases hs : x < s
      · rw [indicator_of_mem (show s - x ∈ Ioi (0 : ℝ) from sub_pos.2 hs),
          indicator_of_mem (show (s, x) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from ⟨hx, hs⟩)]
      · rw [indicator_of_notMem (show s - x ∉ Ioi (0 : ℝ) from fun h => hs (sub_pos.1 h)),
          indicator_of_notMem (show (s, x) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from fun h => hs h.2)]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      symm
      refine (lintegral_congr fun s => ?_).trans lintegral_zero
      exact indicator_of_notMem (fun h => hx h.1) _
  rw [h1, lintegral_lintegral_swap (f := fun x s => {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => F (q.2, q.1 - q.2)) (s, x)) (mG.comp measurable_swap).aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  by_cases hs : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
    have mg : Measurable fun x : ℝ => (Ioo 0 s).indicator (fun x => F (x, s - x)) x :=
      (hF.comp (measurable_id.prodMk (measurable_const.sub measurable_id))).indicator measurableSet_Ioo
    have h2 : ∫⁻ x, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => F (q.2, q.1 - q.2)) (s, x) =
        ∫⁻ x in Ioi (0 : ℝ), (Ioo 0 s).indicator (fun x => F (x, s - x)) x := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      by_cases hx : 0 < x ∧ x < s
      · rw [indicator_of_mem (show (s, x) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from hx), indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx.1),
          indicator_of_mem (show x ∈ Ioo 0 s from hx)]
      · rw [indicator_of_notMem (show (s, x) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from hx)]
        symm
        by_cases h0 : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem h0, indicator_of_notMem (show x ∉ Ioo 0 s from hx)]
        · rw [indicator_of_notMem h0]
    rw [h2, lintegral_scale hs mg]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1),
        indicator_of_mem (show s * t ∈ Ioo 0 s from ⟨mul_pos hs ht.1, mul_lt_of_lt_one_right hs ht.2⟩), mul_one_sub]
    · rw [indicator_of_notMem ht]
      by_cases h0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h0]
        exact indicator_of_notMem (fun h => ht ⟨h0, lt_of_mul_lt_mul_left (by simpa using h.2) hs.le⟩) _
      · rw [indicator_of_notMem h0]
  · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h => hs (h.1.trans h.2)) _

/-! ### One length -/

variable {γ : ℝ}

theorem J_polar (γ : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) : S05.J γ (s * t, s * (1 - t)) = prescribedTargetLaw γ s t := by
  have h3 : total (s * t, s * (1 - t)) = s := by unfold total; ring
  show prescribedTargetLaw γ (total (s * t, s * (1 - t))) (s * t / total (s * t, s * (1 - t))) = _
  rw [h3, mul_div_cancel_left₀ _ hs.ne']

theorem strip_kernel (hγ : S04.Subcritical γ) {s : ℝ} (hs : 0 < s) {Φ : S04.StripField → ℝ≥0∞} (hΦ : Measurable Φ)
    (hinv : ∀ h t, Φ (P110.tra γ t h) = Φ h) :
    ∫⁻ H, Φ H ∂P110.stripLaw γ s = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ d, Φ (seenFrom γ d) ∂prescribedTargetLaw γ s t := by
  have hd := P91.diskLaw_good hγ hs
  have hP := P101.disk_prob (Or.inl hγ) s
  have good : ∀ᵐ H ∂P110.stripLaw γ s, S04.CircleLength (diskState γ H).2.2 s :=
    ae_of_ae_map (P101.measurable_diskState γ).aemeasurable (by rw [← P110.disk_eq]; exact hd)
  -- the marking identity
  have h1 : ∫⁻ H, Φ H ∂P110.stripLaw γ s = ∫⁻ H, ∫⁻ x, ∫⁻ y, Φ (P110.mk γ H x y) ∂lengthProbability (diskState γ H).2.2
      ∂lengthProbability (diskState γ H).2.2 ∂P110.stripLaw γ s := by
    obtain ⟨F, hF, hFe⟩ := MoT.S33P1.exists_lift (γ := γ) (G := fun h => Φ (toStrip γ h)) (hΦ.comp (P110.measurable_toStrip γ))
      fun h a ha => by rw [P110.strip_dil γ h ha, hinv]
    have hI := P91.marking_identity hγ hs F (fun _ => 1) hF measurable_const (fun _ => ENNReal.one_ne_top) fun _ _ _ => rfl
    simp only [one_mul, hFe] at hI
    rw [P110.half_int, P110.half_int] at hI
    rw [lintegral_congr_ae (good.mono fun H hH => P110.inner_int hγ.2.le hs hΦ hH)]
    refine Eq.trans (lintegral_congr fun H => ?_) hI
    rw [S06P9.toStrip_ofStrip]
  have mΦ : Measurable fun d : MarkedD => Φ (seenFrom γ d) := hΦ.comp (measurable_seenFrom γ)
  -- the twice marked law
  have g1 : Measurable fun d : S04.DiskState => (lengthProbability d.2.2).map fun x => (d, x) := P91.measurable_graph (P91.lenOf id measurable_id)
  have g2 : Measurable fun p : S04.RootedState => (lengthProbability p.1.2.2).map fun y => (p, y) :=
    P91.measurable_graph (P91.lenOf (fun p : S04.RootedState => p.1) measurable_fst)
  have mi : Measurable fun p : S04.RootedState => ∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2 := by
    have e : (fun p : S04.RootedState => ∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2) =
        fun p => ∫⁻ q, Φ (seenFrom γ q) ∂(lengthProbability p.1.2.2).map fun y => (p, y) := funext fun p => (lintegral_map (f := fun q : MarkedD => Φ (seenFrom γ q)) mΦ measurable_prodMk_left).symm
    rw [e]; exact (Measure.measurable_lintegral mΦ).comp g2
  have mj : Measurable fun d : S04.DiskState => ∫⁻ x, ∫⁻ y, Φ (seenFrom γ ((d, x), y)) ∂lengthProbability d.2.2 ∂lengthProbability d.2.2 := by
    have e : (fun d : S04.DiskState => ∫⁻ x, ∫⁻ y, Φ (seenFrom γ ((d, x), y)) ∂lengthProbability d.2.2 ∂lengthProbability d.2.2) =
        fun d => ∫⁻ p, (∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2) ∂(lengthProbability d.2.2).map fun x => (d, x) :=
      funext fun d => (lintegral_map (f := fun p : S04.RootedState => ∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2) mi measurable_prodMk_left).symm
    rw [e]; exact (Measure.measurable_lintegral mi).comp g1
  have h2 : ∫⁻ H, ∫⁻ x, ∫⁻ y, Φ (P110.mk γ H x y) ∂lengthProbability (diskState γ H).2.2 ∂lengthProbability (diskState γ H).2.2 ∂P110.stripLaw γ s =
      ∫⁻ q, Φ (seenFrom γ q) ∂(sampledRootLaw γ s).bind (fun p => (lengthProbability p.1.2.2).map (fun y => (p, y))) := by
    rw [Measure.lintegral_bind g2.aemeasurable mΦ.aemeasurable]
    unfold sampledRootLaw
    have e1 : ∀ p : S04.RootedState, ∫⁻ q, Φ (seenFrom γ q) ∂(lengthProbability p.1.2.2).map (fun y => (p, y)) =
        ∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2 := fun p => lintegral_map (f := fun q : MarkedD => Φ (seenFrom γ q)) mΦ measurable_prodMk_left
    simp only [e1]
    rw [Measure.lintegral_bind g1.aemeasurable mi.aemeasurable, P110.disk_eq,
      lintegral_map (f := fun d : S04.DiskState => ∫⁻ p, (∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2) ∂(lengthProbability d.2.2).map fun x => (d, x))
        ((Measure.measurable_lintegral mi).comp g1) (P101.measurable_diskState γ)]
    refine lintegral_congr fun H => ?_
    exact (lintegral_map (f := fun p : S04.RootedState => ∫⁻ y, Φ (seenFrom γ (p, y)) ∂lengthProbability p.1.2.2) mi measurable_prodMk_left).symm
  rw [h1, h2, P91.tonelli hs hd]
  refine Measure.lintegral_bind ?_ mΦ.aemeasurable
  refine Measurable.aemeasurable ?_
  have hJ := P101.measurable_J (Or.inl hγ)
  rw [show prescribedTargetLaw γ s = S05.J γ ∘ fun t : ℝ => ((s * t, s * (1 - t)) : Split) from funext fun t => (J_polar γ hs t).symm]
  exact hJ.comp (by fun_prop)

/-- Null sets of all disk laws are null for the quotient. -/
theorem quotient_null (h : Subcritical γ) {N : Set S04.StripField} (hN : MeasurableSet N) (h0 : ∀ s, P110.stripLaw γ s N = 0) :
    ∀ᵐ l ∂diskQuotient γ, liftField l ∉ N := by
  have hγ := P105.sub04 h
  have h2 : γ ∈ Ioo (0 : ℝ) 2 := ⟨h.1, h.2.2⟩
  obtain ⟨C, hC, mD, hD⟩ := GEN.diskField_disintegration h2 (W := 2) (by nlinarith [h2.1, h2.2]) (by have := h2.1; nlinarith)
  have hk : 0 < P91.rawLen γ 1 := P91.rawLen_pos hγ one_pos
  have mT : MeasurableSet (toStrip γ ⁻¹' N) := P110.measurable_toStrip γ hN
  have z : ∀ l, diskAt γ 2 l (toStrip γ ⁻¹' N) = 0 := fun l => by
    have h1 : l = P91.rawLen γ (l / P91.rawLen γ 1) := by
      have e : ∀ s, P91.rawLen γ s = P91.rawLen γ 1 * s := fun s => by simp only [P91.rawLen]; ring
      rw [e (l / _)]; field_simp
    rw [h1, ← P91.half_law hγ, P110.half_eq, Measure.map_apply (P91.measurable_ofStrip γ) mT]
    refine (congrArg _ ?_).trans (h0 (l / P91.rawLen γ 1))
    ext H
    show toStrip γ (ofStrip γ H) ∈ N ↔ _
    rw [S06P9.toStrip_ofStrip]
  have h3 : ∀ᵐ g ∂(diskQuotient γ).map (P105.halfOf γ), toStrip γ g ∉ N := by
    rw [P105.quotient_half h, hD]
    refine Measure.ae_smul_measure ?_ _
    rw [ae_iff]
    simp only [not_not]
    change Measure.bind _ _ (toStrip γ ⁻¹' N) = 0
    rw [Measure.bind_apply mT (mD.mono_ac (withDensity_absolutelyContinuous _ _))]
    simp only [z, lintegral_zero]
  filter_upwards [ae_of_ae_map (P105.meas_halfOf γ).aemeasurable h3] with l hl
  rwa [show toStrip γ (P105.halfOf γ l) = liftField l from S06P9.toStrip_ofStrip γ (liftField l)] at hl

/-- **The strip quotient and the kernel `J`.** -/
theorem quotient_kernel (h : Subcritical γ) : ∃ C : ℝ, 0 < C ∧ ∀ Φ : S04.StripField → ℝ≥0∞, Measurable Φ →
    ∫⁻ l, Φ (liftField l) ∂diskQuotient γ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C * s ^ (-index γ)) * ∫⁻ H, Φ H ∂P110.stripLaw γ s ∧
    ((∀ h t, Φ (P110.tra γ t h) = Φ h) →
    ∫⁻ l, Φ (liftField l) ∂diskQuotient γ = ∫⁻ z, ∫⁻ d, Φ (seenFrom γ d) ∂S05.J γ z ∂splitIntensity γ C) := by
  have hγ := P105.sub04 h
  have h2 : γ ∈ Ioo (0 : ℝ) 2 := ⟨h.1, h.2.2⟩
  have hr := P105.zip_range h
  obtain ⟨C, hC, mD, hD⟩ := GEN.diskField_disintegration h2 (W := 2) (by nlinarith [h2.1, h2.2]) (by have := h2.1; nlinarith)
  set a : ℝ := drift γ
  have ha : 0 < a := P105.drift_pos h
  set k : ℝ := P91.rawLen γ 1
  have hk : 0 < k := P91.rawLen_pos hγ one_pos
  have ek : ∀ s, P91.rawLen γ s = k * s := fun s => by simp only [k, P91.rawLen]; ring
  have ew : wedgeDrift γ 2 = a := P105.wedge_drift h2.1
  have ei : -1 - 2 * a / γ = -index γ := by
    have := h2.1.ne'
    simp only [a, drift, index, kappa]; field_simp; ring
  refine ⟨a * k * C * k ^ (-index γ), by positivity, fun Φ hΦ => ?_⟩
  set b : ℝ := index γ
  have mT : Measurable fun g : HField => Φ (toStrip γ g) := hΦ.comp (P110.measurable_toStrip γ)
  have mfield : Measurable fun p : ℝ × S04.StripNoise => S04.diskField γ p.1 p.2 := (P101.measurable_state γ).fst
  have := P101.shape_prob (Or.inl hγ)
  set Ψ : ℝ → ℝ≥0∞ := fun l => ∫⁻ ω, Φ (S04.diskField γ (l / k) ω) ∂S04.shapeLaw γ with hΨ
  have mΨ : Measurable Ψ := by
    have h1 : Measurable fun p : ℝ × S04.StripNoise => Φ (S04.diskField γ (p.1 / k) p.2) :=
      hΦ.comp (mfield.comp ((measurable_fst.div_const k).prodMk measurable_snd))
    exact h1.lintegral_prod_right'
  have eΨ1 : ∀ s, Ψ (k * s) = ∫⁻ H, Φ H ∂P110.stripLaw γ s := fun s => by
    unfold P110.stripLaw
    rw [lintegral_map hΦ (P110.measurable_field γ s)]
    simp only [hΨ, mul_div_cancel_left₀ _ hk.ne']
  have eΨ2 : ∀ l, ∫⁻ g, Φ (toStrip γ g) ∂diskAt γ 2 l = Ψ l := fun l => by
    have h1 : l = k * (l / k) := by field_simp
    conv_rhs => rw [h1]
    rw [eΨ1]
    conv_lhs => rw [h1, ← ek, ← P91.half_law hγ, P110.half_int]
    exact lintegral_congr fun H => by rw [S06P9.toStrip_ofStrip]
  -- the left side
  have hL : ∫⁻ l, Φ (liftField l) ∂diskQuotient γ = ENNReal.ofReal a * ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (C * l ^ (-b)) * Ψ l := by
    have h1 : ∫⁻ l, Φ (liftField l) ∂diskQuotient γ = ∫⁻ g, Φ (toStrip γ g) ∂(diskQuotient γ).map (P105.halfOf γ) := by
      rw [lintegral_map mT (P105.meas_halfOf γ)]
      exact lintegral_congr fun l => congrArg Φ (S06P9.toStrip_ofStrip γ (liftField l)).symm
    rw [h1, P105.quotient_half h, lintegral_smul_measure, smul_eq_mul, hD]
    congr 1
    rw [Measure.lintegral_bind (mD.mono_ac (withDensity_absolutelyContinuous _ _)) mT.aemeasurable]
    simp only [eΨ2]
    have mρ : Measurable fun l : ℝ => ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ 2 / γ)) :=
      ((measurable_id.pow_const _).const_mul C).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ mρ mΨ]
    refine lintegral_congr fun l => ?_
    simp only [Pi.mul_apply, ew, ei, b]
  have hS : ∫⁻ l, Φ (liftField l) ∂diskQuotient γ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (a * k * C * k ^ (-b) * s ^ (-b)) * ∫⁻ H, Φ H ∂P110.stripLaw γ s := by
    rw [hL, lintegral_scale hk (f := fun l => ENNReal.ofReal (C * l ^ (-b)) * Ψ l) (((measurable_id.pow_const _).const_mul C).ennreal_ofReal.mul mΨ), ← mul_assoc,
      ← ENNReal.ofReal_mul ha.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    simp only [eΨ1]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hk.le hs'.le]
    congr 2
    ring
  refine ⟨hS, fun hinv => ?_⟩
  -- the right side
  have mG : Measurable fun z : Split => ∫⁻ d, Φ (seenFrom γ d) ∂S05.J γ z :=
    (Measure.measurable_lintegral (hΦ.comp (measurable_seenFrom γ))).comp (P101.measurable_J (Or.inl hγ))
  have mt : Measurable fun z : Split => total z := measurable_fst.add measurable_snd
  have mρ : ∀ C' : ℝ, Measurable fun z : Split => ENNReal.ofReal (C' * total z ^ (-1 - b)) := fun C' =>
    ((mt.pow_const _).const_mul C').ennreal_ofReal
  have hR : ∀ C' : ℝ, 0 < C' → ∫⁻ z, ∫⁻ d, Φ (seenFrom γ d) ∂S05.J γ z ∂splitIntensity γ C' =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C' * s ^ (-b)) * ∫⁻ H, Φ H ∂P110.stripLaw γ s := fun C' hC' => by
    unfold splitIntensity
    rw [lintegral_withDensity_eq_lintegral_mul _ (mρ C') mG, lintegral_polar ((mρ C').mul mG)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    have h3 : ∀ t : ℝ, total (s * t, s * (1 - t)) = s := fun t => by unfold total; ring
    simp only [Pi.mul_apply, J_polar γ hs', h3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← strip_kernel hγ hs' hΦ hinv, ← mul_assoc,
      ← ENNReal.ofReal_mul hs'.le]
    congr 2
    rw [show -1 - b = -b - 1 by ring, Real.rpow_sub_one hs'.ne']
    field_simp
  rw [hS, hR _ (by positivity)]

end CriticalFK.P100
#print axioms CriticalFK.P100.strip_kernel
#print axioms CriticalFK.P100.quotient_kernel
