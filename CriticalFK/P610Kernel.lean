import CriticalFK.P610Mean
import CriticalFK.P467Base

/-! P610: the free marked-cell kernel and its positive finite normalizer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

theorem marked_GF : ∀ᵐ p ∂rho 2, ∀ᵐ d ∂S05.J 2 (p.2, p.1), P281.markedVer 2 d ∈ GF := by
  have mI : Measurable (GFᶜ.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator meas_GF.compl
  have h := q3_fun mI fun a ha h => by
    by_cases hh : h ∈ GF
    · rw [indicator_of_notMem (by simpa using (dl_GF ha).2 hh), indicator_of_notMem (by simpa using hh)]
    · rw [indicator_of_mem (show dl a h ∈ GFᶜ from fun h' => hh ((dl_GF ha).1 h')),
        indicator_of_mem (show h ∈ GFᶜ from hh)]; rfl
  have h0 : ∫⁻ h, GFᶜ.indicator (1 : HField → ℝ≥0∞) h ∂D2 = 0 := by
    rw [lintegral_indicator_one meas_GF.compl]; exact ae_iff.1 ae_GF
  have mg := P281.measurable_J (M := fun d => GFᶜ.indicator (1 : HField → ℝ≥0∞) (P281.markedVer 2 d))
    (mI.comp (P281.measurable_markedVer 2))
  have h2 : ∫⁻ p, ∫⁻ d, GFᶜ.indicator (1 : HField → ℝ≥0∞) (P281.markedVer 2 d)
      ∂S05.J 2 (p.2, p.1) ∂rho 2 = 0 := by
    rw [int_two mg, ← h0, h]
    refine setLIntegral_congr_fun P281.quadrant_meas fun p hp => ?_
    show _ * _ = _ * _
    congr 1
    exact lintegral_congr_ae ((marked_lens (quad_swap hp)).mono fun d hd => by simp only [hd.1])
  filter_upwards [(lintegral_eq_zero_iff mg).1 h2] with p hp
  have mV := mI.comp (P281.measurable_markedVer 2)
  filter_upwards [(lintegral_eq_zero_iff mV).1 hp] with d hd
  by_contra hn
  have : GFᶜ.indicator (1 : HField → ℝ≥0∞) (P281.markedVer 2 d) = 0 := hd
  rw [indicator_of_mem (by exact hn)] at this
  exact one_ne_zero this

theorem kd_GF (v : ℝ) : ∀ᵐ q ∂rho 2, ∀ᵐ x ∂kd 2 (heights v v) q, x.1 ∈ GF := by
  have hn : ∀ᵐ h ∂D2.map nrm, h ∈ GF := by
    apply S34J1.ae_map' measurable_nrm
    filter_upwards [ae_GF, ae_G2] with h hf hg
    rw [nrm_eq hg]
    exact (dl_GF (md_pos hg)).2 hf
  have q : Measure.QuasiMeasurePreserving (Prod.fst : Duo → HField)
      ((D2.map nrm).prod (heights v v).law) (D2.map nrm) := Measure.quasiMeasurePreserving_fst
  exact ae_kd (Or.inl rfl) (q.ae hn)

theorem zeroLevel_dd (v : ℝ) (x : Duo) {a : ℝ} (ha : 0 < a) :
    zeroLevel v (dd a x) = dd a (zeroLevel v x) := by
  apply Prod.ext
  · rfl
  exact (dp_aff ha true (-v) x.2).symm

theorem mean_identify (v : ℝ) {f : Duo → ℝ≥0∞} (mf : Measurable f)
    (hi : DuoInvariant ((Prod.fst ⁻¹' GF).indicator f)) :
    ∀ᵐ q ∂rho 2, ∫⁻ x, f (zeroLevel v x) ∂kd 2 (heights v v) q = kernelVersion 0 q f := by
  let f' := (Prod.fst ⁻¹' GF).indicator f
  have mf' : Measurable f' := mf.indicator (measurable_fst meas_GF)
  have inv : DuoInvariant (fun x => f' (zeroLevel v x)) := by
    intro x a ha
    change f' (zeroLevel v (dd a x)) = f' (zeroLevel v x)
    rw [zeroLevel_dd v x ha]
    exact hi (zeroLevel v x) a ha
  filter_upwards [ker_cell v (mf'.comp (measurable_zeroLevel v)) inv,
    kd_GF v, marked_GF, ae_ms (Or.inl rfl : W23 2)] with q he hk hm hq
  calc
    ∫⁻ x, f (zeroLevel v x) ∂kd 2 (heights v v) q =
        ∫⁻ x, f' (zeroLevel v x) ∂kd 2 (heights v v) q :=
      lintegral_congr_ae (hk.mono fun x hx => (indicator_of_mem (show zeroLevel v x ∈ Prod.fst ⁻¹' GF from hx) f).symm)
    _ = cellKernel 0 q f' := he.trans (kernel_zeroLevel v q mf')
    _ = kernelVersion 0 q f' := (kernelVersion_eq 0 hq.1 f').symm
    _ = kernelVersion 0 q f := by
      apply lintegral_congr_ae
      filter_upwards [hm] with d hd
      exact lintegral_congr fun ψ => indicator_of_mem (show (P281.markedVer 2 d, ψ) ∈ Prod.fst ⁻¹' GF from hd) f

theorem marked_mean (v : ℝ) {g : S49.MDuo → ℝ≥0∞} (mg : Measurable g)
    (hi : ∀ x u (a : ℝ), 0 < a → g (S49.dilDuo a x, u / a) = g (x, u)) :
    ∀ᵐ q ∂rho 2, ∫⁻ x, areaMean g (zeroLevel v x) ∂kd 2 (heights v v) q = meanVersion g q :=
  mean_identify v (measurable_areaMean mg) (invariant_safeMean mg hi)

def weight (x : Duo) : ℝ≥0∞ := areaMean (fun p => S49.gauge p.1.1) x

theorem measurable_weight : Measurable weight :=
  measurable_areaMean (measurable_gauge.comp measurable_fst.fst)

theorem weight_eq (x : Duo) : weight x = (1 + area 2 x.1 univ)⁻¹ * area 2 x.1 univ := by
  simp only [weight, areaMean, S49.gauge, S49.mass, lintegral_const, mul_comm]

theorem weight_pos_le {x : Duo} (hx : x.1 ∈ GF) : 0 < weight x ∧ weight x ≤ 1 := by
  have hf : 1 + area 2 x.1 univ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hx.2.2.ne⟩
  have hz : 1 + area 2 x.1 univ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_add_right le_rfl))
  rw [weight_eq]
  refine ⟨pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.inv_ne_zero.2 hf) hx.2.1.ne'), ?_⟩
  calc
    _ ≤ (1 + area 2 x.1 univ)⁻¹ * (1 + area 2 x.1 univ) := by gcongr; exact le_add_left le_rfl
    _ = 1 := ENNReal.inv_mul_cancel hz hf

theorem invariant_weight : DuoInvariant ((Prod.fst ⁻¹' GF).indicator weight) := by
  intro x a ha
  change (Prod.fst ⁻¹' GF).indicator weight (dd a x) = (Prod.fst ⁻¹' GF).indicator weight x
  by_cases hx : x.1 ∈ GF
  · rw [indicator_of_mem (show dd a x ∈ Prod.fst ⁻¹' GF from (dl_GF ha).2 hx),
      indicator_of_mem (show x ∈ Prod.fst ⁻¹' GF from hx), weight_eq, weight_eq,
      dd, mass_dil (good_GA hx.1) ha]
  · rw [indicator_of_notMem (show dd a x ∉ Prod.fst ⁻¹' GF from fun h => hx ((dl_GF ha).1 h)),
      indicator_of_notMem (show x ∉ Prod.fst ⁻¹' GF from hx)]

theorem weight_mean (v : ℝ) : ∀ᵐ q ∂rho 2,
    ∫⁻ x, weight x ∂kd 2 (heights v v) q = meanVersion (fun p => S49.gauge p.1.1) q := by
  filter_upwards [mean_identify v measurable_weight invariant_weight] with q hq
  change (∫⁻ x, weight x ∂kd 2 (heights v v) q) = kernelVersion 0 q weight
  rw [← hq]
  exact lintegral_congr fun x => by simp only [weight_eq, zeroLevel, Prod.fst]

theorem normalizer : ∀ᵐ q ∂rho 2,
    meanVersion (fun p => S49.gauge p.1.1) q ≠ 0 ∧ meanVersion (fun p => S49.gauge p.1.1) q ≠ ⊤ := by
  filter_upwards [weight_mean 0, kd_GF 0] with q he hq
  rw [← he]
  constructor
  · intro hz
    obtain ⟨x, hx, h0⟩ := (hq.and ((lintegral_eq_zero_iff measurable_weight).1 hz)).exists
    exact (weight_pos_le hx).1.ne' h0
  · refine ne_of_lt ((lintegral_mono_ae (hq.mono fun x hx => (weight_pos_le hx).2)).trans_lt ?_)
    simp only [lintegral_one, measure_univ]
    exact ENNReal.one_lt_top

theorem areaMean_refresh (v : ℝ) (g : S49.MDuo → ℝ≥0∞) (x : Duo) :
    areaMean (refreshVersion g) (zeroLevel v x) =
      weight x / meanVersion (fun p => S49.gauge p.1.1) (sideLens 2 x.1) * meanVersion g (sideLens 2 x.1) := by
  simp only [areaMean, refreshVersion, zeroLevel, Prod.fst, S49.gauge, S49.mass,
    lintegral_const, weight_eq, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem refreshed_mean (v : ℝ) (g : S49.MDuo → ℝ≥0∞) : ∀ᵐ q ∂rho 2,
    ∫⁻ x, areaMean (refreshVersion g) (zeroLevel v x) ∂kd 2 (heights v v) q = meanVersion g q := by
  filter_upwards [weight_mean v, normalizer, kd_sl (b := heights v v) (Or.inl rfl)] with q hw hn hq
  calc
    _ = ∫⁻ x, weight x / meanVersion (fun p => S49.gauge p.1.1) q * meanVersion g q
        ∂kd 2 (heights v v) q := lintegral_congr_ae (hq.mono fun x hx => by rw [areaMean_refresh, hx])
    _ = meanVersion g q := by
      rw [← hw]
      exact normalized_mean measurable_weight.aemeasurable (hw ▸ hn.1) (hw ▸ hn.2) _

def withLengths (G : ℝ × ℝ → ℝ≥0∞) (g : S49.MDuo → ℝ≥0∞) (p : S49.MDuo) : ℝ≥0∞ :=
  G (sideLens 2 p.1.1) * g p

theorem measurable_withLengths {G : ℝ × ℝ → ℝ≥0∞} (mG : Measurable G)
    {g : S49.MDuo → ℝ≥0∞} (mg : Measurable g) : Measurable (withLengths G g) :=
  (mG.comp (measurable_sl.comp measurable_fst.fst)).mul mg

theorem areaMean_withLengths {g : S49.MDuo → ℝ≥0∞} (mg : Measurable g)
    (G : ℝ × ℝ → ℝ≥0∞) (x : Duo) :
    areaMean (withLengths G g) x = G (sideLens 2 x.1) * areaMean g x := by
  change (∫⁻ u, G (sideLens 2 x.1) * g (x, u) ∂area 2 x.1) =
    G (sideLens 2 x.1) * ∫⁻ u, g (x, u) ∂area 2 x.1
  exact lintegral_const_mul _ (mg.comp (measurable_const.prodMk measurable_id))

theorem cell_kernel_identity (v : ℝ) {g : S49.MDuo → ℝ≥0∞} (mg : Measurable g)
    (hi : ∀ x u (a : ℝ), 0 < a → g (S49.dilDuo a x, u / a) = g (x, u))
    (G : ℝ × ℝ → ℝ≥0∞) : ∀ᵐ q ∂rho 2,
    ∫⁻ x, areaMean (withLengths G g) (zeroLevel v x) ∂kd 2 (heights v v) q =
      ∫⁻ x, areaMean (withLengths G (refreshVersion g)) (zeroLevel v x) ∂kd 2 (heights v v) q := by
  filter_upwards [marked_mean v mg hi, refreshed_mean v g,
    kd_sl (b := heights v v) (Or.inl rfl)] with q he hf hq
  have key : ∀ {j : S49.MDuo → ℝ≥0∞}, Measurable j →
      ∫⁻ x, areaMean (withLengths G j) (zeroLevel v x) ∂kd 2 (heights v v) q =
        G q * ∫⁻ x, areaMean j (zeroLevel v x) ∂kd 2 (heights v v) q := by
    intro j mj
    calc
      _ = ∫⁻ x, G q * areaMean j (zeroLevel v x) ∂kd 2 (heights v v) q :=
        lintegral_congr_ae (hq.mono fun x hx => by rw [areaMean_withLengths mj]; change G (sideLens 2 x.1) * _ = _; rw [hx])
      _ = _ := lintegral_const_mul _ ((measurable_areaMean mj).comp (measurable_zeroLevel v))
  rw [key mg, key (measurable_refreshVersion mg), he, hf]

end CriticalFK.P610

#print axioms CriticalFK.P610.normalizer
