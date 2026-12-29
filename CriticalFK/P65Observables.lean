import CriticalFK.P65NormalizedArea

/-! Borel tests of the area-normalized marked sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

theorem chg_shift (γ : ℝ) {U V : Window} {ψ : ℂ → ℂ}
    (hψ : MoT.Conf ψ V U) (h : Fld U) (c : ℝ) :
    MoT.chg γ V ψ (shift h c) = shift (MoT.chg γ V ψ h) c :=
  MoT.S03S2.chg_add γ hψ h continuousOn_const

theorem areaNormalize_affine {γ : ℝ} {h : PlaneField} (hh : MoT.Anc.AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) :
    areaNormalize γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) =
      MoT.chg γ ⊤ (MoT.Sk03.simil a b) (areaNormalize γ h) := by
  unfold areaNormalize MoT.sphereArea
  rw [area_total_affine hh a b ha, chg_shift γ (MoT.S03J1.conf_top ha b)]

theorem areaNormalize_regular {γ : ℝ} {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h) :
    ∃ H : HMinusOne, localField (QGamma γ) H = areaNormalize γ h := by
  obtain ⟨H, rfl⟩ := hr
  exact P11.localField_shift _ H _

def markedObservable (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField)
    (p : Fin 3 → Sphere) : ℝ≥0∞ :=
  if DistinctMarks p then Φ (subcriticalState γ (areaNormalize γ h, p)) else 0

theorem measurable_markedObservable (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (fun s : SubcriticalSample => markedObservable γ Φ s.1 s.2) :=
  Measurable.ite (measurable_snd P11.measurableSet_distinct)
    (hΦ.comp ((measurable_subcriticalState γ).comp
      (((measurable_areaNormalize γ).comp measurable_fst).prodMk measurable_snd))) measurable_const

theorem distinctMarks_comp_iff (f : Sphere ≃ₜ Sphere) (p : Fin 3 → Sphere) :
    DistinctMarks (fun i => f (p i)) ↔ DistinctMarks p := by
  exact ⟨fun hp i j hij => hp (congrArg f hij), fun hp => f.injective.comp hp⟩

theorem markedObservable_affine {γ : ℝ} (Φ : State → ℝ≥0∞) {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (hh : MoT.Anc.AreaRule γ ⊤ h) (a b : ℂ) (ha : a ≠ 0) (p : Fin 3 → Sphere) :
    markedObservable γ Φ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) p =
      markedObservable γ Φ h (fun i => affineMap a b ha (p i)) := by
  unfold markedObservable
  rw [distinctMarks_comp_iff]
  split_ifs with hp
  · rw [areaNormalize_affine hh a b ha,
      state_affine (areaNormalize_regular hr) a b ha hp]
  · rfl

def endObservable (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ z, markedObservable γ Φ h ![pt 0, z, pole] ∂normalizedArea γ h

def firstObservable (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, markedObservable γ Φ h ![x, z, pole]
    ∂normalizedArea γ h ∂normalizedArea γ h

def lastObservable (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, markedObservable γ Φ h ![x, z, pt 0]
    ∂normalizedArea γ h ∂normalizedArea γ h

def allObservable (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ r, ∫⁻ x, ∫⁻ z, markedObservable γ Φ h ![x, z, r]
    ∂normalizedArea γ h ∂normalizedArea γ h ∂normalizedArea γ h

theorem measurable_triple_map {X : Type*} [MeasurableSpace X]
    {a b c : X → Sphere} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun x => ![a x, b x, c x]) := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  exacts [ha, hb, hc]

theorem measurable_endObservable (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (endObservable γ Φ) := by
  have hm : Measurable (fun q : PlaneField × Sphere =>
      markedObservable γ Φ q.1 ![pt 0, q.2, pole]) :=
    (measurable_markedObservable γ hΦ).comp
      (measurable_fst.prodMk (measurable_triple_map measurable_const measurable_snd measurable_const))
  exact hm.lintegral_kernel_prod_right' (κ := normalizedArea γ)

theorem measurable_twoObservable (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (fun q : PlaneField × Sphere => ∫⁻ x, ∫⁻ z,
      markedObservable γ Φ q.1 ![x, z, q.2]
        ∂normalizedArea γ q.1 ∂normalizedArea γ q.1) := by
  have hm : Measurable (fun q : ((PlaneField × Sphere) × Sphere) × Sphere =>
      markedObservable γ Φ q.1.1.1 ![q.1.2, q.2, q.1.1.2]) :=
    (measurable_markedObservable γ hΦ).comp
      (measurable_fst.fst.fst.prodMk
        (measurable_triple_map measurable_fst.snd measurable_snd measurable_fst.fst.snd))
  have hm1 : Measurable (fun q : (PlaneField × Sphere) × Sphere =>
      ∫⁻ z, markedObservable γ Φ q.1.1 ![q.2, z, q.1.2] ∂normalizedArea γ q.1.1) := by
    simpa only [Kernel.comap_apply] using hm.lintegral_kernel_prod_right'
      (κ := (normalizedArea γ).comap (fun q : (PlaneField × Sphere) × Sphere => q.1.1)
        measurable_fst.fst)
  simpa only [Kernel.comap_apply] using hm1.lintegral_kernel_prod_right'
    (κ := (normalizedArea γ).comap Prod.fst measurable_fst)

theorem measurable_firstObservable (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (firstObservable γ Φ) := by
  have hm : Measurable (fun h : PlaneField => (h, pole)) := measurable_id.prodMk measurable_const
  unfold firstObservable
  convert (measurable_twoObservable γ hΦ).comp hm using 1
  rfl

theorem measurable_lastObservable (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (lastObservable γ Φ) := by
  have hm : Measurable (fun h : PlaneField => (h, pt 0)) := measurable_id.prodMk measurable_const
  unfold lastObservable
  convert (measurable_twoObservable γ hΦ).comp hm using 1
  rfl

theorem measurable_allObservable (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (allObservable γ Φ) := by
  exact (measurable_twoObservable γ hΦ).lintegral_kernel_prod_right' (κ := normalizedArea γ)

end CriticalFK.P65
