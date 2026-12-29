import CriticalFK.P941Cut
import CriticalFK.P941Track
import CriticalFK.P616Gaps

/-! P941, part 7: the mean over the roots of a continuous test converges along the disks. The root of the disk is `c` times the root of the sphere, with the
same length label (`val_seen`); then `RimLimit` and bounded convergence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem one_circle : (1 : ℂ) ∈ S04.boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp

theorem root_edge {r : ℝ} {U A : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r U A p a) : p ∈ A := by
  rw [← ha.edge, ← ha.root]; exact mem_image_of_mem a one_circle

theorem val_seen {K : ℝ} {c : ℂ} {x : Core} {y : Ball} {L : Loop} {Φ : Rim × Core → ℝ≥0∞} (S : Seen K c x y) (hs : L.IsSimple)
    (h0 : S08.surroundsZero L) (hd : L.trace ⊆ S43.disk (Real.exp K))
    (hh : ∀ p ∈ flat L.trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 L p O I) {r : Rec deletedPlane} (er : r.1 = (y, L)) (vr : Valid pole r)
    {v : ℝ≥0∞} (hv : Val (W := pWin) (pt 1) Φ (x, mv c L) v) :
    ∃ (g : ℂ → ℝ≥0∞) (B : Set ℂ), Measurable g ∧ (∀ z, g z ≤ 1) ∧ MeasurableSet B ∧
      (∀ z ∈ B, ∃ O I, LoopHole pWin (pt 1) x.1 x.2 (mv c L) z O I ∧ g z = Φ (O, I)) ∧ (∀ᵐ t ∂unitLaw, c * rootAt r t ∈ B) ∧
      v = ∫⁻ t, g (c * rootAt r t) ∂unitLaw := by
  have hc := S.scale.1
  obtain ⟨⟨b, q, O, I⟩, g, B, e, vx, mg, g1, mB, hB, hae, hv⟩ := hv
  obtain rfl : b = (x, mv c L) := e
  have cx := vx.chart
  have hq : q ∈ flat (mv c L).trace := root_edge cx
  rw [mv_trace hc, P723.flat_mul] at hq
  obtain ⟨p, hp, hpq⟩ := hq
  have hp' : c⁻¹ * q ∈ flat L.trace := by
    rw [← hpq]; show c⁻¹ * (c * p) ∈ _
    rwa [inv_mul_cancel_left₀ hc]
  obtain ⟨O', I', H'⟩ := hh _ hp'
  let r' : Rec deletedPlane := ((y, L), c⁻¹ * q, O', I')
  have vr' : Valid pole r' := H'
  obtain ⟨hI, hE⟩ := core_seen S hs h0 hd vx H' cx vr'.chart
  have hroot : ∀ t, rootAt (((x, mv c L), q, O, I) : Rec pWin) t = c * rootAt r' t := fun t => by
    have h1 : label 2 I.1 t ∈ S04.boundaryCircle := P91.label_mem _ one_circle t
    refine (hE (Or.inr h1)).trans ?_
    show c * r'.chart (label 2 I.1 t) = c * r'.chart (label 2 I'.1 t)
    rw [show I.1 = I'.1 from hI]
  have hW : Kind deletedPlane pole := Or.inr ⟨rfl, rfl⟩
  have mc : Measurable fun p : Base deletedPlane × ℂ => c * p.2 := measurable_snd.const_mul c
  have key : ∀ f : ℂ → ℝ≥0∞, Measurable f → ∫⁻ t, f (c * rootAt r' t) ∂unitLaw = ∫⁻ t, f (c * rootAt r t) ∂unitLaw := fun f hf =>
    mean_congr hW vr' vr (show r'.1 = r.1 from er.symm) (hf.comp mc)
  refine ⟨g, B, mg, g1, mB, hB, ?_, ?_⟩
  · have m1 : Measurable (Bᶜ.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator mB.compl
    have h1 : ∫⁻ t, Bᶜ.indicator (1 : ℂ → ℝ≥0∞) (c * rootAt r t) ∂unitLaw = 0 := by
      rw [← key _ m1]
      refine (lintegral_congr_ae (hae.mono fun t ht => ?_)).trans lintegral_zero
      rw [hroot] at ht
      exact indicator_of_notMem (s := Bᶜ) (fun hn => hn ht) _
    have m3 : Measurable fun t => Bᶜ.indicator (1 : ℂ → ℝ≥0∞) (c * rootAt r t) := m1.comp ((rootAt_cont vr).measurable.const_mul c)
    rw [lintegral_eq_zero_iff m3] at h1
    filter_upwards [h1] with t ht
    by_contra hn
    have h2 : Bᶜ.indicator (1 : ℂ → ℝ≥0∞) (c * rootAt r t) = 0 := ht
    rw [indicator_of_mem hn] at h2
    exact one_ne_zero h2
  · rw [hv, ← key g mg]
    exact lintegral_congr fun t => by rw [hroot]

theorem Probe.val_le (Φ : Probe) (O : Rim) : Φ.val O ≤ 1 := by
  rw [Probe.val, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∏ i, Φ.f i (O.2.1 (Φ.n i) (Φ.φ i)) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (Φ.bd i _).1) fun i _ => (Φ.bd i _).2
  exact mul_le_one₀ (Φ.gbd _).2 (Finset.prod_nonneg fun i _ => (Φ.bd i _).1) h1

/-- The test: a weight and a probe of the outside, a function of the inside. -/
def tst (w : Rim → ℝ≥0∞) (Φ : Probe) (Θ : Core → ℝ≥0∞) (q : Rim × Core) : ℝ≥0∞ := w q.1 * Φ.val q.1 * Θ q.2

theorem tst_le {w : Rim → ℝ≥0∞} {Φ : Probe} {Θ : Core → ℝ≥0∞} (hw : ∀ O, w O ≤ 1) (q : Rim × Core) : tst w Φ Θ q ≤ Θ q.2 :=
  (mul_le_mul_left (mul_le_one' (hw _) (Probe.val_le Φ _)) _).trans (one_mul _).le

theorem val_tendsto (hR : RimLimit) {y : Ball} (hy : y.2.IsSimpleDisjoint) (hU : Unbounded y.2) {L : Loop} (hs : L.IsSimple) (h0 : S08.surroundsZero L)
    (hh : ∀ p ∈ flat L.trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 L p O I) {K : ℕ → ℝ} {c : ℕ → ℂ} {x : ℕ → Core} (hK : Tendsto K atTop atTop)
    (hS : ∀ᶠ j in atTop, Seen (K j) (c j) (x j) y ∧ (x j).2.IsSimpleDisjoint ∧ L.trace ⊆ S43.disk (Real.exp (K j)))
    {w : Rim → ℝ≥0∞} {Φ : Probe} {Θ : Core → ℝ≥0∞} (hΘ : ∀ I, Θ I ≤ 1) {v : ℝ≥0∞} (hv : Val (W := deletedPlane) pole (tst w Φ Θ) (y, L) v)
    {v' : ℕ → ℝ≥0∞} (hv' : ∀ᶠ j in atTop, Val (W := pWin) (pt 1) (tst w Φ Θ) (x j, mv (c j) L) (v' j))
    (h1 : ∀ z O I, LoopHole deletedPlane pole y.1 y.2 L z O I → w O = 1)
    (h1' : ∀ᶠ j in atTop, ∀ z O I, LoopHole pWin (pt 1) (x j).1 (x j).2 (mv (c j) L) z O I → w O = 1) :
    Tendsto v' atTop (𝓝 v) := by
  obtain ⟨r, g, B, er, vr, mg, -, -, hB, hae, rfl⟩ := hv
  obtain ⟨j₀, hj⟩ := eventually_atTop.1 (hS.and (hv'.and h1'))
  have hn : ∀ n, j₀ ≤ n + j₀ := fun n => Nat.le_add_left _ _
  choose g' B' mg' g1' _ hB' hae' hv'' using fun n => val_seen (hj _ (hn n)).1.1 hs h0 (hj _ (hn n)).1.2.2 hh er vr (hj _ (hn n)).2.1
  rw [← tendsto_add_atTop_iff_nat j₀]
  simp only [hv'']
  have mr := (rootAt_cont vr).measurable
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => (mg' n).comp (mr.const_mul _)) (fun n => ae_of_all _ fun t => g1' n _)
    (by rw [lintegral_one]; exact measure_ne_top _ _) ?_
  filter_upwards [hae, ae_all_iff.2 hae'] with t ht ht'
  obtain ⟨O, I, H, hg⟩ := hB _ ht
  choose O' I' H' hg' using fun n => hB' n _ (ht' n)
  have hlim := hR y L (rootAt r t) O I H hy hU (fun n => K (n + j₀)) (fun n => c (n + j₀)) (fun n => x (n + j₀)) (fun n => mv (c (n + j₀)) L) O' I'
    (hK.comp (tendsto_add_atTop_nat j₀)) fun n =>
      ⟨(hj _ (hn n)).1.1, (hj _ (hn n)).1.2.1, mv_trace_turn (hj _ (hn n)).1.1.scale.1, H' n⟩
  obtain ⟨hI, -, hΓ, hF⟩ := hlim
  rw [hg]
  simp only [hg', tst]
  have hval : Tendsto (fun n => Φ.val (O' n)) atTop (𝓝 (Φ.val O)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact ((Φ.gcont.tendsto _).comp hΓ).mul (tendsto_finset_prod _ fun i _ => ((Φ.cont i).tendsto _).comp (hF (Φ.n i) (Φ.φ i) (Φ.pos i)))
  have ht1 : Θ I ≠ ⊤ := ((hΘ I).trans_lt ENNReal.one_lt_top).ne
  rw [h1 _ _ _ H, one_mul]
  refine (ENNReal.Tendsto.mul_const hval (Or.inr ht1)).congr' ?_
  filter_upwards [hI] with n h2
  rw [(hj _ (hn n)).2.2 _ _ _ (H' n), one_mul, h2]

end CriticalFK.P941
