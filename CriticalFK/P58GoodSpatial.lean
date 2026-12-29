import CriticalFK.P58KilledSpatial
import CriticalFK.P57Kernels

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma circlePath_measurable_version {z : ℂ} {r : ℝ} {K : Set ℂ} {a u : ℝ}
    (ha : Admissible z r K a) (hu : a ≤ u) :
    ∃ W : Fld (S01.diskWindow z r) × ℂ → MoT.HalfPath, Measurable W ∧
      ∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, W (h, x) = circlePath x u h := by
  have hc := (P56.A3_Regularity_of z r ha.1).2 K a ha
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  let Y : ℝ≥0 → Fld (S01.diskWindow z r) × ℂ → ℝ := fun t p =>
    if p.1 ∈ N then 0 else if p.2 ∈ K then circle p.1 p.2 (u + t) - circle p.1 p.2 u else 0
  have mY (t : ℝ≥0) : Measurable (Y t) :=
    Measurable.ite (mN.preimage measurable_fst) measurable_const
      (Measurable.ite (ha.2.1.measurableSet.preimage measurable_snd)
        ((measurable_circle_fixed_time _ _).sub (measurable_circle_fixed_time _ _)) measurable_const)
  have cY (p : Fld (S01.diskWindow z r) × ℂ) : Continuous (fun t => Y t p) := by
    by_cases hp : p.1 ∈ N
    · simpa only [Y, hp, ite_true] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    by_cases hx : p.2 ∈ K
    · have hh : ContinuousOn (fun q : ℂ × ℝ => circle p.1 q.1 q.2) (K ×ˢ Ici a) := by
        by_contra hh
        exact hp (hN hh)
      have cc : Continuous (fun t : ℝ≥0 => circle p.1 p.2 (u + t)) :=
        hh.comp_continuous (continuous_const.prodMk (continuous_const.add NNReal.continuous_coe))
          (fun t => ⟨hx, hu.trans (le_add_of_nonneg_right t.2)⟩)
      simp only [Y, hp, hx, ite_false, ite_true]
      exact continuous_sub.comp (cc.prodMk continuous_const)
    · simpa only [Y, hp, hx, ite_false] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  refine ⟨fun p => MoT.Lev.toC (fun t => Y t p), ?_, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have he : (fun p => MoT.Lev.toC (fun s => Y s p) t) = Y t :=
      funext fun p => MoT.S04L1.toC_apply (cY p) t
    rw [he]
    exact mY t
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp zN] with h hh
    intro x hx
    simp only [Y, hh, hx, ite_false, ite_true, circlePath]

lemma good_density_version {z : ℂ} {r : ℝ} {K : Set ℂ} {a n T : ℝ}
    (ha : Admissible z r K a) (hn : a ≤ n) (hT : n ≤ T)
    (b : ℝ) (k : Option ℝ) :
    ∃ N : Fld (S01.diskWindow z r) × ℂ → ℝ, Measurable N ∧
      (∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, N (h, x) = density b n k T h x) ∧
      (∀ h x, N (h, x) = P57.raw b n k T
        (circle h x n, (Classical.choose (circlePath_measurable_version ha hn)) (h, x))) := by
  let W := Classical.choose (circlePath_measurable_version ha hn)
  have hw := Classical.choose_spec (circlePath_measurable_version ha hn)
  refine ⟨fun p => P57.raw b n k T (circle p.1 p.2 n, W p),
    (P57.measurable_raw b n k T).comp ((measurable_circle_fixed_time _ _).prodMk hw.1), ?_,
    fun _ _ => rfl⟩
  filter_upwards [hw.2, circlePath_simultaneous ha hn] with h hh hp
  intro x hx
  dsimp only [W]
  rw [hh x hx]
  exact (P57.density_raw hT k h x (hp x hx)).symm

lemma good_spatial_integrable {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ}
    (ha : Admissible z r K a) {b n T : ℝ} (hb : 0 ≤ b) (hn : a ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ => f p.2 * density b n k T p.1 p.2)
      ((S01.diskLaw z r).prod volume) := by
  obtain ⟨N, mN, hN, _⟩ := good_density_version ha hn hT b k
  have hm : AEMeasurable (fun p : Fld (S01.diskWindow z r) × ℂ => f p.2 * density b n k T p.1 p.2)
      ((S01.diskLaw z r).prod volume) := by
    apply ((f.continuous.measurable.comp measurable_snd).mul mN).aemeasurable.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN] with p hp
    dsimp only [Pi.mul_apply, Function.comp_def]
    by_cases hx : p.2 ∈ K
    · rw [hp p.2 hx]
    · simp [test_eq_zero hf hx]
  have hT0 : 0 ≤ T := le_trans (by linarith [ha.2.2.2.1]) (hn.trans hT)
  let C := (4 * Real.exp (2 * b) * (1 + Real.sqrt T)) * Real.exp (2 * T - barrier T / 2)
  apply spatial_integrable_of_bound ha.2.1 hf hm.aestronglyMeasurable (show 0 ≤ C by dsimp [C]; positivity)
  intro h x _
  cases k with
  | none =>
    have hh := P57.goodSHDensity_bounds hb hT0 hT h x
    refine ⟨hh.1, hh.2.trans ?_⟩
    dsimp [C]
    have h1 : 0 ≤ 4 * Real.exp (2 * b) * Real.exp (2 * T - barrier T / 2) := by positivity
    nlinarith [mul_nonneg h1 (Real.sqrt_nonneg T)]
  | some δ =>
    have hh := P57.goodDensity_bounds hb hT0 hT (hk δ rfl) h x
    refine ⟨hh.1, hh.2.trans ?_⟩
    dsimp [C]
    have h1 : 0 ≤ 4 * Real.exp (2 * b) * Real.exp (2 * T - barrier T / 2) := by positivity
    nlinarith [mul_nonneg h1 (Real.sqrt_nonneg T)]

end CriticalFK.P58
