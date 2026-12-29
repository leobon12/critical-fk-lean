import CriticalFK.P57BoundaryConditional

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma raw_pair_integrable {b n T T' : ℝ} (hb : 0 ≤ b)
    (hT : 0 ≤ T) (hnT : n ≤ T) (hT' : 0 ≤ T') (hnT' : n ≤ T')
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k')
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f g : Ω → ℝ × MoT.HalfPath} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    Integrable (fun ω => raw b n k T (f ω) * raw b n k' T' (g ω)) P :=
  (raw_integrable hb hT hnT hk P hf).mul_bdd
    ((measurable_raw b n k' T').comp_aemeasurable hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      change |raw b n k' T' (g ω)| ≤ _
      rw [abs_of_nonneg (raw_nonneg hT' hnT' hk' _)]
      exact raw_bound hb hT' hnT' hk' _)

lemma factorization_kind (hA : S31.A2_BrownianSplitting)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T T' : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hT : n ≤ T) (hT' : n ≤ T')
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : 2 * Real.exp (-n) ≤ ‖x - y‖)
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k') :
    (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) =
      ∫ h, cond b n k T (circle h x n) * cond b n k' T' (circle h y n)
        ∂S01.diskLaw z r := by
  haveI := probability_of_splitting hA ha hx
  obtain ⟨mx, _, _, px⟩ := (splitting hA ha hn).1 _ (real_mem hx)
  obtain ⟨my, _, _, py⟩ := (splitting hA ha hn).1 _ (real_mem hy)
  have mn := (measurable_circle (U := S01.diskWindow z r) x n).prodMk (measurable_circle y n)
  have mm := mn.aemeasurable.prodMk (mx.prodMk my)
  have hl := (splitting hA ha hn).2 _ (real_mem hx) _ (real_mem hy) (by simpa only [real_dist] using hxy)
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  let G (p : (ℝ × ℝ) × (MoT.HalfPath × MoT.HalfPath)) : ℝ :=
    raw b n k T (p.1.1, p.2.1) * raw b n k' T' (p.1.2, p.2.2)
  have mG : Measurable G :=
    ((measurable_raw b n k T).comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      ((measurable_raw b n k' T').comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have iG : Integrable G
      (((S01.diskLaw z r).map (fun h => (circle h x n, circle h y n))).prod
        (brownLaw.prod brownLaw)) :=
    raw_pair_integrable hb (hn0.trans hT) hT (hn0.trans hT') hT' hk hk' _
      (measurable_fst.fst.prodMk measurable_snd.fst).aemeasurable
      (measurable_fst.snd.prodMk measurable_snd.snd).aemeasurable
  calc
    _ = ∫ h, G ((circle h x n, circle h y n), (circlePath x n h, circlePath y n h))
        ∂S01.diskLaw z r := by
      apply integral_congr_ae
      filter_upwards [px, py] with h hpx hpy
      exact congrArg₂ (· * ·) (density_raw hT k h x hpx) (density_raw hT' k' h y hpy)
    _ = ∫ p, G p ∂((S01.diskLaw z r).map
        (fun h => ((circle h x n, circle h y n), (circlePath x n h, circlePath y n h)))) :=
      (integral_map mm mG.aestronglyMeasurable).symm
    _ = ∫ β, ∫ w, G (β, w) ∂brownLaw.prod brownLaw
        ∂(S01.diskLaw z r).map (fun h => (circle h x n, circle h y n)) := by
      simp only [S32.circle, circlePath] at iG ⊢
      rw [hl, integral_prod _ iG]
    _ = ∫ β, cond b n k T β.1 * cond b n k' T' β.2
        ∂(S01.diskLaw z r).map (fun h => (circle h x n, circle h y n)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun β => by
        dsimp only [G]
        rw [integral_prod_mul (fun w => raw b n k T (β.1, w))
          (fun w => raw b n k' T' (β.2, w)), raw_integral hT, raw_integral hT']
    _ = _ := integral_map mn.aemeasurable
      (((measurable_cond hT b k).comp measurable_fst).mul
        ((measurable_cond hT' b k').comp measurable_snd)).aestronglyMeasurable

lemma far_separation {n : ℝ} {x y : ℝ} (h : Real.exp (1 - n) ≤ ‖x - y‖) :
    2 * Real.exp (-n) ≤ ‖x - y‖ := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.exp (-n) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (1 - n) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := h

theorem C1_Factorization_of (hA : CriticalFK.S31.A2_BrownianSplitting) :
    CriticalFK.S32.C1_Factorization := by
  intro z r K t₀ ha b hb n hn x hx y hy hxy δ hδ δ' hδ' T hT T' hT'
  have hk : KindOK (some δ) := fun d hd => by cases hd; exact hδ
  have hk' : KindOK (some δ') := fun d hd => by cases hd; exact hδ'
  have hsh : KindOK none := fun d hd => by cases hd
  exact ⟨factorization_kind hA ha hb.le hn hT hT' hx hy (far_separation hxy) hk hk',
    factorization_kind hA ha hb.le hn hT hT' hx hy (far_separation hxy) hsh hk',
    factorization_kind hA ha hb.le hn hT hT' hx hy (far_separation hxy) hsh hsh⟩

lemma density_pair_integrable (hA : S31.A2_BrownianSplitting)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T T' : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hT : n ≤ T) (hT' : n ≤ T')
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K)
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k') :
    Integrable (fun h => density b n k T h x * density b n k' T' h y)
      (S01.diskLaw z r) := by
  haveI := probability_of_splitting hA ha hx
  obtain ⟨mx, _, _, px⟩ := (splitting hA ha hn).1 _ (real_mem hx)
  obtain ⟨my, _, _, py⟩ := (splitting hA ha hn).1 _ (real_mem hy)
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  apply (raw_pair_integrable hb (hn0.trans hT) hT (hn0.trans hT') hT' hk hk'
    (S01.diskLaw z r) ((measurable_circle x n).aemeasurable.prodMk mx)
      ((measurable_circle y n).aemeasurable.prodMk my)).congr
  filter_upwards [px, py] with h hpx hpy
  exact (congrArg₂ (· * ·) (density_raw hT k h x hpx) (density_raw hT' k' h y hpy)).symm

end CriticalFK.P57.Boundary
