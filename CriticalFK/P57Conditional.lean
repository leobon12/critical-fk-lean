import CriticalFK.P57Kernels

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma probability_of_splitting (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {x : ℂ} (hx : x ∈ K) : IsProbabilityMeasure (S01.diskLaw z r) := by
  obtain ⟨hm, hl, _⟩ := (hA z r K t₀ ha t₀ le_rfl).1 x hx
  haveI : IsProbabilityMeasure ((S01.diskLaw z r).map (circlePath x t₀)) :=
    hl.symm ▸ inferInstanceAs (IsProbabilityMeasure brownLaw)
  exact Measure.isProbabilityMeasure_of_map hm

lemma starting_future_law (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ n : ℝ} (ha : Admissible z r K t₀)
    (hn : t₀ ≤ n) {x : ℂ} (hx : x ∈ K) :
    (S01.diskLaw z r).map (fun h => (circle h x n, circlePath x n h)) =
      ((S01.diskLaw z r).map (fun h => circle h x n)).prod brownLaw := by
  haveI := probability_of_splitting hA ha hx
  obtain ⟨hm, hl, hi, _⟩ := (hA z r K t₀ ha n hn).1 x hx
  have hi' : IndepFun (fun h : Fld (S01.diskWindow z r) => circle h x n)
      (circlePath x n) (S01.diskLaw z r) :=
    (hi.comp measurable_id (measurable_pi_apply (⟨n, hn, le_rfl⟩ : Icc t₀ n))).symm
  exact (hi'.map_prod_eq_prod_map_map (measurable_circle x n).aemeasurable hm).trans
    (congrArg (fun ν => ((S01.diskLaw z r).map (fun h => circle h x n)).prod ν) hl)

lemma integral_split_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {W : Ω → MoT.HalfPath}
    (mX : AEMeasurable X P) (mW : AEMeasurable W P)
    (hLaw : P.map (fun ω => (X ω, W ω)) = (P.map X).prod brownLaw)
    {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {F : ℝ → ℝ}
    (mF : Measurable F) (hF : ∀ β, |F β| ≤ 1) :
    (∫ ω, F (X ω) * raw b n k T (X ω, W ω) ∂P) =
      ∫ ω, F (X ω) * cond b n k T (X ω) ∂P := by
  have mf : Measurable (fun p : ℝ × MoT.HalfPath => F p.1 * raw b n k T p) :=
    (mF.comp measurable_fst).mul (measurable_raw b n k T)
  have hi : Integrable (fun p : ℝ × MoT.HalfPath => F p.1 * raw b n k T p)
      ((P.map X).prod brownLaw) :=
    (raw_integrable hb hT hnT hk _ measurable_id.aemeasurable).bdd_mul
      (mF.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hF p.1)
  calc
    _ = ∫ p, F p.1 * raw b n k T p ∂P.map (fun ω => (X ω, W ω)) :=
      (integral_map (mX.prodMk mW) mf.aestronglyMeasurable).symm
    _ = ∫ β, ∫ w, F β * raw b n k T (β, w) ∂brownLaw ∂P.map X := by
      rw [hLaw, integral_prod _ hi]
    _ = ∫ β, F β * cond b n k T β ∂P.map X := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun β => by
        change (∫ w, F β * raw b n k T (β, w) ∂brownLaw) = _
        rw [integral_const_mul, raw_integral hnT]
    _ = _ := integral_map mX (mF.mul (measurable_cond hnT b k)).aestronglyMeasurable

lemma conditional_kind (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {x : ℂ} (hx : x ∈ K)
    {F : ℝ → ℝ} (mF : Measurable F) (hF : ∀ β, |F β| ≤ 1) :
    (∫ h, F (circle h x n) * density b n k T h x ∂S01.diskLaw z r) =
      ∫ h, F (circle h x n) * cond b n k T (circle h x n) ∂S01.diskLaw z r := by
  haveI := probability_of_splitting hA ha hx
  obtain ⟨hm, _, _, hp⟩ := (hA z r K t₀ ha n hn).1 x hx
  have hT0 : 0 ≤ T := le_trans (by linarith [ha.2.2.2.1]) (hn.trans hT)
  calc
    _ = ∫ h, F (circle h x n) * raw b n k T (circle h x n, circlePath x n h)
        ∂S01.diskLaw z r := by
      apply integral_congr_ae
      filter_upwards [hp] with h hh
      rw [density_raw hT k h x hh]
    _ = _ := integral_split_raw (measurable_circle x n).aemeasurable hm
      (starting_future_law hA ha hn hx) hb hT0 hT hk mF hF

theorem C1_Conditional_of (hA : CriticalFK.S31.A2_BrownianSplitting) :
    CriticalFK.S31.C1_Conditional := by
  intro z r K t₀ ha b hb n hn T hT δ hδ x hx F mF hF
  exact ⟨conditional_kind hA ha hb.le hn hT (k := some δ)
      (fun d hd => by cases hd; exact hδ) hx mF hF,
    conditional_kind hA ha hb.le hn hT (k := none) (fun d hd => by cases hd) hx mF hF⟩

lemma density_aemeasurable (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T : ℝ} (hn : t₀ ≤ n) (hT : n ≤ T) (k : Option ℝ) {x : ℂ} (hx : x ∈ K) :
    AEMeasurable (fun h => density b n k T h x) (S01.diskLaw z r) := by
  obtain ⟨hm, _, _, hp⟩ := (hA z r K t₀ ha n hn).1 x hx
  apply ((measurable_raw b n k T).comp_aemeasurable
    ((measurable_circle x n).aemeasurable.prodMk hm)).congr
  filter_upwards [hp] with h hh
  exact (density_raw hT k h x hh).symm

lemma density_integrable (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {x : ℂ} (hx : x ∈ K) :
    Integrable (fun h => density b n k T h x) (S01.diskLaw z r) := by
  haveI := probability_of_splitting hA ha hx
  obtain ⟨hm, _, _, hp⟩ := (hA z r K t₀ ha n hn).1 x hx
  have hT0 : 0 ≤ T := le_trans (by linarith [ha.2.2.2.1]) (hn.trans hT)
  apply (raw_integrable hb hT0 hT hk (S01.diskLaw z r)
    ((measurable_circle x n).aemeasurable.prodMk hm)).congr
  filter_upwards [hp] with h hh
  exact (density_raw hT k h x hh).symm

end CriticalFK.P57
