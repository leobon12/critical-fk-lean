import CriticalFK.P1831Settled
import CriticalFK.P704Removal

/-! P1831, after P704Removal, for the repaired history. A settled variable is independent of every readable one given the label. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704

private theorem one_side' {O : Type} {m m0 : MeasurableSpace O} (hm : m ≤ m0) (μ : Measure O) [IsProbabilityMeasure μ]
    {h p : O → ℝ} (hh : Integrable h μ) (hp : StronglyMeasurable[m] p) (hb : ∀ v, 0 ≤ p v ∧ p v ≤ 1) {ε : ℝ}
    (hs : ∀ S, MeasurableSet[m] S → ∫ ω in S, h ω ∂μ ≤ ε) : ∫ ω, p ω * h ω ∂μ ≤ ε := by
  have hn : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ 1 := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]; exact (hb _).2
  have hc : Integrable (μ[h|m]) μ := integrable_condExp
  have e : ∫ ω, p ω * h ω ∂μ = ∫ ω, p ω * (μ[h|m]) ω ∂μ := by
    rw [← integral_condExp hm]
    exact integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hm hp hh 1 hn)
  have hS : MeasurableSet[m] {ω | 0 < (μ[h|m]) ω} :=
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := h)).measurable measurableSet_Ioi
  rw [e]
  calc ∫ ω, p ω * (μ[h|m]) ω ∂μ ≤ ∫ ω, {ω | 0 < (μ[h|m]) ω}.indicator (μ[h|m]) ω ∂μ := by
        refine integral_mono (hc.bdd_mul (c := 1) (hp.mono hm).aestronglyMeasurable hn) (hc.indicator (hm _ hS)) fun ω => ?_
        by_cases h0 : 0 < (μ[h|m]) ω
        · rw [indicator_of_mem (show ω ∈ {ω | 0 < (μ[h|m]) ω} from h0)]
          exact mul_le_of_le_one_left h0.le (hb ω).2
        · rw [indicator_of_notMem (show ω ∉ {ω | 0 < (μ[h|m]) ω} from h0)]
          exact mul_nonpos_of_nonneg_of_nonpos (hb ω).1 (not_lt.1 h0)
    _ = ∫ ω in {ω | 0 < (μ[h|m]) ω}, h ω ∂μ := by rw [integral_indicator (hm _ hS), setIntegral_condExp hm hh hS]
    _ ≤ ε := hs _ hS

section General
variable {O L : Type} [MeasurableSpace O] [MeasurableSpace L] (μ : Measure O) [IsProbabilityMeasure μ]

private theorem one_side {l : O → L} (hl : Measurable l) {h : O → ℝ} (hh : Integrable h μ) {φ : L → ℝ} (hφ : Measurable φ)
    (hb : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {ε : ℝ} (hs : ∀ C, MeasurableSet C → ∫ ω in l ⁻¹' C, h ω ∂μ ≤ ε) :
    ∫ ω, φ (l ω) * h ω ∂μ ≤ ε :=
  one_side' hl.comap_le μ hh (hφ.comp (comap_measurable l)).stronglyMeasurable (fun ω => hb _) fun S hS => by
    obtain ⟨C, hC, rfl⟩ := hS; exact hs C hC

private theorem two_sides {l : O → L} (hl : Measurable l) {h : O → ℝ} (hh : Integrable h μ) {φ : L → ℝ} (hφ : Measurable φ)
    (hb : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {ε : ℝ} (hs : ∀ C, MeasurableSet C → |∫ ω in l ⁻¹' C, h ω ∂μ| ≤ ε) :
    |∫ ω, φ (l ω) * h ω ∂μ| ≤ ε := by
  refine abs_le.2 ⟨?_, one_side μ hl hh hφ hb fun C hC => (abs_le.1 (hs C hC)).2⟩
  have := one_side μ hl hh.neg hφ hb (ε := ε) fun C hC => by
    simp only [Pi.neg_apply, integral_neg]; linarith [(abs_le.1 (hs C hC)).1]
  simp only [Pi.neg_apply, mul_neg, integral_neg] at this
  linarith

/-- Changing the domain of integration. -/
private theorem change_domain {h : O → ℝ} (hh : AEStronglyMeasurable h μ) (hb : ∀ ω, |h ω| ≤ 1) {S R : Set O}
    (hS : NullMeasurableSet S μ) (hR : NullMeasurableSet R μ) {δ : ℝ} (hδ : 0 ≤ δ) (hd : μ (symmDiff S R) ≤ ENNReal.ofReal δ) :
    |∫ ω in S, h ω ∂μ - ∫ ω in R, h ω ∂μ| ≤ δ := by
  have hi : Integrable h μ := Integrable.of_bound hh 1 (Eventually.of_forall hb)
  rw [← integral_indicator₀ hS, ← integral_indicator₀ hR,
    ← integral_sub (hi.indicator₀ hS) (hi.indicator₀ hR)]
  have hSR : NullMeasurableSet (symmDiff S R) μ := (hS.diff hR).union (hR.diff hS)
  calc |∫ ω, (S.indicator h ω - R.indicator h ω) ∂μ| ≤ ∫ ω, |S.indicator h ω - R.indicator h ω| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (symmDiff S R).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
        refine integral_mono ((hi.indicator₀ hS).sub (hi.indicator₀ hR)).abs ((integrable_const 1).indicator₀ hSR) fun ω => ?_
        have := hb ω
        by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ R <;> simp [h1, h2, Set.mem_symmDiff, this, indicator]
    _ = μ.real (symmDiff S R) := by rw [integral_indicator₀ hSR]; simp
    _ ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ hd

end General

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- A settled event is replaced by a function of the label, in the mean over every readable event. -/
theorem settled_bound [IsProbabilityMeasure x.primary.law] (hb : ∀ j, Measurable (bare x j))
    {l : Ω → Label} (hle : l = label .marks x) (hl : Measurable l) (hlr : Measurable[readSpace x] l) (hG : SamplerAt x l)
    {A : Set Ω} (hA : MeasurableSet A) (h : SettledSet x A) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Label → ℝ, Measurable ψ ∧ (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) ∧ ∀ S, NullMeasurableSet S x.primary.law → ReadSet x S →
      |∫ ω in S, (A.indicator (fun _ => (1 : ℝ)) ω - ψ (l ω)) ∂x.primary.law| ≤ ε := by
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨c, G, hc, hf, hT, hj1⟩ := h (ε / 4) hd
  rw [← hle] at hj1
  choose hGm ψ hψ hψb hj2 using fun i => hG (G i) (hT i)
  let F := hf.toFinset
  have hF (v : Label) : c v ∈ F := hf.mem_toFinset.2 (mem_range_self v)
  let Ψ : Label → ℝ := fun v => ψ (c v) v
  have hΨ : Measurable Ψ := by
    have : Measurable (Function.uncurry fun (v : Label) (i : ℕ) => ψ i v) := measurable_from_prod_countable_left hψ
    exact this.comp (measurable_id.prodMk hc)
  refine ⟨Ψ, hΨ, fun v => hψb _ v, fun S hS hr => ?_⟩
  let δ : ℝ := ε / (4 * (F.card + 1))
  have hδ : 0 < δ := by positivity
  let E (i : ℕ) : Set Ω := l ⁻¹' (c ⁻¹' {i})
  have hE (i : ℕ) : MeasurableSet (E i) := hl (hc (measurableSet_singleton i))
  have hSE (i : ℕ) : NullMeasurableSet (S ∩ E i) x.primary.law ∧ ReadSet x (S ∩ E i) :=
    @MeasurableSet.inter Ω (readSpace x) _ _ ⟨hS, hr⟩ (hlr (hc (measurableSet_singleton i)))
  obtain ⟨j, hj1, hj2⟩ := (hj1.and ((Finset.eventually_all F).2 fun i _ => (hj2 i δ hδ).and ((hSE i).2 δ hδ))).exists
  have hprob : IsProbabilityMeasure (pooledLaw x) := by unfold pooledLaw; infer_instance
  have q : Measure.QuasiMeasurePreserving Prod.fst (pooledLaw x) x.primary.law := Measure.quasiMeasurePreserving_fst
  have hmap : x.primary.law = (pooledLaw x).map Prod.fst := by rw [pooledLaw, Measure.map_fst_prod]; simp
  have hi1 (ω : Ω) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) ω ∧ A.indicator (fun _ => (1 : ℝ)) ω ≤ 1 := by
    by_cases h : ω ∈ A <;> simp [h]
  let k : Ω → ℝ := fun ω => A.indicator (fun _ => (1 : ℝ)) ω - Ψ (l ω)
  have hkm : Measurable k := (measurable_const.indicator hA).sub (hΨ.comp hl)
  let g (i : ℕ) (p : Ω × Pool) : ℝ := G i (historyAt x j p) - ψ i (l p.1)
  have hgm (i : ℕ) : AEStronglyMeasurable (g i) (pooledLaw x) :=
    ((hGm i j).sub (((hψ i).comp hl).comp measurable_fst).aemeasurable).aestronglyMeasurable
  have hgb (i : ℕ) (p) : |g i p| ≤ 1 := by
    have := hψb i (l p.1); have := (hT i).2 (historyAt x j p); exact abs_le.2 ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  have hgi (i : ℕ) : Integrable (g i) (pooledLaw x) := Integrable.of_bound (hgm i) 1 (Eventually.of_forall (hgb i))
  let R (i : ℕ) : Set (Ω × Pool) := Prod.fst ⁻¹' (S ∩ E i)
  have hR (i : ℕ) : NullMeasurableSet (R i) (pooledLaw x) := (hSE i).1.preimage q
  -- one value of the code
  have part (i : ℕ) (hi : i ∈ F) : |∫ p in R i, g i p ∂pooledLaw x| ≤ 2 * δ := by
    obtain ⟨h1, B, hB, hSB⟩ := hj2 i hi
    have h2 := h1 B hB
    have hB' : MeasurableSet {p : Ω × Pool | bare x j p.1 ∈ B} := ((hb j).comp measurable_fst) hB
    have hs : pooledLaw x (symmDiff (R i) {p | bare x j p.1 ∈ B}) ≤ ENNReal.ofReal δ := by
      refine le_trans ?_ hSB
      have := Measure.le_map_apply (μ := pooledLaw x) measurable_fst.aemeasurable (symmDiff (S ∩ E i) (bare x j ⁻¹' B))
      rwa [← hmap] at this
    have h3 := change_domain (pooledLaw x) (hgm i) (hgb i) (hR i) hB'.nullMeasurableSet hδ.le hs
    have := abs_le.1 h2; have := abs_le.1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the difference of the event and its test
  let u : Ω × Pool → ℝ := fun p => A.indicator (fun _ => (1 : ℝ)) p.1 - G (c (l p.1)) (historyAt x j p)
  have dec (p : Ω × Pool) : k p.1 = u p + ∑ i ∈ F, (Prod.fst ⁻¹' E i).indicator (g i) p := by
    rw [Finset.sum_eq_single (c (l p.1))]
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' E (c (l p.1)) from rfl)]; simp only [k, u, g, Ψ]; ring
    · intro i _ hi; rw [indicator_of_notMem]; exact fun h : c (l p.1) = i => hi h.symm
    · intro h; exact absurd (hF _) h
  have hsum : Integrable (fun p => ∑ i ∈ F, (Prod.fst ⁻¹' E i).indicator (g i) p) (pooledLaw x) :=
    integrable_finsetSum _ fun i _ => (hgi i).indicator (measurable_fst (hE i))
  have hki : Integrable (fun p : Ω × Pool => k p.1) (pooledLaw x) :=
    Integrable.of_bound (hkm.comp measurable_fst).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      have := hi1 p.1; have := hψb (c (l p.1)) (l p.1); exact abs_le.2 ⟨by simp only [k, Ψ]; linarith, by simp only [k, Ψ]; linarith⟩)
  have hue : u = fun p => k p.1 - ∑ i ∈ F, (Prod.fst ⁻¹' E i).indicator (g i) p := funext fun p => by rw [dec p]; ring
  have hui : Integrable u (pooledLaw x) := hue ▸ hki.sub hsum
  have hub (p : Ω × Pool) : |u p| ≤ 1 := by
    have := hi1 p.1; have := (hT (c (l p.1))).2 (historyAt x j p)
    exact abs_le.2 ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  have hSp : NullMeasurableSet (Prod.fst ⁻¹' S : Set (Ω × Pool)) (pooledLaw x) := hS.preimage q
  have h4 : |∫ p in Prod.fst ⁻¹' S, u p ∂pooledLaw x| ≤ ε / 4 + ε / 4 := by
    have hN : NullMeasurableSet {p | ε / 4 < |u p|} (pooledLaw x) :=
      nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hui.aemeasurable)
    calc |∫ p in Prod.fst ⁻¹' S, u p ∂pooledLaw x| ≤ ∫ p in Prod.fst ⁻¹' S, |u p| ∂pooledLaw x := abs_integral_le_integral_abs
      _ ≤ ∫ p, |u p| ∂pooledLaw x := setIntegral_le_integral hui.abs (Eventually.of_forall fun p => abs_nonneg _)
      _ ≤ ∫ p, (ε / 4 + {p | ε / 4 < |u p|}.indicator (fun _ => (1 : ℝ)) p) ∂pooledLaw x := by
          refine integral_mono hui.abs ((integrable_const _).add ((integrable_const 1).indicator₀ hN)) fun p => ?_
          by_cases hp : ε / 4 < |u p|
          · simp only [mem_ofPred_eq, hp, indicator_of_mem]; linarith [hub p]
          · simp only [mem_ofPred_eq, hp, not_false_eq_true, indicator_of_notMem]; linarith [not_lt.1 hp]
      _ = ε / 4 + (pooledLaw x).real {p | ε / 4 < |u p|} := by
          rw [integral_add (integrable_const _) ((integrable_const 1).indicator₀ hN), integral_indicator₀ hN]; simp
      _ ≤ ε / 4 + ε / 4 := by gcongr; exact ENNReal.toReal_le_of_le_ofReal hd.le hj1
  have h5 : |∫ p in Prod.fst ⁻¹' S, ∑ i ∈ F, (Prod.fst ⁻¹' E i).indicator (g i) p ∂pooledLaw x| ≤ ε / 2 := by
    rw [integral_finsetSum _ fun i _ => ((hgi i).indicator (measurable_fst (hE i))).integrableOn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * δ) fun i hi => ?_).trans ?_)
    · rw [setIntegral_indicator (measurable_fst (hE i))]; exact part i hi
    · rw [Finset.sum_const, nsmul_eq_mul]
      have e : ((F.card : ℝ) + 1) * δ = ε / 4 := by simp only [δ]; field_simp
      nlinarith
  have h6 : ∫ ω in S, k ω ∂x.primary.law = ∫ p in Prod.fst ⁻¹' S, k p.1 ∂pooledLaw x := by
    have e := hS.toMeasurable_ae_eq
    have hm := measurableSet_toMeasurable x.primary.law S
    rw [← setIntegral_congr_set e, ← setIntegral_congr_set (q.preimage_ae_eq e)]
    have := setIntegral_map (μ := pooledLaw x) hm hkm.aestronglyMeasurable measurable_fst.aemeasurable
    rwa [← hmap] at this
  have h7 : ∫ p in Prod.fst ⁻¹' S, k p.1 ∂pooledLaw x = ∫ p in Prod.fst ⁻¹' S, u p ∂pooledLaw x +
      ∫ p in Prod.fst ⁻¹' S, ∑ i ∈ F, (Prod.fst ⁻¹' E i).indicator (g i) p ∂pooledLaw x := by
    rw [← integral_add hui.integrableOn hsum.integrableOn]
    exact integral_congr_ae (Eventually.of_forall dec)
  change |∫ ω in S, k ω ∂x.primary.law| ≤ ε
  rw [h6, h7]
  have := abs_le.1 h4; have := abs_le.1 h5
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A settled variable T is independent of a readable variable Z given the label. -/
theorem tree_removed [IsProbabilityMeasure x.primary.law] (hb : ∀ j, Measurable (bare x j)) {l : Ω → Label} (hle : l = label .marks x)
    (hl : Measurable l) (hG : SamplerAt x l) (hlr : Measurable[readSpace x] l) {E P : Type} [MeasurableSpace E]
    [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P] {T : Ω → E} (hT : Measurable T) (hs : Settled x T) {Z : Ω → P}
    (hZ : Measurable Z) (hZr : Measurable[readSpace x] Z) :
    x.primary.law.map (fun ω => ((T ω,l ω),Z ω)) =
      (x.primary.law.map fun ω => (T ω,l ω)) ⊗ₘ (condDistrib Z l x.primary.law).comap Prod.snd measurable_snd := by
  let μ := x.primary.law
  let κ := condDistrib Z l μ
  have hTl : Measurable fun ω => (T ω,l ω) := hT.prodMk hl
  refine Measure.ext_prod₃_iff'.2 fun {A C D} hA hC hD => ?_
  let g : Ω → ℝ := fun ω => (κ (l ω) D).toReal
  have hgl : Measurable fun v : Label => (κ v D).toReal := (κ.measurable_coe hD).ennreal_toReal
  have hgm : Measurable g := hgl.comp hl
  have hgb (v : Label) : 0 ≤ (κ v D).toReal ∧ (κ v D).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ v) (s := D))⟩
  let S := T ⁻¹' A
  let c := l ⁻¹' C
  let d := Z ⁻¹' D
  have hS : MeasurableSet S := hT hA
  have hc : MeasurableSet c := hl hC
  have hd : MeasurableSet d := hZ hD
  -- the real identity
  have key : ∫ ω in S ∩ c, (d.indicator (fun _ => (1 : ℝ)) ω - g ω) ∂μ = 0 := by
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    obtain ⟨ψ, hψ, hψb, hbd⟩ := settled_bound hb hle hl hlr hG hS (hs A hA).2 (half_pos hε)
    let h : Ω → ℝ := fun ω => S.indicator (fun _ => (1 : ℝ)) ω - ψ (l ω)
    have hh : Integrable h μ := Integrable.of_bound
      ((measurable_const.indicator hS).sub (hψ.comp hl)).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        have := hψb (l ω)
        by_cases h0 : ω ∈ S <;> simp only [h, h0, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;>
          exact abs_le.2 ⟨by linarith, by linarith⟩)
    -- the part with the event d
    have h1 : |∫ ω in c ∩ d, h ω ∂μ| ≤ ε / 2 := by
      have := @MeasurableSet.inter Ω (readSpace x) _ _ (hlr hC) (hZr hD)
      exact hbd _ this.1 this.2
    -- the part with a function of the label
    let φ : Label → ℝ := C.indicator fun v => (κ v D).toReal
    have h2 : |∫ ω, φ (l ω) * h ω ∂μ| ≤ ε / 2 := by
      refine two_sides μ hl hh (hgl.indicator hC) (fun v => ?_) fun C' hC' => hbd _ (hlr hC').1 (hlr hC').2
      by_cases hv : v ∈ C <;> simp [hv, hgb v]
    -- a function of the label times d - g has mean zero
    have h3 : ∫ ω, C.indicator ψ (l ω) * d.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, C.indicator ψ (l ω) * g ω ∂μ := by
      have hm : Measurable (C.indicator ψ) := hψ.indicator hC
      have hF : Measurable fun p : Label × P => C.indicator ψ p.1 * D.indicator (fun _ => (1 : ℝ)) p.2 :=
        (hm.comp measurable_fst).mul ((measurable_const.indicator hD).comp measurable_snd)
      have hFb (p : Label × P) : |C.indicator ψ p.1 * D.indicator (fun _ => (1 : ℝ)) p.2| ≤ 1 := by
        have := hψb p.1
        by_cases a : p.1 ∈ C <;> by_cases b : p.2 ∈ D <;> simp [a, b, abs_of_nonneg this.1, this.2]
      have e1 := compProd_map_condDistrib hl.aemeasurable hZ.aemeasurable (μ := μ)
      have e2 : ∫ ω, C.indicator ψ (l ω) * d.indicator (fun _ => (1 : ℝ)) ω ∂μ =
          ∫ p, C.indicator ψ p.1 * D.indicator (fun _ => (1 : ℝ)) p.2 ∂μ.map fun ω => (l ω,Z ω) := by
        rw [integral_map (hl.prodMk hZ).aemeasurable hF.aestronglyMeasurable]; rfl
      rw [e2, ← e1, Measure.integral_compProd (Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hFb)),
        integral_map hl.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [integral_const_mul, integral_indicator hD]
        simp [g, κ, Measure.real]
      · exact hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
    have b1 (f : Ω → ℝ) (hf : Measurable f) (hfb : ∀ ω, |f ω| ≤ 1) : Integrable f μ :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)
    have hψi : Integrable (fun ω => C.indicator ψ (l ω) * d.indicator (fun _ => (1 : ℝ)) ω) μ := by
      refine b1 _ (((hψ.indicator hC).comp hl).mul (measurable_const.indicator hd)) fun ω => ?_
      have := hψb (l ω)
      by_cases a : l ω ∈ C <;> by_cases b : ω ∈ d <;> simp [a, b, abs_of_nonneg this.1, this.2]
    have hψj : Integrable (fun ω => C.indicator ψ (l ω) * g ω) μ := by
      refine b1 _ (((hψ.indicator hC).comp hl).mul hgm) fun ω => ?_
      have h1 := hψb (l ω); have h2 := hgb (l ω)
      by_cases a : l ω ∈ C
      · simp only [a, indicator_of_mem, g, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
        exact (mul_le_of_le_one_left h2.1 h1.2).trans h2.2
      · simp [a]
    have hφi : Integrable (fun ω => φ (l ω) * h ω) μ := hh.bdd_mul (c := 1)
      ((hgl.indicator hC).comp hl).aestronglyMeasurable (Eventually.of_forall fun ω => by
        have := hgb (l ω)
        by_cases a : l ω ∈ C <;> simp [φ, a, this.2])
    have e : ∫ ω in S ∩ c, (d.indicator (fun _ => (1 : ℝ)) ω - g ω) ∂μ =
        ∫ ω in c ∩ d, h ω ∂μ - ∫ ω, φ (l ω) * h ω ∂μ := by
      have e3 : ∫ ω, (C.indicator ψ (l ω) * d.indicator (fun _ => (1 : ℝ)) ω - C.indicator ψ (l ω) * g ω) ∂μ = 0 := by
        rw [integral_sub hψi hψj, h3, sub_self]
      have e4 := integral_add ((hh.indicator (hc.inter hd)).sub hφi) (hψi.sub hψj)
      have e5 := integral_sub (hh.indicator (hc.inter hd)) hφi
      simp only [Pi.sub_apply] at e4 e5
      rw [e3, add_zero, e5, integral_indicator (hc.inter hd)] at e4
      rw [← e4, ← integral_indicator (hS.inter hc)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have m1 : (l ω ∈ C) = (ω ∈ c) := rfl
      by_cases a : ω ∈ S <;> by_cases b : ω ∈ c <;> by_cases f : ω ∈ d <;>
        simp [a, b, f, φ, h, g, m1, indicator] <;> ring
    rw [e, zero_add]
    have := abs_le.1 h1; have := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- back to measures
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    have := hgb (l ω); rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hdi : Integrable (d.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hd
  have k1 := integral_sub (μ := μ.restrict (S ∩ c)) hdi.integrableOn hgi.integrableOn
  rw [key] at k1
  have k2 : ∫ ω in S ∩ c, d.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (S ∩ c ∩ d) := by
    rw [setIntegral_indicator hd]; simp
  have k3 : ENNReal.ofReal (∫ ω in S ∩ c, g ω ∂μ) = ∫⁻ ω in S ∩ c, κ (l ω) D ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (Eventually.of_forall fun ω => (hgb _).1)]
    exact lintegral_congr fun ω => ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hAC : MeasurableSet (A ×ˢ C) := hA.prod hC
  have hκ : Measurable fun p : E × Label => κ p.2 D := (κ.measurable_coe hD).comp measurable_snd
  have r : ((x.primary.law.map fun ω => (T ω,l ω)) ⊗ₘ (condDistrib Z l x.primary.law).comap Prod.snd measurable_snd)
      ((A ×ˢ C) ×ˢ D) = ∫⁻ ω in S ∩ c, κ (l ω) D ∂μ := by
    rw [Measure.compProd_apply_prod hAC hD]
    exact setLIntegral_map hAC hκ hTl
  rw [r, ← k3, ← sub_eq_zero.1 k1.symm, k2, ofReal_measureReal, Measure.map_apply (hTl.prodMk hZ) (hAC.prod hD)]
  rfl

end CriticalFK.P1831
