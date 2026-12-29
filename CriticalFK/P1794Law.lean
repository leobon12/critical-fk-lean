import CriticalFK.P1335Final
import CriticalFK.P1302Sizes
import CriticalFK.I01StatementsCoupling

/-! P1794: from almost every sample to probabilities at random size. A probability which does not tend to 0 stays above some ε along sizes P_j → ∞; these are
chosen such that countably many given bad events have probability at most 2^(-j) from some j on. Take an extraction along a subsequence. By Borel and Cantelli almost
every sample meets only finitely many of each kind of bad event; if then its sections in the marks have mass tending to 0, dominated convergence gives a contradiction. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1794
open I01 P1335

theorem of_sections (hE : PrimaryExtractionExists) (hM : MosaicLimitsExist) {T : ℝ → Set (PalmSample × MosaicMarks)}
    (hT : ∀ P, MeasurableSet (T P)) {B : Set MosaicMarks} (hB : mosaicMarkLaw B ≠ ∞) (hTB : ∀ P w, w ∈ T P → w.2 ∈ B)
    {Bad : ℕ → ℝ → Set PalmSample} (hBad : ∀ i, Tendsto (fun P : ℝ => pairLaw P (Bad i P)) atTop (𝓝 0))
    (main : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
      ∀ᵐ ω ∂p.law, (∀ i, ∀ᶠ j in atTop, p.finite j ω ∉ Bad i (p.scale j)) →
        Tendsto (fun j => mosaicMarkLaw {m | (p.finite j ω, m) ∈ T (p.scale j)}) atTop (𝓝 0)) :
    Tendsto (fun P : ℝ => ((pairLaw P).prod mosaicMarkLaw) (T P)) atTop (𝓝 0) := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  by_contra hn
  rw [ENNReal.tendsto_nhds_zero] at hn
  obtain ⟨ε, hε, hf⟩ : ∃ ε : ℝ≥0∞, ε > 0 ∧ ¬ ∀ᶠ P : ℝ in atTop, ((pairLaw P).prod mosaicMarkLaw) (T P) ≤ ε := by
    simpa only [not_forall, exists_prop] using hn
  have hf' : ∃ᶠ P : ℝ in atTop, ε < ((pairLaw P).prod mosaicMarkLaw) (T P) := (not_eventually.1 hf).mono fun P h => not_le.1 h
  have hc : ∀ j : ℕ, ∃ P : ℝ, (j:ℝ) + 1 ≤ P ∧ (∀ i ∈ Finset.range (j+1), pairLaw P (Bad i P) ≤ 2⁻¹ ^ j) ∧
      ε < ((pairLaw P).prod mosaicMarkLaw) (T P) := by
    intro j
    have h1 : ∀ᶠ P : ℝ in atTop, ∀ i ∈ Finset.range (j+1), pairLaw P (Bad i P) ≤ 2⁻¹ ^ j :=
      (Filter.eventually_all_finset _).2 fun i _ => ENNReal.tendsto_nhds_zero.1 (hBad i) _ (ENNReal.pow_pos (by simp) j)
    obtain ⟨P, h3, h2, h1⟩ := (hf'.and_eventually ((eventually_ge_atTop ((j:ℝ)+1)).and h1)).exists
    exact ⟨P, h2, h1, h3⟩
  choose P hP1 hP2 hP3 using hc
  have hPpos : ∀ j, 0 < P j := fun j => lt_of_lt_of_le (by positivity) (hP1 j)
  have hPt : Tendsto P atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one).trans (hP1 j)) tendsto_natCast_atTop_atTop
  obtain ⟨r, Ω, _, p, hr, hs, hp⟩ := hE P hPpos hPt
  have hm : IsMarkedPrimaryExtraction p := ⟨hp, hM Ω p hp⟩
  have pp : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mf : ∀ j, Measurable (p.finite j) := fun j => (hp.2.1 j).2.1
  have hl : ∀ j, p.law.map (p.finite j) = pairLaw (p.scale j) := fun j => (hp.2.1 j).2.2
  have hsj : ∀ j, p.scale j = P (r j) := fun j => congrFun hs j
  have hbc : ∀ i, ∀ᵐ ω ∂p.law, ∀ᶠ j in atTop, p.finite j ω ∉ Bad i (p.scale j) := by
    intro i
    have h1 : ∀ j, p.law (p.finite (j+i) ⁻¹' Bad i (p.scale (j+i))) ≤ 2⁻¹ ^ j := by
      intro j
      have hrj : j + i ≤ r (j+i) := hr.le_apply
      calc p.law (p.finite (j+i) ⁻¹' Bad i (p.scale (j+i))) ≤ p.law.map (p.finite (j+i)) (Bad i (p.scale (j+i))) :=
            Measure.le_map_apply (mf _).aemeasurable _
        _ = pairLaw (P (r (j+i))) (Bad i (P (r (j+i)))) := by rw [hl, hsj]
        _ ≤ 2⁻¹ ^ (r (j+i)) := hP2 _ i (Finset.mem_range.2 (by omega))
        _ ≤ 2⁻¹ ^ j := pow_le_pow_right_of_le_one' (by simp) (by omega)
    have h2 : ∑' j, p.law (p.finite (j+i) ⁻¹' Bad i (p.scale (j+i))) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    filter_upwards [ae_eventually_notMem h2] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨N+i, fun j hj => ?_⟩
    have h3 := hN (j-i) (by omega)
    have h4 : j - i + i = j := Nat.sub_add_cancel (by omega)
    rw [h4] at h3
    exact h3
  have hT' : ∀ j, MeasurableSet {z : Ω × MosaicMarks | (p.finite j z.1, z.2) ∈ T (p.scale j)} := fun j =>
    (((mf j).comp measurable_fst).prodMk measurable_snd) (hT _)
  have he : ∀ j, ((pairLaw (p.scale j)).prod mosaicMarkLaw) (T (p.scale j)) =
      ∫⁻ ω, mosaicMarkLaw {m | (p.finite j ω, m) ∈ T (p.scale j)} ∂p.law := by
    intro j
    have e : (pairLaw (p.scale j)).prod mosaicMarkLaw = (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) := by
      rw [← hl j, ← Measure.map_prod_map _ _ (mf j) measurable_id, Measure.map_id]
    rw [e, Measure.map_apply ((mf j).prodMap measurable_id) (hT _)]
    exact Measure.prod_apply (hT' j)
  have hlim : Tendsto (fun j => ∫⁻ ω, mosaicMarkLaw {m | (p.finite j ω, m) ∈ T (p.scale j)} ∂p.law) atTop (𝓝 (∫⁻ _ω, 0 ∂p.law)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => mosaicMarkLaw B) (fun j => measurable_measure_prodMk_left (hT' j))
      (fun j => Eventually.of_forall fun ω => measure_mono fun m hm => hTB _ _ hm) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top hB (measure_ne_top _ _)
    · filter_upwards [main Ω p hm, ae_all_iff.2 hbc] with ω h1 h2 using h1 h2
  rw [lintegral_zero] at hlim
  refine absurd (ge_of_tendsto' hlim fun j => ?_) (not_le.2 hε)
  rw [← he, hsj]
  exact (hP3 (r j)).le

/-- A set of seeds all of whose sections in one coordinate have measure at most δ has measure at most δ (as `P1335.section_null`). -/
theorem section_le (q : SeedKey) {A : Set Seeds} (hA : MeasurableSet A) {δ : ℝ≥0∞}
    (h : ∀ u : Seeds, volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ Function.update u q s ∈ A} ≤ δ) : seedsLaw A ≤ δ := by
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  let e : Option {p : SeedKey // p ≠ q} → SeedKey := fun o => o.elim q (·.val)
  have he : Function.Injective e := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (hb h.symm).elim
    · exact (ha h).elim
    · exact congrArg some (Subtype.ext h)
  let g : Seeds → ℝ × ({p : SeedKey // p ≠ q} → ℝ) := fun u => (u q, fun p => u p.val)
  have m1 : Measurable fun (u : Seeds) o => u (e o) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have m2 : Measurable fun u : Option {p : SeedKey // p ≠ q} → ℝ => (u none, fun p => u (some p)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hg : Measurable g := m2.comp m1
  have hlaw : seedsLaw.map g = seedLaw.prod (Measure.infinitePi fun _ : {p : SeedKey // p ≠ q} => seedLaw) := by
    change seedsLaw.map ((fun u : Option {p : SeedKey // p ≠ q} → ℝ => (u none, fun p => u (some p))) ∘ fun (u : Seeds) o => u (e o)) = _
    rw [← Measure.map_map m2 m1, seedsLaw, P348.infinitePi_reindex seedLaw he]
    exact P480.split_none seedLaw
  let b : ℝ × ({p : SeedKey // p ≠ q} → ℝ) → Seeds := fun w p => if h : p ≠ q then w.2 ⟨p, h⟩ else w.1
  have hb : Measurable b := measurable_pi_iff.2 fun p => by
    by_cases h : p ≠ q
    · simp only [b, dite_eq_left h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [b, dite_eq_right h]; exact measurable_fst
  have hbg : ∀ u, b (g u) = u := fun u => funext fun p => by
    by_cases h : p ≠ q
    · simp only [b, g, dite_eq_left h]
    · simp only [b, g, dite_eq_right h]; rw [not_not.1 h]
  have e1 : A = g ⁻¹' (b ⁻¹' A) := by ext u; simp only [mem_preimage, hbg]
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : {p : SeedKey // p ≠ q} => seedLaw) := inferInstance
  rw [e1, ← Measure.map_apply hg (hb hA), hlaw, Measure.prod_apply_symm (hb hA)]
  refine (lintegral_mono (g := fun _ => δ) fun w => ?_).trans (by simp)
  change (volume.restrict (Ico (0:ℝ) 1)) _ ≤ δ
  rw [Measure.restrict_apply ((hb hA).preimage measurable_prodMk_right)]
  refine (measure_mono ?_).trans (h (b (0, w)))
  rintro s ⟨hs, hs'⟩
  refine ⟨hs', ?_⟩
  have e2 : Function.update (b (0, w)) q s = b (s, w) := by
    funext p
    by_cases hp : p = q
    · subst hp; simp [b]
    · simp [b, hp]
  rw [e2]; exact hs

end CriticalFK.P1794
#print axioms CriticalFK.P1794.of_sections
#print axioms CriticalFK.P1794.section_le
