import CriticalFK.P952Fresh
import CriticalFK.P1179Marks
import CriticalFK.P564KeyBorel
import CriticalFK.P657Root
import CriticalFK.I01DefsMosaicRequests

/-! P1681: a measurable set of samples and marks is null if one neutral mark is determined by the sample and the other marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01

/-- One coordinate of the seeds which is a function of the others: a null set. -/
theorem single_null (q : SeedKey) {A : Set Seeds} (hA : MeasurableSet A)
    (h : ∀ u ∈ A, ∀ v ∈ A, (∀ p, p ≠ q → u p = v p) → u q = v q) : seedsLaw A = 0 := by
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
  rw [e1, ← Measure.map_apply hg (hb hA), hlaw, Measure.prod_apply_symm (hb hA), lintegral_eq_zero_iff (measurable_measure_prodMk_right (hb hA))]
  refine .of_forall fun w => ?_
  have hs : ((fun x => (x, w)) ⁻¹' (b ⁻¹' A)).Subsingleton := by
    intro x hx y hy
    have := h _ hx _ hy fun p hp => by simp only [b, dite_eq_left hp]
    simpa [b] using this
  change (volume.restrict (Ico (0:ℝ) 1)) _ = 0
  exact Measure.restrict_le_self.absolutelyContinuous (hs.measure_zero _)

/-- **The other terms and the ring do not read mark number k**: then a combination in which this mark has a coefficient `E ≠ 0` does not tend to 0. -/
theorem mark_generic {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {lo hi : ℚ} (hlt : lo < hi) (k : ℕ) {G N : ℕ → Ω × MosaicMarks → ℝ}
    (mG : ∀ j, Measurable (G j)) (mN : ∀ j, Measurable (N j))
    (hG : ∀ j ω r u v, (∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) → G j (ω, (u, r)) = G j (ω, (v, r)))
    (hN : ∀ j ω r u v, (∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) → N j (ω, (u, r)) = N j (ω, (v, r)))
    {E η : ℝ} (hE : E ≠ 0) (hη : 0 < η) : ∀ᵐ z ∂μ.prod mosaicMarkLaw,
      ¬ (Tendsto (fun j => G j z + E * mosaicTime z.2 (.mark lo hi k) * N j z) atTop (𝓝 0) ∧ ∀ᶠ j in atTop, η ≤ N j z) := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mT : Measurable fun z : Ω × MosaicMarks => mosaicTime z.2 (.mark lo hi k) := (P564.mosaicTime_measurable (.mark lo hi k)).comp measurable_snd
  have mS : MeasurableSet {z | Tendsto (fun j => G j z + E * mosaicTime z.2 (.mark lo hi k) * N j z) atTop (𝓝 0) ∧ ∀ᶠ j in atTop, η ≤ N j z} := by
    have e : {z | ∀ᶠ j in atTop, η ≤ N j z} = ⋃ a : ℕ, ⋂ b : ℕ, ⋂ (_ : a ≤ b), {z | η ≤ N b z} := by
      ext z; simp [eventually_atTop]
    have m2 : MeasurableSet {z | ∀ᶠ j in atTop, η ≤ N j z} := by
      rw [e]
      exact .iUnion fun a => .iInter fun b => .iInter fun _ => measurableSet_le measurable_const (mN b)
    exact (measurableSet_tendsto (𝓝 0) fun j => (mG j).add ((measurable_const.mul mT).mul (mN j))).inter m2
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.measure_prod_null mS]
  refine .of_forall fun ω => ?_
  have h2 : ∀ᵐ m ∂mosaicMarkLaw, (ω, m) ∉ {z | Tendsto (fun j => G j z + E * mosaicTime z.2 (.mark lo hi k) * N j z) atTop (𝓝 0) ∧ ∀ᶠ j in atTop, η ≤ N j z} := by
    have h3 : ∀ r : List ℕ, ∀ᵐ u ∂seedsLaw, (ω, (u, r)) ∉ {z : Ω × MosaicMarks | Tendsto (fun j => G j z + E * mosaicTime z.2 (.mark lo hi k) * N j z) atTop (𝓝 0) ∧ ∀ᶠ j in atTop, η ≤ N j z} := by
      intro r
      refine measure_eq_zero_iff_ae_notMem.1 (single_null (4, [], k) ((measurable_prodMk_left.comp measurable_prodMk_right) mS) ?_)
      rintro u ⟨hu, hu'⟩ v ⟨hv, -⟩ huv
      have h4 := hu.sub hv
      rw [sub_zero] at h4
      by_contra hne
      have hhi : (0:ℝ) < (hi:ℝ) - lo := sub_pos.2 (by exact_mod_cast hlt)
      have hd : 0 < |E * (((hi:ℝ) - lo) * (u (4, [], k) - v (4, [], k)))| * η :=
        mul_pos (abs_pos.2 (mul_ne_zero hE (mul_ne_zero hhi.ne' (sub_ne_zero.2 hne)))) hη
      have h5 := h4.abs
      rw [abs_zero] at h5
      obtain ⟨j, h6, h7⟩ := ((h5.eventually (gt_mem_nhds hd)).and hu').exists
      have e : G j (ω, (u, r)) + E * mosaicTime (u, r) (.mark lo hi k) * N j (ω, (u, r)) - (G j (ω, (v, r)) + E * mosaicTime (v, r) (.mark lo hi k) * N j (ω, (v, r))) =
          E * (((hi:ℝ) - lo) * (u (4, [], k) - v (4, [], k))) * N j (ω, (u, r)) := by
        rw [hG j ω r u v huv, ← hN j ω r u v huv]; simp only [mosaicTime]; ring
      dsimp only at h6
      rw [e, abs_mul, abs_of_pos (hη.trans_le h7)] at h6
      exact absurd (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)) (not_le.2 h6)
    unfold mosaicMarkLaw
    have h4 : ∀ᵐ u ∂seedsLaw, ∀ r : List ℕ, _ := ae_all_iff.2 h3
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h4] with m hm using hm m.2
  exact measure_eq_zero_iff_ae_notMem.2 h2

end CriticalFK.P1681
#print axioms CriticalFK.P1681.mark_generic
