import CriticalFK.P56Regularity
import CriticalFK.P56Covariance
import IGBlueprint.Lib.N34_4Read44Meas

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31

theorem null_forall_nonneg {Ω α : Type} [MeasurableSpace Ω]
    [TopologicalSpace α] [SecondCountableTopology α] {P : Measure Ω}
    {S : Set α} {X : Ω → α → ℝ}
    (hm : ∀ x ∈ S, Measurable (fun ω => X ω x))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (X ω) S) :
    NullMeasurableSet {ω | ∀ x ∈ S, 0 ≤ X ω x} P := by
  obtain ⟨G, hG, hGm, hG0⟩ := MoT.ae_iff_exists_measurableSet_conull hc
  let Y (ω : Ω) (x : α) := G.indicator (fun ω => X ω x) ω
  have hYm : ∀ x ∈ S, Measurable (fun ω => Y ω x) := fun x hx => (hm x hx).indicator hGm
  have hYc : ∀ ω, ContinuousOn (Y ω) S := by
    intro ω
    by_cases hw : ω ∈ G
    · simpa only [Y, indicator_of_mem hw] using hG ω hw
    · simpa only [Y, indicator_of_notMem hw] using (continuousOn_const : ContinuousOn (fun _ : α => (0 : ℝ)) S)
  have he := IGBlueprint.Lib.N34_4.meas_forall_le44 (h := fun _ _ => 0) (fun _ => continuousOn_const) hYc
    (fun _ _ => measurable_const) hYm
  apply he.nullMeasurableSet.congr
  filter_upwards [hG0] with ω hw
  simp only [Y, indicator_of_mem hw]

theorem null_forall_pos {Ω α : Type} [MeasurableSpace Ω]
    [TopologicalSpace α] [SecondCountableTopology α] {P : Measure Ω}
    {S : Set α} (hS : IsCompact S) {X : Ω → α → ℝ}
    (hm : ∀ x ∈ S, Measurable (fun ω => X ω x))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (X ω) S) :
    NullMeasurableSet {ω | ∀ x ∈ S, 0 < X ω x} P := by
  obtain ⟨G, hG, hGm, hG0⟩ := MoT.ae_iff_exists_measurableSet_conull hc
  let Y (ω : Ω) (x : α) := G.indicator (fun ω => X ω x) ω
  have hYm : ∀ x ∈ S, Measurable (fun ω => Y ω x) := fun x hx => (hm x hx).indicator hGm
  have hYc : ∀ ω, ContinuousOn (Y ω) S := by
    intro ω
    by_cases hw : ω ∈ G
    · simpa only [Y, indicator_of_mem hw] using hG ω hw
    · simpa only [Y, indicator_of_notMem hw] using (continuousOn_const : ContinuousOn (fun _ : α => (0 : ℝ)) S)
  have he := IGBlueprint.Lib.N34_4.meas_forall_pos44 hS hYc hYm
  apply he.nullMeasurableSet.congr
  filter_upwards [hG0] with ω hw
  simp only [Y, indicator_of_mem hw]

theorem continuous_barrier : Continuous barrier :=
  Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)

theorem null_circle_events {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {t₀ n T b : ℝ} (hn : t₀ ≤ n) {H : Ω → ℝ → ℝ}
    (hm : ∀ t ≥ t₀, Measurable (fun ω => H ω t))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (H ω) (Ici t₀)) :
    NullMeasurableSet {ω | ∀ s ∈ Icc n T, barrier s ≤ b + 2*s-H ω s} P ∧
    NullMeasurableSet {ω | ∀ s ∈ Icc t₀ T, 0 < b + 2*s-H ω s} P := by
  constructor
  · have he : {ω | ∀ s ∈ Icc n T, barrier s ≤ b + 2*s-H ω s} =
        {ω | ∀ s ∈ Icc n T, 0 ≤ b + 2*s-H ω s-barrier s} := by
      ext ω; simp only [mem_ofPred_eq, sub_nonneg]
    rw [he]
    apply null_forall_nonneg
    · intro s hs; exact (measurable_const.sub (hm s (hn.trans hs.1))).sub measurable_const
    · filter_upwards [hc] with ω hω
      exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.sub
        (hω.mono (fun s hs => hn.trans hs.1))).sub continuous_barrier.continuousOn
  · apply null_forall_pos isCompact_Icc
    · intro s hs; exact measurable_const.sub (hm s hs.1)
    · filter_upwards [hc] with ω hω
      exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.sub
        (hω.mono (fun _ hs => hs.1))

theorem null_ceiling {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ}
    (hA : Admissible z r K t₀) (b : ℝ) :
    NullMeasurableSet (ceiling (U := S01.diskWindow z r) K t₀ b) (S01.diskLaw z r) := by
  have he : ceiling (U := S01.diskWindow z r) K t₀ b =
      ⋂ n : ℕ, {h | ∀ p ∈ K ×ˢ Icc t₀ (n : ℝ), 0 < 2*p.2+b-circle h p.1 p.2} := by
    ext h
    simp only [ceiling, mem_ofPred_eq, mem_iInter, mem_prod, sub_pos]
    constructor
    · intro hh n p hp; exact hh p.1 hp.1 p.2 hp.2.1
    · intro hh x hx s hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact hh n (x,s) ⟨hx,hs,hn⟩
  rw [he]
  apply NullMeasurableSet.iInter
  intro n
  apply null_forall_pos (hA.2.1.prod isCompact_Icc)
  · intro p _; exact measurable_const.sub (measurable_circle_eval _ _)
  · filter_upwards [(A3_Regularity_of z r hA.1).2 K t₀ hA] with h hh
    exact ((continuous_const.mul continuous_snd).add continuous_const).continuousOn.sub
      (hh.mono (prod_mono Subset.rfl Icc_subset_Ici_self))

theorem circle_events_point {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ n T b : ℝ}
    (hA : Admissible z r K t₀) (hn : t₀ ≤ n) {x : ℂ} (hx : x ∈ K) :
    NullMeasurableSet {h : Fld (S01.diskWindow z r) | goodEvent b n T h x} (S01.diskLaw z r) ∧
    NullMeasurableSet {h : Fld (S01.diskWindow z r) | aliveEvent b t₀ T h x} (S01.diskLaw z r) := by
  have hc : ∀ᵐ h ∂S01.diskLaw z r, ContinuousOn (fun s => circle h x s) (Ici t₀) := by
    filter_upwards [(A3_Regularity_of z r hA.1).2 K t₀ hA] with h hh
    have hf : Continuous (fun s : ℝ => (x,s)) := continuous_const.prodMk continuous_id
    have hcomp := hh.comp hf.continuousOn
      (show MapsTo (fun s : ℝ => (x,s)) (Ici t₀) (K ×ˢ Ici t₀) from fun s hs => ⟨hx,hs⟩)
    simpa only [Function.comp_def] using hcomp
  exact null_circle_events (H := fun h s => circle h x s) hn
    (fun _ _ => measurable_circle_eval _ _) hc

theorem circle_events_product {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ n T b : ℝ}
    (hA : Admissible z r K t₀) (hn : t₀ ≤ n) :
    NullMeasurableSet {p : Fld (S01.diskWindow z r) × ℂ | goodEvent b n T p.1 p.2}
      ((S01.diskLaw z r).prod (volume.restrict K)) ∧
    NullMeasurableSet {p : Fld (S01.diskWindow z r) × ℂ | aliveEvent b t₀ T p.1 p.2}
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  letI := (A1_ExactCovariance_of z r K t₀ hA).1.isProbabilityMeasure
  have hm (t : ℝ) : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => circle p.1 p.2 t) := by
    have hf : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => (p.1,p.2,t)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    simpa only [Function.comp_def] using (measurable_circle _).comp hf
  have hc : ∀ᵐ p ∂(S01.diskLaw z r).prod (volume.restrict K),
      ContinuousOn (fun s => circle p.1 p.2 s) (Ici t₀) := by
    have hc := (Measure.quasiMeasurePreserving_fst (ν := volume.restrict K)).ae
      ((A3_Regularity_of z r hA.1).2 K t₀ hA)
    have hx := (Measure.quasiMeasurePreserving_snd (μ := S01.diskLaw z r)
      (ν := volume.restrict K)).ae
      (ae_restrict_mem (μ := (volume : Measure ℂ)) hA.2.1.measurableSet)
    filter_upwards [hc, hx] with p hp hpK
    have hf : Continuous (fun s : ℝ => (p.2,s)) := continuous_const.prodMk continuous_id
    have hcomp := hp.comp hf.continuousOn
      (show MapsTo (fun s : ℝ => (p.2,s)) (Ici t₀) (K ×ˢ Ici t₀) from fun s hs => ⟨hpK,hs⟩)
    simpa only [Function.comp_def] using hcomp
  exact null_circle_events (P := (S01.diskLaw z r).prod (volume.restrict K))
    (H := fun p s => circle p.1 p.2 s) (b := b) (T := T) hn (fun t _ => hm t) hc

end CriticalFK.P56
