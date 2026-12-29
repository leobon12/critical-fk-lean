import CriticalFK.P191Couple
import CriticalFK.P192Push
import CriticalFK.P223Product
import CriticalFK.P348Seeds

/-! P1231: general measure theory for `P909.Gap6`: a sample is drawn back from its readout; the law of a readout with fresh noise. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1231

/-- **A sample is drawn back from its readout** `G` by one uniform number; the readout may be only almost everywhere measurable. -/
theorem redraw {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [MeasurableEq Y] {P : Measure X}
    [IsProbabilityMeasure P] {G : X → Y} (hG : AEMeasurable G P) : ∃ g : Y × I → X, Measurable g ∧
      ((P.map G).prod (volume : Measure I)).map g = P ∧ ∀ᵐ p ∂(P.map G).prod (volume : Measure I), G (g p) = p.1 := by
  have hm : AEMeasurable (fun x => (x, G x)) P := aemeasurable_id.prodMk hG
  let Q : Measure (X × Y) := P.map fun x => (x, G x)
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have h1 : Q.map Prod.fst = P := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm]; exact Measure.map_id
  have h2 : Q.map Prod.snd = P.map G := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm]; rfl
  obtain ⟨f, hf, h⟩ := P191.noise (Q := Q)
  rw [h2] at h
  have hF : Measurable fun z : Y × I => (f z.1 z.2, z.1) := hf.prodMk measurable_fst
  refine ⟨Function.uncurry f, hf, ?_, ?_⟩
  · have h3 := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst hF, h1] at h3
    exact h3
  · obtain ⟨G', hG', he⟩ := hG
    have a1 : ∀ᵐ q ∂Q, G q.1 = G' q.1 := by
      have h5 : ∀ᵐ x ∂Q.map Prod.fst, G x = G' x := by rw [h1]; exact he
      exact ae_of_ae_map measurable_fst.aemeasurable h5
    have a2 : ∀ᵐ q ∂Q, G' q.1 = q.2 :=
      (ae_map_iff hm (measurableSet_eq_fun (hG'.comp measurable_fst) measurable_snd)).2 (he.mono fun x hx => hx.symm)
    have a3 : ∀ᵐ q ∂Q, G q.1 = q.2 := by filter_upwards [a1, a2] with q g1 g2 using g1.trans g2
    rw [← h] at a3
    exact ae_of_ae_map hF.aemeasurable a3

/-- The law of a readout together with something drawn from it by fresh noise. -/
theorem read_law {X Y V W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace W] {μ : Measure X}
    [IsProbabilityMeasure μ] {κ : Measure V} [IsProbabilityMeasure κ] {R : X → Y} (hR : Measurable R) {C : Y → V → W}
    (hC : Measurable (Function.uncurry C)) {K : Y → Measure W} (hK : ∀ y, κ.map (C y) = K y) :
    (μ.prod κ).map (fun p => (R p.1, C (R p.1) p.2)) = (μ.map R).bind fun y => (K y).map (Prod.mk y) := by
  have hF : Measurable fun p : Y × V => (p.1, C p.1 p.2) := measurable_fst.prodMk hC
  have hCy : ∀ y, Measurable (C y) := fun y => hC.comp measurable_prodMk_left
  have e : (fun y => (K y).map (Prod.mk y)) = fun y => (κ.map (Prod.mk y)).map fun p : Y × V => (p.1, C p.1 p.2) := by
    funext y
    rw [← hK, Measure.map_map measurable_prodMk_left (hCy y), Measure.map_map hF measurable_prodMk_left]; rfl
  have hB : Measurable fun y => (K y).map (Prod.mk y) := by
    rw [e]; exact (Measure.measurable_map _ hF).comp Measurable.map_prodMk_left
  have hL : Measurable fun p : X × V => (R p.1, C (R p.1) p.2) := hF.comp ((hR.comp measurable_fst).prodMk measurable_snd)
  ext s hs
  have h1 : ∫⁻ y, (K y).map (Prod.mk y) s ∂μ.map R = ∫⁻ x, (K (R x)).map (Prod.mk (R x)) s ∂μ :=
    lintegral_map ((Measure.measurable_coe hs).comp hB) hR
  rw [Measure.map_apply hL hs, Measure.prod_apply (hL hs), Measure.bind_apply hs hB.aemeasurable, h1]
  refine lintegral_congr fun x => ?_
  rw [← hK, Measure.map_map measurable_prodMk_left (hCy _), Measure.map_apply (measurable_prodMk_left.comp (hCy _)) hs]
  rfl

/-- Permuted noise and uniform numbers through one map for each index. -/
theorem children_law {N W : Type} [MeasurableSpace N] [MeasurableSpace W] {μ : Measure N} [IsProbabilityMeasure μ] {H : ℕ → N × I → W}
    (hH : ∀ j, Measurable (H j)) {e : ℕ → ℕ} (he : Function.Injective e) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).map
      (fun v j => H j (v.1 (e j), v.2 j)) = Measure.infinitePi fun j => (μ.prod volume).map (H j) := by
  have h1 : MeasurePreserving (Prod.map (fun (ν : ℕ → N) j => ν (e j)) id)
      ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
      ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) :=
    MeasurePreserving.prod ⟨by fun_prop, P348.infinitePi_reindex μ he⟩ (MeasurePreserving.id _)
  have h2 : MeasurePreserving (fun (p : (ℕ → N) × (ℕ → I)) j => (p.1 j, p.2 j))
      ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
      (Measure.infinitePi fun _ : ℕ => μ.prod volume) := ⟨by fun_prop, P223.infinitePi_zip _ _⟩
  have h3 : Measurable fun (x : ℕ → N × I) j => H j (x j) := by fun_prop
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ.prod (volume : Measure I)) hH, ← (h2.comp h1).map_eq,
    Measure.map_map h3 (h2.comp h1).measurable]
  rfl

/-- Countably many sequences of events with small probabilities: one subsequence along which finally none of them happens. -/
theorem subsequence {X : Type} [MeasurableSpace X] {R : Measure X} {B : ℕ → ℕ → Set X}
    (h : ∀ i, Tendsto (fun n => R (B n i)) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ x ∂R, ∀ i, ∀ᶠ m in atTop, x ∉ B (r m) i := by
  obtain ⟨r, hr, h1⟩ := extraction_forall_of_eventually fun m : ℕ =>
    (Filter.eventually_all_finset (Finset.range (m + 1))).2 fun i _ =>
      (h i).eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < (1 / 2) ^ m))
  refine ⟨r, hr, ae_all_iff.2 fun i => ?_⟩
  have h2 : ∑' m, R (if i ≤ m then B (r m) i else ∅) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun m => ?_)
    split_ifs with hm
    · exact (h1 m i (Finset.mem_range.2 (by omega))).le
    · simp
  filter_upwards [ae_eventually_notMem h2] with x hx
  filter_upwards [hx, eventually_ge_atTop i] with m g1 g2
  rwa [ite_eq_left g2] at g1

end CriticalFK.P1231
#print axioms CriticalFK.P1231.redraw
#print axioms CriticalFK.P1231.read_law
#print axioms CriticalFK.P1231.children_law
#print axioms CriticalFK.P1231.subsequence
