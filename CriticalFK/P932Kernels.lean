import CriticalFK.P474Plan
import CriticalFK.P107Root

/-! Field-averaged kernels and their elementary disintegration identity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P932
open S07

theorem measurable_section_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure β) [SFinite ν] {f : α × β → γ} (hf : Measurable f) :
    Measurable (fun a => ν.map (fun b => f (a, b))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have e : (fun a => (ν.map (fun b => f (a, b))) s) =
      (fun a => ν (Prod.mk a ⁻¹' (f ⁻¹' s))) :=
    funext fun _ => Measure.map_apply (hf.comp measurable_prodMk_left) hs
  rw [e]
  exact measurable_measure_prodMk_left (hf hs)

theorem bind_section_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α × β → γ} (hf : AEMeasurable f (μ.prod ν)) :
    μ.bind (fun a => ν.map (fun b => f (a, b))) = (μ.prod ν).map f := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : ∀ᵐ a ∂μ, (fun b => f (a, b)) =ᵐ[ν] (fun b => g (a, b)) :=
    Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  calc
    μ.bind (fun a => ν.map (fun b => f (a, b))) =
        μ.bind (fun a => ν.map (fun b => g (a, b))) :=
      Measure.bind_congr_right (hfg.mono fun _ ha => Measure.map_congr ha)
    _ = (μ.prod ν).map g := by
      ext s hs
      rw [Measure.bind_apply hs (measurable_section_map ν hg).aemeasurable,
        Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
      apply lintegral_congr
      intro a
      exact Measure.map_apply (hg.comp measurable_prodMk_left) hs
    _ = (μ.prod ν).map f := Measure.map_congr hf.ae_eq_mk.symm

def familyKernel (c : ℝ) (m : ℕ)
    (p : (Fin m → ℝ) × S05.D) : Measure (Fin m → CornerPath) :=
  (S44.levelLaw c).map (fun J => S44.familyPaths p.2 c J p.1)

def canonicalKernel (c : ℝ) (m : ℕ)
    (p : (Fin m → ℝ) × S05.D) : Measure (Fin m → CornerPath) :=
  familyKernel c m (p.1, P107.root 2 p.2)

theorem familyKernel_prob (c : ℝ) (m : ℕ) (p : (Fin m → ℝ) × S05.D) :
    IsProbabilityMeasure (familyKernel c m p) := by
  have := P474.field_prob c
  unfold familyKernel
  infer_instance

theorem canonicalKernel_prob (c : ℝ) (m : ℕ) (p : (Fin m → ℝ) × S05.D) :
    IsProbabilityMeasure (canonicalKernel c m p) :=
  familyKernel_prob c m _

theorem canonicalKernel_invariant (c : ℝ) (m : ℕ) (u : Fin m → ℝ) :
    S05.RootInvariant 2 (fun d => canonicalKernel c m (u, d)) := by
  intro d d' f hd hd' hf hc hr ha hl
  exact congrArg (fun r => familyKernel c m (u, r))
    (P107.root_inv 2 d d' f hd hd' hf hc hr ha hl)

theorem family_mixture (ht : S44.Q13_transport) (h : S44.P5_3)
    {s : ℝ} (hs : 0 < s) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, 0 < u i ∧ u i < 1) :
    (S05.K 2 s).bind (fun d => familyKernel c m (u, d)) = S44.familyLaw s c u := by
  have := P474.field_prob c
  have hm := P474.family_root_aemeasurable ht h hs c hu
  have H := bind_section_map (S05.K 2 s) (S44.levelLaw c) hm
  simpa only [familyKernel, S44.familyLaw, S44.levelLaw] using H

def cutKernel {m : ℕ}
    (K : ((Fin m → ℝ) × S05.D) → Measure (Fin m → CornerPath))
    (b : CriticalBranch) (j : ℝ≥0 × S07.Side) (u : Fin m → ℝ) :
    Measure (Fin m → CornerPath) :=
  match jumpComponent b j.1 j.2 with
  | none => Measure.dirac (fun _ => (0, S05.constantLengths 0))
  | some ch => K (u, ch.disk)

def cutMixture {ι : Type} [Fintype ι] {m : ℕ}
    (K : ((Fin m → ℝ) × S05.D) → Measure (Fin m → CornerPath))
    (z : ℝ × ℝ) (c : ℝ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) (A : Set CornerPath) :
    Measure (CornerPath × (ι → Fin m → CornerPath)) :=
  (P474.forkInput z c A).bind fun w =>
    (Measure.pi fun i => cutKernel K (S44.branchInField w.1 c w.2)
      (pick (P474.inputPath c w) i) (lab (P474.inputPath c w) i)).map
        (Prod.mk (P474.inputPath c w))

def diskMixture {ι : Type} [Fintype ι] {m : ℕ}
    (K : ((Fin m → ℝ) × S05.D) → Measure (Fin m → CornerPath))
    (z : ℝ × ℝ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) (A : Set CornerPath) :
    Measure (CornerPath × (ι → Fin m → CornerPath)) :=
  ((cornerLaw z).restrict A).bind fun v =>
    (Measure.pi fun i => (S05.K 2 |sideJump v (pick v i).2 (pick v i).1|).bind
      (fun d => K (lab v i, d))).map (Prod.mk v)

end CriticalFK.P932
#print axioms CriticalFK.P932.bind_section_map
#print axioms CriticalFK.P932.family_mixture
#print axioms CriticalFK.P932.canonicalKernel_invariant
