import CriticalFK.P908Joint
import CriticalFK.F04StandardBorel

/-! P1271: one draw of a node. If the disk of the node is independent of the past and the target is a function of the past,
then the disks of the pieces are independent of the past and of the path of the node. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1271
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The place of the target. -/
def tgt (v : CornerPath) : ℝ := sidePath v .left 0

theorem measurable_tgt : Measurable tgt := P142.measurable_side .left 0

/-- The conditional law of the sample given the target alone: the disk is free. -/
def free (κ : Kernel (LoopDisk × ℝ) Ω) : Kernel ℝ Ω :=
  Kernel.snd (Kernel.const ℝ unitLaw ⊗ₖ κ.comap Prod.swap measurable_swap)

theorem lintegral_free [IsProbabilityMeasure unitLaw] (κ : Kernel (LoopDisk × ℝ) Ω) [IsMarkovKernel κ] (θ : ℝ) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂free κ θ = ∫⁻ y, ∫⁻ ω, f ω ∂κ (y, θ) ∂unitLaw := by
  unfold free
  have h2 : Measurable fun p : LoopDisk × Ω => f p.2 := hf.comp measurable_snd
  rw [Kernel.lintegral_snd _ _ hf, Kernel.lintegral_compProd _ _ _ h2]
  rfl

instance [IsProbabilityMeasure unitLaw] (κ : Kernel (LoopDisk × ℝ) Ω) [IsMarkovKernel κ] : IsMarkovKernel (free κ) := by
  unfold free; infer_instance

/-- Target first, then the sample. -/
theorem free_law (hT : IsDiskTree T) (ht : TargetFree T) {κ : Kernel (LoopDisk × ℝ) Ω} (hκ : IsRedraw T κ)
    {H : ℝ × Ω → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ θ in Ioo (0 : ℝ) 1, ∫⁻ ω, H (θ, ω) ∂free κ θ = ∫⁻ ω, H (tgt (T.path ω), ω) ∂T.law := by
  have := hT.1
  have := unit_prob hT
  have : IsMarkovKernel κ := hκ.1
  have hask := measurable_ask hT
  have hG : Measurable fun p : (LoopDisk × ℝ) × Ω => H (p.1.2, p.2) := hH.comp (measurable_fst.snd.prodMk measurable_snd)
  have e1 : ∫⁻ ω, H (tgt (T.path ω), ω) ∂T.law = ∫⁻ p, H (p.1.2, p.2) ∂T.law.map (fun ω => (ask T ω, ω)) := by
    rw [lintegral_map hG (hask.prodMk measurable_id')]; rfl
  have hin : Measurable fun q : LoopDisk × ℝ => ∫⁻ ω, H (q.2, ω) ∂κ q := Measurable.lintegral_kernel_prod_right' hG
  rw [e1, hκ.2, ht, Measure.lintegral_compProd hG, lintegral_prod_symm' _ hin]
  exact lintegral_congr fun θ => lintegral_free κ θ (hH.comp measurable_prodMk_left)

/-- **For almost every target** the disk of the piece `n` is free of the path. -/
theorem free_shift (hT : IsDiskTree T) (ht : TargetFree T) {κ : Kernel (LoopDisk × ℝ) Ω} (hκ : IsRedraw T κ) (n : ℕ) :
    ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ f : CornerPath × LoopDisk → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f (T.path ω, T.disk (T.shift n ω)) ∂free κ θ = ∫⁻ ω, ∫⁻ y, f (T.path ω, y) ∂unitLaw ∂free κ θ := by
  have := hT.1
  have := unit_prob hT
  have := P488.split_prob hT
  have : IsMarkovKernel κ := hκ.1
  have hstd := standard_loopDisk
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hp : Measurable T.path := hT.2.2.1
  have hg : Measurable fun ω => (T.path ω, T.disk (T.shift n ω)) := (path_shift hT n).measurable
  let K1 : Kernel ℝ (CornerPath × LoopDisk) := (free κ).map fun ω => (T.path ω, T.disk (T.shift n ω))
  let K2 : Kernel ℝ (CornerPath × LoopDisk) := ((free κ).map T.path) ×ₖ Kernel.const ℝ unitLaw
  have : IsMarkovKernel K1 := Kernel.IsMarkovKernel.map _ hg
  have : IsMarkovKernel ((free κ).map T.path) := Kernel.IsMarkovKernel.map _ hp
  have l1 : ∀ θ, ∀ f : CornerPath × LoopDisk → ℝ≥0∞, Measurable f →
      ∫⁻ q, f q ∂K1 θ = ∫⁻ ω, f (T.path ω, T.disk (T.shift n ω)) ∂free κ θ := fun θ f hf => Kernel.lintegral_map _ hg _ hf
  have l2 : ∀ θ, ∀ f : CornerPath × LoopDisk → ℝ≥0∞, Measurable f →
      ∫⁻ q, f q ∂K2 θ = ∫⁻ ω, ∫⁻ y, f (T.path ω, y) ∂unitLaw ∂free κ θ := fun θ f hf => by
    change ∫⁻ q, f q ∂((free κ).map T.path ×ₖ Kernel.const ℝ unitLaw) θ = _
    rw [Kernel.lintegral_prod _ _ _ hf, Kernel.lintegral_map _ hp _ (Measurable.lintegral_prod_right' hf)]
    rfl
  have key : (volume.restrict (Ioo (0 : ℝ) 1)) ⊗ₘ K1 = (volume.restrict (Ioo (0 : ℝ) 1)) ⊗ₘ K2 := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hF' (θ : ℝ) : Measurable fun q => F (θ, q) := hF.comp measurable_prodMk_left
    rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hF]
    simp_rw [fun θ => l1 θ _ (hF' θ), fun θ => l2 θ _ (hF' θ)]
    have m1 : Measurable fun q : ℝ × Ω => F (q.1, (T.path q.2, T.disk (T.shift n q.2))) :=
      hF.comp (measurable_fst.prodMk (hg.comp measurable_snd))
    have m2 : Measurable fun q : (ℝ × Ω) × LoopDisk => F (q.1.1, (T.path q.1.2, q.2)) :=
      hF.comp (measurable_fst.fst.prodMk ((hp.comp measurable_fst.snd).prodMk measurable_snd))
    have m3 : Measurable fun q : CornerPath × LoopDisk => F (tgt q.1, q) :=
      hF.comp ((measurable_tgt.comp measurable_fst).prodMk measurable_id)
    refine (free_law hT ht hκ m1).trans (Eq.trans ?_ (free_law hT ht hκ m2.lintegral_prod_right').symm)
    have e1 := (P908.path_shift_law hT n).lintegral_comp m3
    have e2 := (P488.path_law hT).lintegral_comp (Measurable.lintegral_prod_right' (ν := unitLaw) m3)
    refine e1.trans ?_
    rw [lintegral_prod _ m3.aemeasurable]
    exact e2.symm
  filter_upwards [Kernel.ae_eq_of_compProd_eq key] with θ hθ f hf
  rw [← l1 θ f hf, ← l2 θ f hf, hθ]
where
  path_shift (hT : IsDiskTree T) (n : ℕ) := P908.path_shift_law hT n

/-- A draw of a kernel, under the integral. -/
theorem draw_lintegral {X L : Type} [MeasurableSpace X] [MeasurableSpace L]
    {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel L Ω} [IsMarkovKernel κ] {x : Z → X} {node : Z → Ω} {q : Z → L}
    (hx : Measurable x) (hn : Measurable node) (hq : Measurable q)
    (law : ∀ A B, MeasurableSet A → MeasurableSet B → P (x ⁻¹' A ∩ node ⁻¹' B) = ∫⁻ z in x ⁻¹' A, κ (q z) B ∂P)
    {H : X × Ω → ℝ≥0∞} (hH : Measurable H) : ∫⁻ z, H (x z, node z) ∂P = ∫⁻ z, ∫⁻ ω, H (x z, ω) ∂κ (q z) ∂P := by
  let κ' : Kernel Z Ω := κ.comap q hq
  have : IsMarkovKernel κ' := by unfold κ'; infer_instance
  have m1 : Measurable fun p : Z × Ω => (x p.1, p.2) := (hx.comp measurable_fst).prodMk measurable_snd
  have e : P.map (fun z => (x z, node z)) = (P ⊗ₘ κ').map fun p => (x p.1, p.2) := by
    have : IsProbabilityMeasure (P.map fun z => (x z, node z)) :=
      (Measure.isProbabilityMeasure_map_iff (hx.prodMk hn).aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hx.prodMk hn) (hA.prod hB), Measure.map_apply m1 (hA.prod hB)]
    have e2 : (fun p : Z × Ω => (x p.1, p.2)) ⁻¹' A ×ˢ B = (x ⁻¹' A) ×ˢ B := rfl
    rw [e2, Measure.compProd_apply_prod (hx hA) hB]
    exact law A B hA hB
  rw [← lintegral_map hH (hx.prodMk hn), e, lintegral_map hH m1,
    Measure.lintegral_compProd (f := fun p : Z × Ω => H (x p.1, p.2)) (hH.comp m1)]
  rfl

/-- **One node.** The disk of the piece `n` is free, given the past and the path of the node. -/
theorem node_step (hT : IsDiskTree T) (ht : TargetFree T) {κ : Kernel (LoopDisk × ℝ) Ω} (hκ : IsRedraw T κ)
    {X : Type} [MeasurableSpace X] {P : Measure Z} [IsProbabilityMeasure P] {x : Z → X} {node : Z → Ω}
    (hx : Measurable x) (hn : Measurable node)
    (law : ∀ A B, MeasurableSet A → MeasurableSet B → P (x ⁻¹' A ∩ node ⁻¹' B) = ∫⁻ z in x ⁻¹' A, κ (ask T (node z)) B ∂P)
    (hi : P.map (fun z => (x z, T.disk (node z))) = (P.map x).prod unitLaw)
    {t : X → ℝ} (hm : Measurable t) (htx : ∀ᵐ z ∂P, tgt (T.path (node z)) = t (x z))
    (hac : P.map node ≪ T.law) (n : ℕ) {F : X × (CornerPath × LoopDisk) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (x z, (T.path (node z), T.disk (T.shift n (node z)))) ∂P =
      ∫⁻ z, ∫⁻ y, F (x z, (T.path (node z), y)) ∂unitLaw ∂P := by
  have := hT.1
  have := unit_prob hT
  have : IsMarkovKernel κ := hκ.1
  have : IsProbabilityMeasure (P.map x) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  have hask := measurable_ask hT
  have hg : Measurable fun ω => (T.path ω, T.disk (T.shift n ω)) := (P908.path_shift_law hT n).measurable
  have gen : ∀ H : X × Ω → ℝ≥0∞, Measurable H → ∫⁻ z, H (x z, node z) ∂P = ∫⁻ z, ∫⁻ ω, H (x z, ω) ∂free κ (t (x z)) ∂P := by
    intro H hH
    have m1 : Measurable fun q : X × LoopDisk => ∫⁻ ω, H (q.1, ω) ∂κ (q.2, t q.1) := by
      have h1 : Measurable fun q : X × LoopDisk => (q.2, t q.1) := measurable_snd.prodMk (hm.comp measurable_fst)
      exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap _ h1) (f := fun p : (X × LoopDisk) × Ω => H (p.1.1, p.2))
        (hH.comp (measurable_fst.fst.prodMk measurable_snd))
    have m2 : Measurable fun a : X => ∫⁻ y, ∫⁻ ω, H (a, ω) ∂κ (y, t a) ∂unitLaw := m1.lintegral_prod_right'
    rw [draw_lintegral hx hn (hask.comp hn) law hH]
    calc ∫⁻ z, ∫⁻ ω, H (x z, ω) ∂κ (ask T (node z)) ∂P
        = ∫⁻ z, ∫⁻ ω, H (x z, ω) ∂κ (T.disk (node z), t (x z)) ∂P := by
          refine lintegral_congr_ae (htx.mono fun z hz => ?_)
          have : ask T (node z) = (T.disk (node z), t (x z)) := Prod.ext rfl hz
          simp only [this]
      _ = ∫⁻ q, ∫⁻ ω, H (q.1, ω) ∂κ (q.2, t q.1) ∂(P.map x).prod unitLaw := by
          have h1 : Measurable fun z => (x z, T.disk (node z)) := hx.prodMk (hT.2.1.comp hn)
          rw [← hi, lintegral_map m1 h1]
      _ = ∫⁻ z, ∫⁻ y, ∫⁻ ω, H (x z, ω) ∂κ (y, t (x z)) ∂unitLaw ∂P := by
          rw [lintegral_prod _ m1.aemeasurable, lintegral_map m2 hx]
      _ = _ := lintegral_congr fun z => (lintegral_free κ _ (hH.comp measurable_prodMk_left)).symm
  have hgood : ∀ᵐ z ∂P, ∀ f : CornerPath × LoopDisk → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f (T.path ω, T.disk (T.shift n ω)) ∂free κ (t (x z)) = ∫⁻ ω, ∫⁻ y, f (T.path ω, y) ∂unitLaw ∂free κ (t (x z)) := by
    have h1 := free_shift hT ht hκ n
    have h2 : ∀ᵐ q ∂T.law.map (ask T), ∀ f : CornerPath × LoopDisk → ℝ≥0∞, Measurable f →
        ∫⁻ ω, f (T.path ω, T.disk (T.shift n ω)) ∂free κ q.2 = ∫⁻ ω, ∫⁻ y, f (T.path ω, y) ∂unitLaw ∂free κ q.2 := by
      rw [ht]; exact Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [htx, ae_of_ae_map hn.aemeasurable (hac.ae_le (ae_of_ae_map hask.aemeasurable h2))] with z h3 h4
    rw [← h3]; exact h4
  have mF : Measurable fun q : (X × Ω) × LoopDisk => F (q.1.1, (T.path q.1.2, q.2)) :=
    hF.comp (measurable_fst.fst.prodMk ((hT.2.2.1.comp measurable_fst.snd).prodMk measurable_snd))
  rw [gen (fun q => F (q.1, (T.path q.2, T.disk (T.shift n q.2)))) (hF.comp (measurable_fst.prodMk (hg.comp measurable_snd))),
    gen (fun q => ∫⁻ y, F (q.1, (T.path q.2, y)) ∂unitLaw) mF.lintegral_prod_right']
  exact lintegral_congr_ae (hgood.mono fun z hz => hz (fun q => F (x z, q)) (hF.comp measurable_prodMk_left))

end CriticalFK.P1271
#print axioms CriticalFK.P1271.node_step
