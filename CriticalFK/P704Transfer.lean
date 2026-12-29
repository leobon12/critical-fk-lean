import CriticalFK.P704Core

/-! P704. Kernel calculus for the change of charts. A law `μ.map (a,b) = μ.map a ⊗ₘ K` is used as a rule for integrals
(`rule`). `chain`: if e is drawn from T without looking at (l,Z), and Z from l without looking at T, then Z is drawn from l
without looking at (T,e). `two_charts`: the law of the profiles in a chart without marks, from the one in the chart of a
fresh triple of marks, and back. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P704

section Rules
variable {O A B : Type} [MeasurableSpace O] [MeasurableSpace A] [MeasurableSpace B] {μ : Measure O} [IsFiniteMeasure μ]
  {a : O → A} {b : O → B}

theorem rule (ha : Measurable a) (hb : Measurable b) {K : Kernel A B} [IsMarkovKernel K]
    (h : μ.map (fun o => (a o,b o)) = μ.map a ⊗ₘ K) {f : A × B → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ o, f (a o,b o) ∂μ = ∫⁻ o, ∫⁻ z, f (a o,z) ∂K (a o) ∂μ := by
  rw [← lintegral_map (g := fun o => (a o,b o)) hf (ha.prodMk hb), h, Measure.lintegral_compProd hf]
  exact lintegral_map (Measurable.lintegral_kernel_prod_right' hf) ha

theorem of_rule (ha : Measurable a) (hb : Measurable b) {K : Kernel A B} [IsMarkovKernel K]
    (h : ∀ f : A × B → ℝ≥0∞, Measurable f → ∫⁻ o, f (a o,b o) ∂μ = ∫⁻ o, ∫⁻ z, f (a o,z) ∂K (a o) ∂μ) :
    μ.map (fun o => (a o,b o)) = μ.map a ⊗ₘ K := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (ha.prodMk hb), Measure.lintegral_compProd hf, h f hf]
  exact (lintegral_map (Measurable.lintegral_kernel_prod_right' hf) ha).symm

end Rules

section Chain
variable {O E F L P : Type} [MeasurableSpace O] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace L]
  [MeasurableSpace P] {μ : Measure O} [IsFiniteMeasure μ] {T : O → E} {e : O → F} {l : O → L} {Z : O → P}

theorem chain (hT : Measurable T) (he : Measurable e) (hl : Measurable l) (hZ : Measurable Z) (κ : Kernel L P)
    [IsMarkovKernel κ] (q : Kernel E F) [IsMarkovKernel q]
    (h1 : μ.map (fun o => ((T o,l o),Z o)) = (μ.map fun o => (T o,l o)) ⊗ₘ κ.comap Prod.snd measurable_snd)
    (h2 : μ.map (fun o => ((T o,(l o,Z o)),e o)) = (μ.map fun o => (T o,(l o,Z o))) ⊗ₘ q.comap Prod.fst measurable_fst) :
    μ.map (fun o => (((T o,e o),l o),Z o)) = (μ.map fun o => ((T o,e o),l o)) ⊗ₘ κ.comap Prod.snd measurable_snd := by
  refine of_rule ((hT.prodMk he).prodMk hl) hZ fun f hf => ?_
  have r1 {k : (E × L) × P → ℝ≥0∞} (hk : Measurable k) := rule (hT.prodMk hl) hZ h1 hk
  have r2 {k : (E × (L × P)) × F → ℝ≥0∞} (hk : Measurable k) := rule (hT.prodMk (hl.prodMk hZ)) he h2 hk
  simp only [Kernel.comap_apply] at r1 r2 ⊢
  have m1 : Measurable fun p : (E × (L × P)) × F => f (((p.1.1,p.2),p.1.2.1),p.1.2.2) := hf.comp (by fun_prop)
  have m2 : Measurable fun p : ((E × L) × P) × F => f (((p.1.1.1,p.2),p.1.1.2),p.1.2) := hf.comp (by fun_prop)
  have m3 : Measurable fun p : (E × F) × L => ∫⁻ z, f (p,z) ∂κ p.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd) hf
  have m4 : Measurable fun p : (E × L) × P => ∫⁻ y, f (((p.1.1,y),p.1.2),p.2) ∂q p.1.1 :=
    Measurable.lintegral_kernel_prod_right' (κ := q.comap (fun p : (E × L) × P => p.1.1) (by fun_prop)) m2
  calc ∫⁻ o, f (((T o,e o),l o),Z o) ∂μ = ∫⁻ o, ∫⁻ y, f (((T o,y),l o),Z o) ∂q (T o) ∂μ := r2 m1
    _ = ∫⁻ o, ∫⁻ z, ∫⁻ y, f (((T o,y),l o),z) ∂q (T o) ∂κ (l o) ∂μ := r1 m4
    _ = ∫⁻ o, ∫⁻ y, ∫⁻ z, f (((T o,y),l o),z) ∂κ (l o) ∂q (T o) ∂μ := lintegral_congr fun o =>
        lintegral_lintegral_swap (hf.comp (by fun_prop : Measurable fun p : P × F => (((T o,p.2),l o),p.1))).aemeasurable
    _ = ∫⁻ o, ∫⁻ z, f (((T o,e o),l o),z) ∂κ (l o) ∂μ :=
        (r2 (k := fun p => ∫⁻ z, f (((p.1.1,p.2),p.1.2.1),z) ∂κ p.1.2.1)
          (m3.comp (by fun_prop : Measurable fun p : (E × (L × P)) × F => ((p.1.1,p.2),p.1.2.1)))).symm

end Chain

section Push
variable {A M P : Type} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace P]

/-- Draw z by κ and move it by G with the parameter m. -/
def push (κ : Kernel A P) {m : A → M} (hm : Measurable m) (G : M × P → P) : Kernel A P :=
  ((Kernel.deterministic m hm) ×ₖ κ).map G

theorem push_markov (κ : Kernel A P) [IsMarkovKernel κ] {m : A → M} (hm : Measurable m) {G : M × P → P}
    (hG : Measurable G) : IsMarkovKernel (push κ hm G) := Kernel.IsMarkovKernel.map _ hG

theorem push_apply (κ : Kernel A P) [IsMarkovKernel κ] {m : A → M} (hm : Measurable m) {G : M × P → P} (hG : Measurable G)
    (a : A) : push κ hm G a = (κ a).map fun y => G (m a,y) := by
  rw [push, Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
    Measure.map_map hG measurable_prodMk_left]
  rfl

theorem push_rule (κ : Kernel A P) [IsMarkovKernel κ] {m : A → M} (hm : Measurable m) {G : M × P → P} (hG : Measurable G)
    (a : A) {k : P → ℝ≥0∞} (hk : Measurable k) : ∫⁻ y, k y ∂push κ hm G a = ∫⁻ y, k (G (m a,y)) ∂κ a := by
  rw [push_apply κ hm hG]
  exact lintegral_map hk (hG.comp measurable_prodMk_left)

end Push

section Charts
variable {O U V M L P : Type} [MeasurableSpace O] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace M]
  [MeasurableSpace L] [MeasurableSpace P] {μ : Measure O} [IsFiniteMeasure μ]
  {u : O → U} {w : O → M} {p z : O → P} (hu : Measurable u) (hw : Measurable w) (hp : Measurable p)
  (hz : Measurable z) {s : U → L} (hs : Measurable s) {c : L × M → V} (hc : Measurable c) {G : M × P → P}
  (hG : Measurable G)
include hu hw hp hz hG

/-- The law of p given u, by averaging over the fresh marks. -/
theorem average (e' : p =ᵐ[μ] fun o => G (w o,z o)) (κ : Kernel V P) [IsMarkovKernel κ] (m : Kernel L M) [IsMarkovKernel m]
    (h1 : μ.map (fun o => ((u o,w o),z o)) =
      (μ.map fun o => (u o,w o)) ⊗ₘ κ.comap (fun q : U × M => c (s q.1,q.2)) (hc.comp (by fun_prop)))
    (h2 : μ.map (fun o => ((u o,p o),w o)) =
      (μ.map fun o => (u o,p o)) ⊗ₘ m.comap (fun q : U × P => s q.1) (hs.comp measurable_fst)) :
    ∃ Q : Kernel L P, IsMarkovKernel Q ∧ μ.map (fun o => (u o,p o)) = μ.map u ⊗ₘ Q.comap s hs := by
  let J : Kernel (L × M) P := push (κ.comap c hc) measurable_snd G
  have hJ : IsMarkovKernel J := push_markov _ _ hG
  let Q : Kernel L P := J ∘ₖ (Kernel.id ×ₖ m)
  have r1 {k : (U × M) × P → ℝ≥0∞} (hk : Measurable k) := rule (hu.prodMk hw) hz h1 hk
  have r2 {k : (U × P) × M → ℝ≥0∞} (hk : Measurable k) := rule (hu.prodMk hp) hw h2 hk
  simp only [Kernel.comap_apply] at r1 r2
  have qr (v : L) {k : P → ℝ≥0∞} (hk : Measurable k) : ∫⁻ y, k y ∂Q v = ∫⁻ t, ∫⁻ y, k y ∂J (v,t) ∂m v := by
    rw [Kernel.lintegral_comp _ _ _ hk, Kernel.lintegral_id_prod (hk.lintegral_kernel)]
  refine ⟨Q, inferInstance, of_rule hu hp fun k hk => ?_⟩
  have hk' : Measurable fun q : (U × M) × P => k (q.1.1,G (q.1.2,q.2)) :=
    hk.comp ((measurable_fst.comp measurable_fst).prodMk (hG.comp (by fun_prop)))
  have m5 : Measurable fun q : (U × P) × M => ∫⁻ y, k (q.1.1,y) ∂J (s q.1.1,q.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := J.comap (fun q : (U × P) × M => (s q.1.1,q.2))
      ((hs.comp (by fun_prop)).prodMk measurable_snd)) (f := fun q : ((U × P) × M) × P => k (q.1.1.1,q.2))
      (hk.comp (by fun_prop))
  calc ∫⁻ o, k (u o,p o) ∂μ = ∫⁻ o, k (u o,G (w o,z o)) ∂μ := lintegral_congr_ae (e'.mono fun o h => by simp only [h])
    _ = ∫⁻ o, ∫⁻ y, k (u o,G (w o,y)) ∂κ (c (s (u o),w o)) ∂μ := r1 hk'
    _ = ∫⁻ o, ∫⁻ y, k (u o,y) ∂J (s (u o),w o) ∂μ := lintegral_congr fun o =>
        (push_rule (κ.comap c hc) measurable_snd hG (s (u o),w o) (hk.comp measurable_prodMk_left)).symm
    _ = ∫⁻ o, ∫⁻ t, ∫⁻ y, k (u o,y) ∂J (s (u o),t) ∂m (s (u o)) ∂μ := r2 m5
    _ = ∫⁻ o, ∫⁻ y, k (u o,y) ∂(Q.comap s hs) (u o) ∂μ := lintegral_congr fun o =>
        (qr _ (hk.comp measurable_prodMk_left)).symm

/-- The profile z in the chart of the marks, computed from the kernel Q of p. -/
theorem move_back (e : z =ᵐ[μ] fun o => G (w o,p o)) (Q : Kernel L P) [IsMarkovKernel Q] (m : Kernel L M)
    [IsMarkovKernel m] (h0 : μ.map (fun o => (u o,p o)) = μ.map u ⊗ₘ Q.comap s hs)
    (h2 : μ.map (fun o => ((u o,p o),w o)) =
      (μ.map fun o => (u o,p o)) ⊗ₘ m.comap (fun q : U × P => s q.1) (hs.comp measurable_fst)) :
    μ.map (fun o => ((s (u o),w o),z o)) =
      (μ.map fun o => (s (u o),w o)) ⊗ₘ push (Q.comap Prod.fst measurable_fst) measurable_snd G := by
  have r2 {k : (U × P) × M → ℝ≥0∞} (hk : Measurable k) := rule (hu.prodMk hp) hw h2 hk
  have r4 {k : U × P → ℝ≥0∞} (hk : Measurable k) := rule hu hp h0 hk
  simp only [Kernel.comap_apply] at r2 r4
  have hR : IsMarkovKernel (push (Q.comap (Prod.fst : L × M → L) measurable_fst) measurable_snd G) := push_markov _ _ hG
  refine of_rule ((hs.comp hu).prodMk hw) hz fun f hf => ?_
  have n1 : Measurable fun q : (U × P) × M => f ((s q.1.1,q.2),G (q.2,q.1.2)) :=
    hf.comp (((hs.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (hG.comp (by fun_prop)))
  have n2 : Measurable fun q : U × P => ∫⁻ t, f ((s q.1,t),G (t,q.2)) ∂m (s q.1) :=
    Measurable.lintegral_kernel_prod_right' (κ := m.comap (fun q : U × P => s q.1) (hs.comp measurable_fst)) n1
  have n3 : Measurable fun q : (L × M) × P => f (q.1,G (q.1.2,q.2)) :=
    hf.comp (measurable_fst.prodMk (hG.comp (by fun_prop)))
  have n4 : Measurable fun q : L × M => ∫⁻ y, f (q,G (q.2,y)) ∂Q q.1 :=
    Measurable.lintegral_kernel_prod_right' (κ := Q.comap Prod.fst measurable_fst) n3
  have n5 : Measurable fun q : (U × P) × M => ∫⁻ y, f ((s q.1.1,q.2),G (q.2,y)) ∂Q (s q.1.1) :=
    n4.comp ((hs.comp (by fun_prop)).prodMk measurable_snd)
  calc ∫⁻ o, f ((s (u o),w o),z o) ∂μ = ∫⁻ o, f ((s (u o),w o),G (w o,p o)) ∂μ :=
        lintegral_congr_ae (e.mono fun o h => by simp only [h])
    _ = ∫⁻ o, ∫⁻ t, f ((s (u o),t),G (t,p o)) ∂m (s (u o)) ∂μ := r2 n1
    _ = ∫⁻ o, ∫⁻ y, ∫⁻ t, f ((s (u o),t),G (t,y)) ∂m (s (u o)) ∂Q (s (u o)) ∂μ := r4 n2
    _ = ∫⁻ o, ∫⁻ t, ∫⁻ y, f ((s (u o),t),G (t,y)) ∂Q (s (u o)) ∂m (s (u o)) ∂μ := lintegral_congr fun o =>
        lintegral_lintegral_swap (n3.comp (by fun_prop : Measurable fun q : P × M => ((s (u o),q.2),q.1))).aemeasurable
    _ = ∫⁻ o, ∫⁻ y, f ((s (u o),w o),G (w o,y)) ∂Q (s (u o)) ∂μ := (r2 n5).symm
    _ = ∫⁻ o, ∫⁻ y, f ((s (u o),w o),y) ∂push (Q.comap Prod.fst measurable_fst) measurable_snd G (s (u o),w o) ∂μ :=
        lintegral_congr fun o => (push_rule (Q.comap Prod.fst measurable_fst) measurable_snd hG (s (u o),w o)
          (hf.comp measurable_prodMk_left)).symm

end Charts

/-- u: embedded input with the colour number; v = s(u) its label; w: fresh marks, drawn from the label of u without looking
at the profile p; the label in the chart of the marks is c(v,w), and z is the profile there. If z is drawn from c(v,w), then p is
drawn from v by some kernel Q, and moving Q with the marks gives back the kernel of z. -/
theorem two_charts {O U V M L P : Type} [MeasurableSpace O] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace M]
    [MeasurableSpace L] [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P] {μ : Measure O} [IsFiniteMeasure μ]
    {u : O → U} {w : O → M} {p z : O → P} (hu : Measurable u) (hw : Measurable w) (hp : Measurable p)
    (hz : Measurable z) {s : U → L} (hs : Measurable s) {c : L × M → V} (hc : Measurable c) {G G' : M × P → P}
    (hG : Measurable G) (hG' : Measurable G') (e : z =ᵐ[μ] fun o => G (w o,p o)) (e' : p =ᵐ[μ] fun o => G' (w o,z o))
    (κ : Kernel V P) [IsMarkovKernel κ] (m : Kernel L M) [IsMarkovKernel m]
    (h1 : μ.map (fun o => ((u o,w o),z o)) =
      (μ.map fun o => (u o,w o)) ⊗ₘ κ.comap (fun q : U × M => c (s q.1,q.2)) (hc.comp (by fun_prop)))
    (h2 : μ.map (fun o => ((u o,p o),w o)) =
      (μ.map fun o => (u o,p o)) ⊗ₘ m.comap (fun q : U × P => s q.1) (hs.comp measurable_fst)) :
    ∃ Q : Kernel L P, IsMarkovKernel Q ∧ μ.map (fun o => (u o,p o)) = μ.map u ⊗ₘ Q.comap s hs ∧
      ∀ᵐ q ∂(μ.map fun o => s (u o)) ⊗ₘ m, (Q q.1).map (fun y => G (q.2,y)) = κ (c q) := by
  obtain ⟨Q, hQ, h0⟩ := average hu hw hp hz hs hc hG' e' κ m h1 h2
  refine ⟨Q, hQ, h0, ?_⟩
  have hsw : Measurable fun o => (s (u o),w o) := (hs.comp hu).prodMk hw
  have a1 : μ.map (fun o => ((s (u o),w o),z o)) = (μ.map fun o => (s (u o),w o)) ⊗ₘ κ.comap c hc := by
    refine of_rule hsw hz fun f hf => ?_
    have hf' : Measurable fun q : (U × M) × P => f ((s q.1.1,q.1.2),q.2) :=
      hf.comp (((hs.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop))
    have := rule (hu.prodMk hw) hz h1 hf'
    simpa only [Kernel.comap_apply] using this
  have a2 := move_back hu hw hp hz hs hG e Q m h0 h2
  have hR : IsMarkovKernel (push (Q.comap (Prod.fst : L × M → L) measurable_fst) measurable_snd G) := push_markov _ _ hG
  have a3 : (μ.map fun o => (s (u o),w o)) = (μ.map fun o => s (u o)) ⊗ₘ m := by
    refine of_rule (hs.comp hu) hw fun f hf => ?_
    have hf' : Measurable fun q : (U × P) × M => f (s q.1.1,q.2) := hf.comp ((hs.comp (by fun_prop)).prodMk measurable_snd)
    have := rule (hu.prodMk hp) hw h2 hf'
    simp only [Kernel.comap_apply] at this
    exact this
  rw [← a3]
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hsw.aemeasurable hz.aemeasurable a1,
    condDistrib_ae_eq_of_measure_eq_compProd hsw.aemeasurable hz.aemeasurable a2] with q b1 b2
  rw [b1, push_apply _ _ hG] at b2
  exact b2.symm

end CriticalFK.P704
