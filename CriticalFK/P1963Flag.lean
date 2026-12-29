import CriticalFK.P1963Kern
import CriticalFK.P170Count
import CriticalFK.S48DefsFan

/-! P1963, part 6a, general steps (for any type of fields, since the true one is slow to unfold): fields given a wall, seen as fields given its loop
(`fibre_fields`); a flag thrown after a fair bit (`flag_split`); a reader with a measurable number (`reader_measurable`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S48

/-- A function of point and value, along a kernel. -/
theorem graph {S Y V : Type} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace V] {μ : Measure S} [SFinite μ] (κ : Kernel S Y) [IsMarkovKernel κ]
    {f : S × Y → V} (hf : Measurable f) : ∃ (η : Kernel S V) (_ : IsMarkovKernel η), (∀ s, η s = (κ s).map fun y => f (s,y)) ∧
      (μ ⊗ₘ κ).map (fun y => (y.1,f y)) = μ ⊗ₘ η := by
  let η : Kernel S V := (Kernel.deterministic id measurable_id ×ₖ κ).map f
  have e : ∀ s, η s = (κ s).map fun y => f (s,y) := fun s => by
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  refine ⟨η, Kernel.IsMarkovKernel.map _ hf, e, ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m : Measurable fun y : S × Y => (y.1,f y) := measurable_fst.prodMk hf
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hf
  rw [Measure.lintegral_compProd hg, lintegral_map hg m, Measure.lintegral_compProd (f := fun y : S × Y => g (y.1,f y)) (hg.comp m)]
  refine lintegral_congr fun s => ?_
  rw [e]
  exact (lintegral_map (f := fun v => g (s,v)) (hg.comp measurable_prodMk_left) (hf.comp measurable_prodMk_left)).symm

theorem turn_measurable : Measurable fun p : Bool × Bool => !(xor p.1 p.2) := measurable_of_countable _

theorem fair_turn (g : Bool → ℝ≥0∞) (c : Bool) : ∫⁻ b, g (!(xor b c)) ∂fairBit = ∫⁻ b, g b ∂fairBit := by
  unfold fairBit
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  cases c <;> simp [add_comm]

theorem swap_measurable {A : Type} [MeasurableSpace A] : Measurable fun p : (Bool → A) × Bool => fun b => p.1 (xor p.2 b) :=
  measurable_pi_iff.2 fun b => measurable_from_prod_countable_left fun c => measurable_pi_apply (xor c b)

theorem fairBit_prob : IsProbabilityMeasure fairBit := P170.fairSide_prob

/-- Fair coin, and the fields in the order which the flag gives. -/
theorem exists_swap {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A] (η : Kernel Z (Bool → A)) [IsMarkovKernel η] :
    ∃ (R : Kernel (Z × Bool) (Bool × (Bool → A))) (_ : IsMarkovKernel R), ∀ l, R l = fairBit.prod ((η l.1).map fun y b => y (xor l.2 b)) := by
  have ifb := fairBit_prob
  let T : Kernel (Z × Bool) (Bool → A) := (η.comap Prod.fst measurable_fst ×ₖ Kernel.deterministic Prod.snd measurable_snd).map fun p b => p.1 (xor p.2 b)
  have iT : IsMarkovKernel T := Kernel.IsMarkovKernel.map _ swap_measurable
  refine ⟨Kernel.const _ fairBit ×ₖ T, inferInstance, fun l => ?_⟩
  rw [Kernel.prod_apply, Kernel.const_apply]
  congr 1
  rw [Kernel.map_apply _ swap_measurable, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.prod_dirac,
    Measure.map_map swap_measurable measurable_prodMk_right]
  rfl

/-- **Fields given a wall, as fields given its loop.** -/
theorem fibre_fields {X W Z B V : Type} [MeasurableSpace X] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace B] [MeasurableSpace V] {ν : Measure X} [SFinite ν] {w : X → W} (hw : Measurable w) {h : X → B} (hh : Measurable h)
    {K : Kernel W B} [IsMarkovKernel K] (hj : ν.map (fun x => (w x,h x)) = ν.map w ⊗ₘ K) {g : W → Z} (hg : Measurable g) {bt : W → Bool} (hb : Measurable bt)
    {F : W × B → V} (hF : Measurable F) {G : Z → Measure V} (hG : ∀ᵐ u ∂ν.map w, (K u).map (fun y => F (u,y)) = G (g u))
    (hσ : SigmaFinite (ν.map fun x => g (w x))) : ∃ (η : Kernel Z V) (_ : IsMarkovKernel η), (∀ᵐ z ∂ν.map (fun x => g (w x)), η z = G z) ∧
      ν.map (fun x => ((g (w x),bt (w x)),F (w x,h x))) = ν.map (fun x => (g (w x),bt (w x))) ⊗ₘ η.comap Prod.fst measurable_fst := by
  obtain ⟨κ, iκ, eκ, jκ⟩ := graph (μ := ν.map w) K hF
  have e0 : (ν.map w).map g = ν.map fun x => g (w x) := Measure.map_map hg hw
  have hκ : ∀ᵐ u ∂ν.map w, κ u = G (g u) := hG.mono fun u hu => (eκ u).trans hu
  rw [← e0] at hσ ⊢
  obtain ⟨η, iη, h1, -⟩ := descend hg hσ hκ
  refine ⟨η, iη, h1, ?_⟩
  have mg : Measurable fun u : W => (g u,bt u) := hg.prodMk hb
  have h2 : ∀ᵐ u ∂ν.map w, κ u = ((η.comap (Prod.fst : Z × Bool → Z) measurable_fst).comap (fun u : W => (g u,bt u)) mg) u := by
    filter_upwards [hκ, ae_of_ae_map hg.aemeasurable h1] with u a1 a2
    rw [a1, ← a2]; rfl
  have m1 : Measurable fun y : W × B => (y.1,F y) := measurable_fst.prodMk hF
  have h3 := congrArg (Measure.map fun y : W × B => (y.1,F y)) hj
  rw [Measure.map_map m1 (hw.prodMk hh), jκ, Measure.compProd_congr h2] at h3
  have h4 := P1966.compProd_push (μ := ν.map w) (κ := η.comap (Prod.fst : Z × Bool → Z) measurable_fst) mg
  have m2 : Measurable fun y : W × V => ((g y.1,bt y.1),y.2) := (mg.comp measurable_fst).prodMk measurable_snd
  have h5 := Measure.map_map (μ := ν) m2 (m1.comp (hw.prodMk hh))
  have h6 : (ν.map w).map (fun u => (g u,bt u)) = ν.map fun x => (g (w x),bt (w x)) := Measure.map_map mg hw
  rw [← h3, h6] at h4
  exact h5.symm.trans h4

/-- **A flag thrown after a fair bit**: coin, and fields in the order of the flag. -/
theorem flag_split {X Z A : Type} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace A] {μ : Measure X} [SFinite μ]
    {l : X → Z} (hl : Measurable l) {bt : X → Bool} (hb : Measurable bt) {m : X → Bool → A} (hm : Measurable m) {η : Kernel Z (Bool → A)} [IsMarkovKernel η]
    (h2 : μ.map (fun x => ((l x,bt x),m x)) = μ.map (fun x => (l x,bt x)) ⊗ₘ η.comap Prod.fst measurable_fst)
    (hfair : (μ.map fun x => (l x,bt x)).map (fun p => (p.1,!p.2)) = μ.map fun x => (l x,bt x))
    {R : Kernel (Z × Bool) (Bool × (Bool → A))} [IsMarkovKernel R] (hR : ∀ z, R z = fairBit.prod ((η z.1).map fun y b => y (xor z.2 b))) :
    (μ.prod fairBit).map (fun q => ((l q.1,q.2),(!(xor (bt q.1) q.2),fun b => m q.1 (xor q.2 b)))) = ((μ.map l).prod fairBit) ⊗ₘ R := by
  have ifb := fairBit_prob
  have mlb : Measurable fun x => (l x,bt x) := hl.prodMk hb
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mT : Measurable fun q : X × Bool => ((l q.1,q.2),(!(xor (bt q.1) q.2),fun b => m q.1 (xor q.2 b))) :=
    ((hl.comp measurable_fst).prodMk measurable_snd).prodMk ((turn_measurable.comp ((hb.comp measurable_fst).prodMk measurable_snd)).prodMk
      (swap_measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)))
  have mR : Measurable fun z : Z × Bool => ∫⁻ v, f (z,v) ∂(R z) := hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf mT, Measure.lintegral_compProd hf, lintegral_prod_symm (fun q : X × Bool => f ((l q.1,q.2),(!(xor (bt q.1) q.2),fun b => m q.1 (xor q.2 b)))) (hf.comp mT).aemeasurable, lintegral_prod_symm _ mR.aemeasurable]
  refine lintegral_congr fun c => ?_
  let k : (Z × Bool) × (Bool → A) → ℝ≥0∞ := fun y => f ((y.1.1,c),(!(xor y.1.2 c),fun b => y.2 (xor c b)))
  have hk : Measurable k := hf.comp ((measurable_fst.fst.prodMk measurable_const).prodMk
    ((turn_measurable.comp (measurable_fst.snd.prodMk measurable_const)).prodMk (swap_measurable.comp (measurable_snd.prodMk measurable_const))))
  have e1 : ∫⁻ x, f ((l x,c),(!(xor (bt x) c),fun b => m x (xor c b))) ∂μ = ∫⁻ y, k y ∂μ.map fun x => ((l x,bt x),m x) :=
    (lintegral_map hk (mlb.prodMk hm)).symm
  have e3 := coin_split (c := fairBit) rfl hfair η hk
  rw [Measure.map_map measurable_fst mlb] at e3
  refine e1.trans ?_
  rw [h2, e3]
  refine lintegral_congr fun z => ?_
  refine (fair_turn (fun b => ∫⁻ y, f ((z,c),(b,fun b' => y (xor c b'))) ∂η z) c).trans ?_
  have mv : Measurable fun v : Bool × (Bool → A) => f ((z,c),v) := hf.comp measurable_prodMk_left
  rw [hR, lintegral_prod _ mv.aemeasurable]
  refine lintegral_congr fun b => ?_
  exact (lintegral_map (f := fun y => f ((z,c),(b,y))) (mv.comp measurable_prodMk_left) (swap_measurable.comp (measurable_id.prodMk measurable_const))).symm

/-- A reader which takes entry number n0 of two lists. -/
theorem reader_measurable {Ω W B A : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace B] [MeasurableSpace A] {sel : Ω → ℕ → W}
    (h1 : ∀ n, Measurable fun ω => sel ω n) {lf : Ω → ℕ → B} (h2 : ∀ n, Measurable fun ω => lf ω n) {n0 : Ω → ℕ} (h3 : Measurable n0)
    {fl : Ω → Bool} (h4 : Measurable fl) {F : W × B → Bool → A} (h5 : Measurable F) {bt : W → Bool} (h6 : Measurable bt) :
    Measurable fun ω => (!(xor (bt (sel ω (n0 ω))) (fl ω)),fun b => F (sel ω (n0 ω),lf ω (n0 ω)) (xor (fl ω) b)) := by
  have m1 : Measurable fun ω => sel ω (n0 ω) :=
    (measurable_from_prod_countable_left fun n => h1 n : Measurable fun q : Ω × ℕ => sel q.1 q.2).comp (measurable_id.prodMk h3)
  have m2 : Measurable fun ω => lf ω (n0 ω) :=
    (measurable_from_prod_countable_left fun n => h2 n : Measurable fun q : Ω × ℕ => lf q.1 q.2).comp (measurable_id.prodMk h3)
  exact (turn_measurable.comp ((h6.comp m1).prodMk h4)).prodMk (swap_measurable.comp ((h5.comp (m1.prodMk m2)).prodMk h4))

end CriticalFK.P1963
