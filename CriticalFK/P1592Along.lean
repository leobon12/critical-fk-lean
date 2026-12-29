import CriticalFK.P1592Transfer

/-! P1592: the first step along coupled sequences of words. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

/-- Coupled words of entries which converge to `(r, m, e)`; `κ` gives the modes of the children. -/
structure Coupled (u r : ℝ) (m : EntryMode) (e : EntryExtra) (κ : ℕ → S07.CornerPath → EntryMode × EntryExtra) (P : ℕ → ℝ) (n : ℕ → ℕ)
    (m' : ℕ → EntryMode) {Z : Type} [MeasurableSpace Z] (Q : Measure Z) (w : ℕ → Z → P1193.Word) (p : Z → S07.CornerPath) : Prop where
  near : Near P n m' r m e
  start : ∀ j, 2 ≤ n j ∧ (m' j).1 = false ∧ 0 < aim (n j) (m' j)
  prob : IsProbabilityMeasure Q
  word : ∀ j, Measurable (w j)
  path : Measurable p
  words : ∀ j, Q.map (w j) = rootLaw (n j) (m' j)
  paths : Q.map p = S07.cornerLaw (u, 1 - u)
  close : ∀ᵐ z ∂Q, ∀ ε > 0, ∀ᶠ j in atTop, S48.PathNearLate ε (n j) (w j z).1 (w j z).2 (p z)
  rank : ∀ᵐ z ∂Q, ∀ i, ∀ᶠ j in atTop, i < (w j z).2.length ∧ survivor (w j z) < P909.sizeAt (w j z) (P909.pick (w j z) i)
  size : ∀ᵐ z ∂Q, ∀ i, Tendsto (fun j => (P909.sizeAt (w j z) (P909.pick (w j z) i) : ℝ) / n j) atTop (𝓝 (jump i (p z)))
  mode : ∀ᵐ z ∂Q, ∀ i, Tendsto (fun j => childMode (n j) (m' j) (w j z) (P909.pick (w j z) i)) atTop (𝓝 (κ i (p z)).1)
  extra : ∀ᵐ z ∂Q, ∀ i, Tendsto (fun j => entryExtra (childMode (n j) (m' j) (w j z) (P909.pick (w j z) i))) atTop (𝓝 (κ i (p z)).2)

/-- The limit data are good. -/
structure GoodLimit (u : ℝ) (κ : ℕ → S07.CornerPath → EntryMode × EntryExtra) : Prop where
  mem : u ∈ Ioo (0 : ℝ) 1
  meas : ∀ i, Measurable (κ i)
  jump : ∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, jump i v = S07.jumpSize v (S48.bySize v i)
  reg : ∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, 0 < CriticalFK.P1592.jump i v ∧ Reg (κ i v).1 (κ i v).2

variable {u r : ℝ} {m : EntryMode} {e : EntryExtra} {κ : ℕ → S07.CornerPath → EntryMode × EntryExtra} {P : ℕ → ℝ} {n : ℕ → ℕ}
  {m' : ℕ → EntryMode} {Z : Type} [MeasurableSpace Z] {Q : Measure Z} {w : ℕ → Z → P1193.Word} {p : Z → S07.CornerPath}

/-- The children laws at the limit data. -/
def IsKernel (d : ℕ) (K : Kernel Data Pair) : Prop := ∀ r m e, Reg m e → 0 < r → IsLim d r m e (K (r, m, e))

/-- For almost every coupled sample: root and children converge in law. -/
theorem sample_tendsto {d k k₀ : ℕ} (hk : k₀ ≤ k) {K : Kernel Data Pair} [IsMarkovKernel K] (hK : IsKernel d K) (hm : Reg m e) (hb : m.1 = false)
    (hr : 0 < r) (hG : GoodLimit u κ) (h : Coupled u r m e κ P n m' Q w p) (g : (ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput))) →ᵇ ℝ) :
    ∀ᵐ z ∂Q, Tendsto (fun j => ∫ y, g (pack k k₀ (rootData (P j) (n j) (m' j) (w j z), childPair d (P j) (n j) (m' j) (w j z) y)) ∂kidsLaw (w j z))
      atTop (𝓝 (∫ t, g (pack k k₀ (rootLim r m (p z), t)) ∂kidsLim K r hG.meas (p z))) := by
  have g1 : ∀ᵐ z ∂Q, S07.CornerRegular (p z) := ae_of_ae_map h.path.aemeasurable (by
    rw [h.paths]; exact (P149.L5_1_of.2 _ (corner_quadrant hG.mem)).2.1)
  have g2 : ∀ᵐ z ∂Q, ∀ i, 0 < jump i (p z) ∧ Reg (κ i (p z)).1 (κ i (p z)).2 := ae_of_ae_map h.path.aemeasurable (by
    rw [h.paths]; exact hG.reg)
  have g3 : ∀ᵐ z ∂Q, ∀ j, ∀ i, ∃ c, S08.runLengths (w j z).1 ((w j z).2.take i) = some c := ae_all_iff.2 fun j =>
    ae_of_ae_map (h.word j).aemeasurable (by rw [h.words j]; exact root_words _ _)
  filter_upwards [g1, g2, g3, h.close, h.rank, h.size, h.mode, h.extra] with z a1 a2 a3 a4 a5 a6 a7 a8
  refine kids_tendsto hk (fun i => inferInstance) (fun i _ => (a5 i).mono fun j hj => hj.1)
    (root_tendsto hm hb hr h.near a1 (.of_forall fun j => a3 j) a4) (fun i _ g => ?_) g
  refine (hK _ _ _ (a2 i).2 (mul_pos hr (a2 i).1)).lim P _ _ ⟨h.near.scale, ?_, a7 i, fun _ => a8 i⟩ g
  have b := (h.near.size.mul (a6 i))
  refine b.congr' ?_
  filter_upwards [] with j
  have : (n j : ℝ) ≠ 0 := by have := (h.start j).1; positivity
  field_simp

theorem mean_bound {X : Type*} [MeasurableSpace X] {Y : Type*} [TopologicalSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] (g : Y →ᵇ ℝ) (f : X → Y) :
    ‖∫ x, g (f x) ∂μ‖ ≤ ‖g‖ := by
  refine (norm_integral_le_of_norm_le_const (.of_forall fun x => g.norm_coe_le_norm (f x))).trans (le_of_eq ?_)
  simp

/-- **Root and first children jointly**, in the finite measure of the first step. -/
theorem pack_tendsto {d k k₀ : ℕ} (hk : k₀ ≤ k) {K : Kernel Data Pair} [IsMarkovKernel K] (hK : IsKernel d K) (hm : Reg m e) (hb : m.1 = false)
    (hr : 0 < r) (hG : GoodLimit u κ) (h : Coupled u r m e κ P n m' Q w p) {μ : ℕ → Measure Room}
    (hR : ∀ j, (μ j).map Prod.snd = (rootLaw (n j) (m' j)).bind fun q =>
      (Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i))).map (Prod.mk q))
    (g : (ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput))) →ᵇ ℝ) :
    Tendsto (fun j => ∫ ω : Room, g (pack k k₀ (rootData (P j) (n j) (m' j) ω.2.1, childPair d (P j) (n j) (m' j) ω.2.1 ω.2.2)) ∂μ j) atTop
      (𝓝 (∫ x : S07.CornerPath × (ℕ → Pair), g (pack k k₀ (rootLim r m x.1, x.2)) ∂(S07.cornerLaw (u, 1 - u) ⊗ₘ kidsLim K r hG.meas))) := by
  have := h.prob
  have := corner_prob hG.mem
  obtain ⟨_, _, _⟩ := good_pair
  obtain ⟨_, _, _⟩ := good_root
  obtain ⟨_, _, _⟩ := good_input
  have mp : Measurable (pack k k₀) := (pack_continuous k k₀).measurable
  have mg := g.continuous.measurable
  have m1 : ∀ j, Measurable fun z : P1193.Word × (ℕ → S08.Filling × Seeds) =>
      g (pack k k₀ (rootData (P j) (n j) (m' j) z.1, childPair d (P j) (n j) (m' j) z.1 z.2)) := fun j =>
    mg.comp (mp.comp (childPair_joint d (P j) (n j) (m' j)))
  have m2 : Measurable fun x : S07.CornerPath × (ℕ → Pair) => g (pack k k₀ (rootLim r m x.1, x.2)) :=
    mg.comp (mp.comp (((rootLim_measurable r m).comp measurable_fst).prodMk measurable_snd))
  have e1 := fun j => transfer (hR j) h.prob (h.word j) (h.words j) (m1 j) (c := ‖g‖) fun x => g.norm_coe_le_norm _
  simp only at e1
  simp only [e1]
  rw [Measure.integral_compProd (Integrable.of_bound m2.aestronglyMeasurable ‖g‖ (.of_forall fun x => g.norm_coe_le_norm _)), ← h.paths]
  have m3 : Measurable fun v => ∫ t, g (pack k k₀ (rootLim r m v, t)) ∂kidsLim K r hG.meas v :=
    (m2.stronglyMeasurable.integral_kernel_prod_right' (κ := kidsLim K r hG.meas)).measurable
  rw [im h.path m3]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun j => ?_) (integrable_const _)
    (fun j => .of_forall fun z => mean_bound g _) (sample_tendsto hk hK hm hb hr hG h g)
  exact ((Measurable.of_discrete (f := fun q => ∫ y, g (pack k k₀ (rootData (P j) (n j) (m' j) q, childPair d (P j) (n j) (m' j) q y)) ∂kidsLaw q)).comp
    (h.word j)).aestronglyMeasurable

/-- The words for which the first `k₀` children are not there. -/
def Bad (k₀ : ℕ) (q : P1193.Word) : Prop := ¬ ∀ i < k₀, i < q.2.length ∧ survivor q < P909.sizeAt q (P909.pick q i)

theorem bad_small (k₀ : ℕ) (h : Coupled u r m e κ P n m' Q w p) {μ : ℕ → Measure Room}
    (hR : ∀ j, (μ j).map Prod.snd = (rootLaw (n j) (m' j)).bind fun q =>
      (Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i))).map (Prod.mk q)) :
    Tendsto (fun j => ∫ ω : Room, (if Bad k₀ ω.2.1 then (1 : ℝ) else 0) ∂μ j) atTop (𝓝 0) := by
  have := h.prob
  have m0 : Measurable fun q : P1193.Word => if Bad k₀ q then (1 : ℝ) else 0 := .of_discrete
  have e1 : ∀ j, ∫ ω : Room, (if Bad k₀ ω.2.1 then (1 : ℝ) else 0) ∂μ j = ∫ z, (if Bad k₀ (w j z) then (1 : ℝ) else 0) ∂Q := fun j => by
    refine (transfer (hR j) h.prob (h.word j) (h.words j) (G := fun z => if Bad k₀ z.1 then (1 : ℝ) else 0)
      (m0.comp measurable_fst) (c := 1) fun x => by split_ifs <;> simp).trans (integral_congr_ae (.of_forall fun z => ?_))
    change ∫ _, (if Bad k₀ (w j z) then (1 : ℝ) else 0) ∂kidsLaw (w j z) = _
    rw [integral_const, probReal_univ, one_smul]
  simp only [e1]
  suffices h0 : Tendsto (fun j => ∫ z, (if Bad k₀ (w j z) then (1 : ℝ) else 0) ∂Q) atTop (𝓝 (∫ _ : Z, (0 : ℝ) ∂Q)) by
    rwa [integral_zero] at h0
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => (m0.comp (h.word j)).aestronglyMeasurable) (integrable_const _)
    (fun j => .of_forall fun z => by split_ifs <;> simp) ?_
  filter_upwards [h.rank] with z hz
  have a : ∀ᶠ j in atTop, ∀ i ∈ Finset.range k₀, i < (w j z).2.length ∧ survivor (w j z) < P909.sizeAt (w j z) (P909.pick (w j z) i) :=
    (Filter.eventually_all_finset _).2 fun i _ => hz i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [a] with j hj
  exact (ite_eq_right (not_not.2 fun i hi => hj i (Finset.mem_range.2 hi))).symm

end CriticalFK.P1592
