import CriticalFK.P488Assemble
import CriticalFK.P488Bad
import CriticalFK.P488Exterior
import CriticalFK.P711Near

/-! P488: **one step of the coupling** (pp. 73–74): `S48.StepOpen` and its short form `S48.StepCoupling`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

lemma measurable_map_param {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {κ : X → Measure Y}
    (hκ : Measurable κ) [∀ x, IsProbabilityMeasure (κ x)] {Φ : X → Y → Z} (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun x => (κ x).map (Φ x) := by
  let K : Kernel X Y := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (κ x))⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : (fun x => (κ x).map (Φ x) S) = fun x => K x (Prod.mk x ⁻¹' (Function.uncurry Φ ⁻¹' S)) := by
    funext x
    have hx : Measurable (Φ x) := hΦ.comp measurable_prodMk_left
    rw [Measure.map_apply hx hS]; rfl
  rw [e]; exact Kernel.measurable_kernel_prodMk_left (hΦ hS)

lemma bind_comp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
    {g : X → Y} (hg : MeasurePreserving g μ ν) {K : Y → Measure Z} (hK : Measurable K) :
    (μ.bind fun x => K (g x)) = ν.bind K := by
  ext S hS
  have hK' : Measurable fun x => K (g x) := hK.comp hg.measurable
  rw [Measure.bind_apply hS hK'.aemeasurable, Measure.bind_apply hS hK.aemeasurable]
  exact hg.lintegral_comp ((Measure.measurable_coe hS).comp hK)

/-- The almost sure clause of `OpenStep.Valid` (`N = Near T d`) and of `OpenStep.Resolved` (`N = FullNear T d`). -/
def Filled {Ω : Type} [MeasurableSpace Ω] (O : OpenStep Ω) (T : TreeSpace Ω) (pick : S07.CornerPath → Option ℕ)
    (N : ℝ → FDisk → Ω → Prop) : Prop :=
  ∀ᵐ z ∂O.law.prod T.law, ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = O.per n z.1) →
    ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C n)) ∧ Level T (O.tree z.1 z.2) L ∧
      LateSmall T (O.tree z.1 z.2) L ∧ ∀ j, (T.piece (O.tree z.1 z.2) j).isSome →
        if pick (T.path (O.tree z.1 z.2)) = some j then
          T.shift j (O.tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
        else ∀ ε > 0, ∀ᶠ n in atTop, N ε (L.child j n) (T.shift j (O.tree z.1 z.2))

lemma Filled.mono {Ω : Type} [MeasurableSpace Ω] {O : OpenStep Ω} {T : TreeSpace Ω} {pick : S07.CornerPath → Option ℕ}
    {N N' : ℝ → FDisk → Ω → Prop} (hN : ∀ ε x w, N ε x w → N' ε x w) (h : Filled O T pick N) : Filled O T pick N' := by
  filter_upwards [h] with z hz C hC
  obtain ⟨L, h1, h2, h3, h4⟩ := hz C hC
  refine ⟨L, h1, h2, h3, fun j hj => ?_⟩
  have h5 := h4 j hj
  split_ifs at h5 ⊢ with hp
  · exact h5
  · exact fun ε hε => (h5 ε hε).mono fun n hn => hN _ _ _ hn

/-- The construction, for any relation `N` of nearness which has good kernels and is monotone at regular samples. -/
theorem open_step (h1 : CriticalFK.S48.ExplorationExists) (h2 : CriticalFK.S48.FiniteFresh)
    (h3 : CriticalFK.S48.UniformStart) (h4 : CriticalFK.S48.TailSmall) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {T : TreeSpace Ω} (hT : IsDiskTree T) (d : ℕ) {N : ℝ → FDisk → Ω → Prop}
    (hm : ∀ ε ε' x w, ε ≤ ε' → Regular T d w → N ε x w → N ε' x w)
    (hker : ∃ (H : ℕ → Ω → I → FDisk) (B : ℕ → Set (Ω × I)) (δ : ℕ → ℝ), (∀ p, Measurable (Function.uncurry (H p))) ∧
      (∀ p, (T.law.prod volume).map (Function.uncurry (H p)) = finiteLaw p) ∧ (∀ p, MeasurableSet (B p)) ∧
      Tendsto (fun p => (T.law.prod volume) (B p)) atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ p z, z ∉ B p → N (δ p) (H p z.1 z.2) z.1)
    {pick : S07.CornerPath → Option ℕ} (hp : Measurable pick)
    (hpick : ∀ᵐ v ∂S07.uniformSplitLaw 1, ∀ j, pick v = some j → (S07.jumpEnumeration v j).isSome)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ O : OpenStep Ω, (Filled O T pick (Near T d) → O.Valid T d pick (k ∘ ι)) ∧
      O.Exterior T pick (k ∘ ι) ∧ Filled O T pick N := by
  have := P163.countable_step
  have := P163.countable_lengths
  have := hT.1
  obtain ⟨H, B, δ, hH, hH', hB, he0, hδ, hN⟩ := hker
  obtain ⟨ι, hι, hk2, Q, hQ, hw, hv, sg, hsg, hsum, hgood⟩ :=
    word_coupling h3 h4 (e := fun p => (T.law.prod volume) (B p)) (fun p => prob_le_one) he0 hk
  obtain ⟨W, hW, hWQ⟩ := P191.noise (Q := Q)
  rw [hv] at hWQ
  have hwl := words_law hT hW hWQ
  choose S hS hS' using fun (q : Word) (i : ℕ) => exists_sampler (pl q i)
  choose R hR hR1 hR2 using fun n => exists_recon h1 h2 (hk2 n)
  have hstate : ∀ n, (stateLaw Q n).map Prod.fst = wordLaw (k (ι n)) := fun n => by
    rw [stateLaw, Measure.map_map measurable_fst (by fun_prop)]; exact hw n
  have hcrit : ∀ n, ∀ᵐ y ∂stateLaw Q n, Critical y.1 := fun n => by
    have h := childLaw h2 (hk2 n)
    rw [← hstate n] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hP : ∀ᵐ ω ∂T.law, StepGeometry (T.step ω) ∧ (∀ j, RegularDisk (T.disk (T.shift j ω))) ∧
      ∀ j, Regular T d (T.shift j ω) := by
    have g1 := hT.2.2.2.2.2.2.2
    filter_upwards [g1, shift_ae hT (P := fun ω => RegularDisk (T.disk ω)) (g1.mono fun ω h => h.1),
      shift_ae hT (regular_ae hT d)] with ω a b c using ⟨a, b, c⟩
  obtain ⟨f, hf, hft, htl, hta⟩ := exists_tree hT hp hP
  have hlev := fun n => level_law (n := n) hT hwl
  have hOP : IsProbabilityMeasure (outLaw T) := by unfold outLaw; infer_instance
  have hfillm := fun n => measurable_fillAt (Ω := Ω) (hsg n) hp hH hS (hR n)
  have a2 : ∀ᵐ o ∂outLaw T, ∀ n, Fits (k (ι n)) (level T W n o).1.1
        (pieces H S (sg n) (level T W n o).1 (level T W n o).2.1)
        (R n ((level T W n o).1.1, pieces H S (sg n) (level T W n o).1 (level T W n o).2.1) (level T W n o).2.2) ∧
      ∀ i₀ C, i₀ < (level T W n o).1.1.2.length → C.1.1 = childAt (level T W n o).1.1 i₀ →
        Fits (k (ι n)) (level T W n o).1.1 (Function.update (pieces H S (sg n) (level T W n o).1 (level T W n o).2.1) i₀ C)
          (R n ((level T W n o).1.1, Function.update (pieces H S (sg n) (level T W n o).1 (level T W n o).2.1) i₀ C)
            (level T W n o).2.2) :=
    ae_all_iff.2 fun n => ((open_law hT (hsg n) hH hH' hS hS' (hstate n) (hcrit n)).comp (hlev n)).quasiMeasurePreserving.ae (hR2 n)
  -- one disk of each perimeter, to read the volume of the outside
  choose C₀ hC₀ using fun p => (finiteLaw_perimeter p).exists
  refine ⟨ι, hι, ⟨Out Ω, inferInstance, outLaw T, fun n o => perim (sg n) pick (level T W n o).1,
    fun n o => fillAt (sg n) pick H S (R n) (level T W n o), treeOf T pick f⟩, fun hF => ⟨inferInstanceAs (StandardBorelSpace (Out Ω)), hOP,
    fun n => (measurable_perim (hsg n) hp).comp (hlev n).measurable.fst, fun n => ?_, hft, fun n => ?_, htl, hF⟩,
    ⟨⟨fun n o => vol (fillAt (sg n) pick H S (R n) (level T W n o) (C₀ (perim (sg n) pick (level T W n o).1))).1 -
      vol (C₀ (perim (sg n) pick (level T W n o).1)).1, fun n => ?_, a2.mono fun o ho n => exterior_level (ho n) (hC₀ _)⟩,
    fun o => T.path o.1.1, fun o j => o.2.1.1 (.inl j), hT.2.2.1.comp measurable_fst.fst, fun j => by fun_prop, ?_⟩, ?_⟩
  · exact (hfillm n).comp (((hlev n).measurable.comp measurable_fst).prodMk measurable_snd)
  · have hK : Measurable fun x : State × (Seeds Ω × I) =>
        (finiteLaw (perim (sg n) pick x.1)).map (fillAt (sg n) pick H S (R n) x) :=
      measurable_map_param (κ := fun x : State × (Seeds Ω × I) => finiteLaw (perim (sg n) pick x.1))
        ((Measurable.of_discrete (f := finiteLaw)).comp ((measurable_perim (hsg n) hp).comp measurable_fst)) (hfillm n)
    exact (bind_comp (hlev n) hK).trans (fill_law hT (hsg n) hp hH hH' hS hS' (hstate n) (hcrit n) (hR n) (hR1 n))
  · -- the volume of the outside is measurable
    have hr : Measurable fun x : State × (Seeds Ω × I) => C₀ (perim (sg n) pick x.1) :=
      (Measurable.of_discrete (f := C₀)).comp ((measurable_perim (hsg n) hp).comp measurable_fst)
    have hvol : Measurable fun C : FDisk => vol C.1 := (Measurable.of_discrete (f := vol)).comp measurable_fst
    have hpair : Measurable fun x : State × (Seeds Ω × I) =>
        (vol (fillAt (sg n) pick H S (R n) x (C₀ (perim (sg n) pick x.1))).1, vol (C₀ (perim (sg n) pick x.1)).1) :=
      (hvol.comp ((hfillm n).comp (measurable_id.prodMk hr))).prodMk (hvol.comp hr)
    exact ((Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 - p.2)).comp hpair).comp (hlev n).measurable
  · -- path and the samples of the other jumps
    filter_upwards [hta] with x ⟨_, b4, b5⟩
    exact ⟨b4, fun j hj => (b5 j).trans (ite_eq_right hj)⟩
  · -- the almost sure clause
    have a1 : ∀ᵐ o ∂outLaw T, Good (k ∘ ι) sg (wordsOf T W o.1) :=
      (hwl.comp (measurePreserving_fst (μ := T.law.prod volume))).quasiMeasurePreserving.ae hgood
    have a3 := bad_finite hT hwl hsg hB hsum
    have a4 : ∀ᵐ o ∂outLaw T, ∀ j, pick (T.path o.1.1) = some j → (S07.jumpEnumeration (T.path o.1.1) j).isSome :=
      ((path_law hT).comp ((measurePreserving_fst (ν := (volume : Measure I))).comp
        (measurePreserving_fst (μ := T.law.prod volume)))).quasiMeasurePreserving.ae hpick
    filter_upwards [hta, Measure.quasiMeasurePreserving_fst.ae a1, Measure.quasiMeasurePreserving_fst.ae a2,
      Measure.quasiMeasurePreserving_fst.ae a3, Measure.quasiMeasurePreserving_fst.ae a4] with x ⟨⟨b1, b2, b3⟩, b4, b5⟩ b6 b7 b8 b9 C hC
    have hs : Sound T d (k ∘ ι) sg pick H S R B (wordsOf T W x.1.1).1 (T.path x.1.1.1) (fun n => (level T W n x.1).2) x.1.2.1.1 x.2
        (treeOf T pick f x.1 x.2) := ⟨fun n => rfl, b6, b7, b8, b9, b4, b5, b1, b2, b3⟩
    exact assemble hm hs (hk.comp hι.tendsto_atTop) hδ hN C hC

/-- **C3.** One step of the coupling with at most one open piece, with exact data of the outside; the pieces which are not
picked are resolved whenever the coupling of the hypothesis is. -/
theorem StepOpen_of (h1 : CriticalFK.S48.ExplorationExists) (h2 : CriticalFK.S48.FiniteFresh)
    (h3 : CriticalFK.S48.UniformStart) (h4 : CriticalFK.S48.TailSmall) : CriticalFK.S48.StepOpen := by
  intro Ω _ _ T hT d hc pick hp hpick k hk
  by_cases hfull : P711.CoupledFull T d
  · obtain ⟨ι, hι, O, hv, he, hf⟩ := open_step h1 h2 h3 h4 hT d (N := FullNear T d) (fun _ _ _ _ h hr H => P711.FullNear.mono h hr H)
      (P711.exists_kernel_full hT hfull) hp hpick hk
    exact ⟨ι, hι, O, hv (hf.mono fun _ _ _ H => P711.FullNear.near H), he, fun _ => hf⟩
  · obtain ⟨ι, hι, O, hv, he, hf⟩ := open_step h1 h2 h3 h4 hT d (N := Near T d) (fun _ _ _ _ h hr H => Near.mono h hr H)
      (exists_kernel hT hc) hp hpick hk
    exact ⟨ι, hι, O, hv hf, he, fun h => absurd h hfull⟩

/-- **C3′.** The short form for the induction. -/
theorem StepCoupling_of (h : CriticalFK.S48.StepOpen) : CriticalFK.S48.StepCoupling := by
  intro Ω _ _ T hT d hc k hk
  have := hT.1
  obtain ⟨ι, hι, O, ⟨hsb, hOP, hper, hfill, htree, hfl, htl, hae⟩, -⟩ :=
    h Ω T hT d hc (fun _ => none) measurable_const (.of_forall fun v j hj => by simp at hj) k hk
  choose c hc1 hc2 using fun p => exists_sampler (finiteLaw p)
  have hcm : Measurable fun x : ℕ × I => c x.1 x.2 := measurable_from_prod_countable_right fun p => hc1 p
  let U : Measure (ℕ → I) := Measure.infinitePi fun _ => volume
  let Φ : (O.Out × Ω) × (ℕ → I) → (ℕ → FDisk) × Ω := fun x => (fun n => O.fill n x.1.1 (c (O.per n x.1.1) (x.2 n)), O.tree x.1.1 x.1.2)
  have hfn : ∀ n, Measurable fun x : O.Out × I => O.fill n x.1 (c (O.per n x.1) x.2) := fun n =>
    (hfill n).comp (measurable_fst.prodMk (hcm.comp (((hper n).comp measurable_fst).prodMk measurable_snd)))
  have hproj : ∀ n, Measurable fun x : (O.Out × Ω) × (ℕ → I) => (x.1.1, x.2 n) := fun n => by fun_prop
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun n => (hfn n).comp (hproj n)).prodMk (htree.comp measurable_fst)
  refine ⟨ι, hι, ((O.law.prod T.law).prod U).map Φ, ⟨inferInstance, fun n => ?_, ?_⟩, ?_⟩
  · have e1 : MeasurePreserving (fun x : (O.Out × Ω) × (ℕ → I) => (x.1.1, x.2 n)) ((O.law.prod T.law).prod U) (O.law.prod volume) :=
      measurePreserving_fst.prod (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n)
    rw [Measure.map_map (by fun_prop) hΦ]
    change Measure.map ((fun x : O.Out × I => O.fill n x.1 (c (O.per n x.1) x.2)) ∘ fun x : (O.Out × Ω) × (ℕ → I) => (x.1.1, x.2 n)) _ = _
    rw [← Measure.map_map (hfn n) (hproj n), e1.map_eq]
    have e2 := bind_map_eq O.law (volume : Measure I) (Θ := fun o u => O.fill n o (c (O.per n o) u)) (hfn n)
    refine e2.symm.trans (Eq.trans ?_ (hfl n))
    congr 1
    funext o
    have ho : Measurable (O.fill n o) := (hfill n).comp measurable_prodMk_left
    rw [← hc2 (O.per n o), Measure.map_map ho (hc1 _)]
    rfl
  · rw [Measure.map_map measurable_snd hΦ]
    change Measure.map (Function.uncurry O.tree ∘ Prod.fst) _ = _
    rw [← Measure.map_map htree measurable_fst]
    change ((((O.law.prod T.law).prod U).fst).map _) = _
    rw [Measure.fst_prod]; exact htl
  · have hF : StandardBorelSpace FDisk := inferInstance
    have hF' : StandardBorelSpace (ℕ → FDisk) := StandardBorelSpace.pi_countable
    refine P192.ae_map_push hΦ ?_
    have g1 : ∀ᵐ u ∂U, ∀ n p, (c p (u n)).1.1 = p := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun p => ?_
      have g2 := finiteLaw_perimeter p
      rw [← hc2 p] at g2
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n).quasiMeasurePreserving.ae
        (ae_of_ae_map (hc1 p).aemeasurable g2)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae, Measure.quasiMeasurePreserving_snd.ae g1] with x hx hu
    obtain ⟨L, g3, g4, g5, g6⟩ := hx (fun n => c (O.per n x.1.1) (x.2 n)) fun n => hu n _
    refine ⟨L, funext g3, g4, g5, fun j hj ε hε => ?_⟩
    have g7 := g6 j hj
    simp only [reduceCtorEq, ite_false] at g7
    exact g7 ε hε

end CriticalFK.P488
#print axioms CriticalFK.P488.StepOpen_of
#print axioms CriticalFK.P488.StepCoupling_of
