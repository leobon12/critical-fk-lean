import CriticalFK.P488
import CriticalFK.P480Run
import CriticalFK.P480Fresh
import CriticalFK.P483Uniform
import CriticalFK.P483Tail
import CriticalFK.P711Assemble
import CriticalFK.P493Plan

/-! P711: **one step of the coupling with resolved children**, `P493.Gap1`. The construction is that of `P488.StepOpen_of`;
the kernels of the matched pieces come from the conclusion of `DiskTheorem`, so that `FullNear` is kept. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P711
open S48 P488

-- The σ-algebra on `Option ℕ` in `StepOpen`, `Gap1` and P488 is `IGBlueprint.optionSigma`.
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

variable {Ω : Type} [MeasurableSpace Ω]

/-- `P493.planResolved` is the case `d = 0`. -/
def Resolved (O : OpenStep Ω) (T : TreeSpace Ω) (d : ℕ) (pick : S07.CornerPath → Option ℕ) : Prop :=
    ∀ᵐ z ∂O.law.prod T.law, ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = O.per n z.1) →
      ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C n)) ∧ Level T (O.tree z.1 z.2) L ∧
        LateSmall T (O.tree z.1 z.2) L ∧ ∀ j, (T.piece (O.tree z.1 z.2) j).isSome →
          if pick (T.path (O.tree z.1 z.2)) = some j then
            T.shift j (O.tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
          else ∀ ε > 0, ∀ᶠ n in atTop, FullNear T d ε (L.child j n) (T.shift j (O.tree z.1 z.2))

/-- The last clause of `OpenStep.Valid` from the resolved one. -/
lemma near_of_full {T : TreeSpace Ω} {d : ℕ} {pick : S07.CornerPath → Option ℕ} {X : Type} [MeasurableSpace X]
    {ν : Measure (X × Ω)} {per : ℕ → X → ℕ} {fill : ℕ → X → FDisk → FDisk} {tree : X → Ω → Ω}
    (h : ∀ᵐ z ∂ν, ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = per n z.1) →
      ∃ L : LevelData, (∀ n, L.x n = fill n z.1 (C n)) ∧ Level T (tree z.1 z.2) L ∧
        LateSmall T (tree z.1 z.2) L ∧ ∀ j, (T.piece (tree z.1 z.2) j).isSome →
          if pick (T.path (tree z.1 z.2)) = some j then
            T.shift j (tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
          else ∀ ε > 0, ∀ᶠ n in atTop, FullNear T d ε (L.child j n) (T.shift j (tree z.1 z.2))) :
    ∀ᵐ z ∂ν, ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = per n z.1) →
      ∃ L : LevelData, (∀ n, L.x n = fill n z.1 (C n)) ∧ Level T (tree z.1 z.2) L ∧
        LateSmall T (tree z.1 z.2) L ∧ ∀ j, (T.piece (tree z.1 z.2) j).isSome →
          if pick (T.path (tree z.1 z.2)) = some j then
            T.shift j (tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
          else ∀ ε > 0, ∀ᶠ n in atTop, Near T d ε (L.child j n) (T.shift j (tree z.1 z.2)) := by
  filter_upwards [h] with z hz C hC
  obtain ⟨L, h1, h2, h3, h4⟩ := hz C hC
  refine ⟨L, h1, h2, h3, fun j hj => ?_⟩
  have h5 := h4 j hj
  split_ifs at h5 ⊢ with hp
  · exact h5
  · exact fun ε hε => (h5 ε hε).mono fun n hn => FullNear.near hn

/-- **One step of the coupling with at most one open piece and resolved children**, at every depth. -/
theorem open_full [StandardBorelSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T) {d : ℕ} (hc : CoupledFull T d)
    {pick : S07.CornerPath → Option ℕ} (hp : Measurable pick)
    (hpick : ∀ᵐ v ∂S07.uniformSplitLaw 1, ∀ j, pick v = some j → (S07.jumpEnumeration v j).isSome)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ O : OpenStep Ω, O.Valid T d pick (k ∘ ι) ∧ O.Exterior T pick (k ∘ ι) ∧
      Resolved O T d pick := by
  have h1 := P480.ExplorationExists_of
  have h2 := P480.FiniteFresh_of
  have h3 := P483.UniformStart_of
  have h4 := P483.TailSmall_of
  have := P163.countable_step
  have := P163.countable_lengths
  have := hT.1
  obtain ⟨H, B, δ, hH, hH', hB, he0, hδ, hN⟩ := exists_kernel_full hT hc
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
  have hfull : ∀ᵐ z ∂(outLaw T).prod T.law, ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = perim (sg n) pick (level T W n z.1).1) →
      ∃ L : LevelData, (∀ n, L.x n = fillAt (sg n) pick H S (R n) (level T W n z.1) (C n)) ∧
        Level T (treeOf T pick f z.1 z.2) L ∧ LateSmall T (treeOf T pick f z.1 z.2) L ∧
        ∀ j, (T.piece (treeOf T pick f z.1 z.2) j).isSome →
          if pick (T.path (treeOf T pick f z.1 z.2)) = some j then
            T.shift j (treeOf T pick f z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
          else ∀ ε > 0, ∀ᶠ n in atTop, FullNear T d ε (L.child j n) (T.shift j (treeOf T pick f z.1 z.2)) := by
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
    exact assemble_full hs (hk.comp hι.tendsto_atTop) hδ hN C hC
  -- one disk of each perimeter, to read the volume of the outside
  choose C₀ hC₀ using fun p => (finiteLaw_perimeter p).exists
  refine ⟨ι, hι, ⟨Out Ω, inferInstance, outLaw T, fun n o => perim (sg n) pick (level T W n o).1,
    fun n o => fillAt (sg n) pick H S (R n) (level T W n o), treeOf T pick f⟩, ⟨inferInstanceAs (StandardBorelSpace (Out Ω)), hOP,
    fun n => (measurable_perim (hsg n) hp).comp (hlev n).measurable.fst, fun n => ?_, hft, fun n => ?_, htl, near_of_full hfull⟩,
    ⟨⟨fun n o => vol (fillAt (sg n) pick H S (R n) (level T W n o) (C₀ (perim (sg n) pick (level T W n o).1))).1 -
      vol (C₀ (perim (sg n) pick (level T W n o).1)).1, fun n => ?_, a2.mono fun o ho n => exterior_level (ho n) (hC₀ _)⟩,
    fun o => T.path o.1.1, fun o j => o.2.1.1 (.inl j), hT.2.2.1.comp measurable_fst.fst, fun j => by fun_prop, ?_⟩, hfull⟩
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

/-- **Gap 1 of the plan of P493.** -/
theorem Gap1_of : CriticalFK.P493.Gap1 := by
  intro _ hD Ω _ _ T hT pick hp hpick k hk
  exact open_full hT (hD Ω T hT 0) hp hpick hk

end CriticalFK.P711
#print axioms CriticalFK.P711.open_full
#print axioms CriticalFK.P711.Gap1_of
