import CriticalFK.P488Fill

/-! P488: the sample space of the step: a sample `ω₀` (it gives the length path), uniform numbers, samples for the jumps.
The tree is rebuilt from path, jump samples and noise. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

abbrev Out (Ω : Type) := (Ω × I) × (((ℕ ⊕ ℕ → Ω) × (ℕ → ℕ → I)) × ((ℕ → I) × I))

variable {Ω : Type} [MeasurableSpace Ω]

def outLaw (T : TreeSpace Ω) : Measure (Out Ω) :=
  (T.law.prod volume).prod (((Measure.infinitePi fun _ : ℕ ⊕ ℕ => T.law).prod
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => volume)).prod
      ((Measure.infinitePi fun _ : ℕ => volume).prod volume))

/-- Words and limit path. -/
def wordsOf (T : TreeSpace Ω) (W : S07.CornerPath → I → ℕ → Word) (a : Ω × I) : (ℕ → Word) × S07.CornerPath :=
  (W (T.path a.1) a.2, T.path a.1)

/-- What the disk number `n` uses. -/
def level (T : TreeSpace Ω) (W : S07.CornerPath → I → ℕ → Word) (n : ℕ) (o : Out Ω) : State × (Seeds Ω × I) :=
  (((wordsOf T W o.1).1 n, (wordsOf T W o.1).2), ((o.2.1.1, o.2.1.2 n), o.2.2.1 n))

/-- The samples for the jumps, the picked one replaced. -/
def mix (pick : S07.CornerPath → Option ℕ) (v : S07.CornerPath) (Θ : ℕ ⊕ ℕ → Ω) (ω : Ω) : ℕ → Ω :=
  fun j => if pick v = some j then ω else Θ (.inl j)

variable {T : TreeSpace Ω} {W : S07.CornerPath → I → ℕ → Word} {Q : Measure ((ℕ → Word) × S07.CornerPath)}
  {pick : S07.CornerPath → Option ℕ}

lemma path_law (hT : IsDiskTree T) : MeasurePreserving T.path T.law (S07.uniformSplitLaw 1) := by
  have := hT.1
  have h := hT.2.2.2.2.2.2.1
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have hP : IsProbabilityMeasure ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) := by
    rw [← h]; infer_instance
  refine ⟨hT.2.2.1, ?_⟩
  have e := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map measurable_fst hm] at e
  refine e.trans ?_
  change Measure.fst _ = _
  rw [Measure.fst_prod]

lemma split_prob (hT : IsDiskTree T) : IsProbabilityMeasure (S07.uniformSplitLaw 1) := by
  have := hT.1
  rw [← (path_law hT).map_eq]; infer_instance

lemma words_law (hT : IsDiskTree T) (hW : Measurable (Function.uncurry W))
    (hQ : ((S07.uniformSplitLaw 1).prod (volume : Measure I)).map (fun z => (W z.1 z.2, z.1)) = Q) :
    MeasurePreserving (wordsOf T W) (T.law.prod volume) Q := by
  have := hT.1
  have := split_prob hT
  have h1 : MeasurePreserving (fun z : S07.CornerPath × I => (W z.1 z.2, z.1)) ((S07.uniformSplitLaw 1).prod volume) Q :=
    ⟨hW.prodMk measurable_fst, hQ⟩
  exact h1.comp ((path_law hT).prod (MeasurePreserving.id volume))

/-- The law of word and path at the level `n`. -/
def stateLaw (Q : Measure ((ℕ → Word) × S07.CornerPath)) (n : ℕ) : Measure State := Q.map fun z => (z.1 n, z.2)
instance [IsProbabilityMeasure Q] (n : ℕ) : IsProbabilityMeasure (stateLaw Q n) := by unfold stateLaw; infer_instance

lemma level_law [IsProbabilityMeasure Q] (hT : IsDiskTree T) (hw : MeasurePreserving (wordsOf T W) (T.law.prod volume) Q) (n : ℕ) :
    MeasurePreserving (level T W n) (outLaw T) ((stateLaw Q n).prod ((seedsLaw T).prod volume)) := by
  have := hT.1
  have h1 : MeasurePreserving (fun z : (ℕ → Word) × S07.CornerPath => (z.1 n, z.2)) Q (stateLaw Q n) := ⟨by fun_prop, rfl⟩
  have h2 := measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => (volume : Measure I)) n
  have h3 := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n
  have h4 : MeasurePreserving (fun z : (ℕ → I) × I => z.1 n)
      ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod volume) volume := h3.comp measurePreserving_fst
  exact (h1.comp hw).prod (((MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ⊕ ℕ => T.law)).prod h2).prod h4)

lemma mix_law (hT : IsDiskTree T) (v : S07.CornerPath) :
    MeasurePreserving (fun z : (ℕ ⊕ ℕ → Ω) × Ω => mix pick v z.1 z.2) ((Measure.infinitePi fun _ : ℕ ⊕ ℕ => T.law).prod T.law)
      (Measure.infinitePi fun _ : ℕ => T.law) := by
  have := hT.1
  have h1 := select_law (J := ℕ ⊕ ℕ) (K := ℕ) T.law (e := Sum.inl) Sum.inl_injective
  cases hp : pick v with
  | none =>
    have e : (fun z : (ℕ ⊕ ℕ → Ω) × Ω => mix pick v z.1 z.2) = (fun (x : ℕ ⊕ ℕ → Ω) (i : ℕ) => x (Sum.inl i)) ∘ Prod.fst := by
      funext z j; simp [mix, hp]
    rw [e]; exact h1.comp measurePreserving_fst
  | some i =>
    convert (update_law (fun _ : ℕ => T.law) i).comp (h1.prod (MeasurePreserving.id T.law)) using 1
    funext z j
    simp only [mix, hp, Option.some.injEq, Function.comp, Function.update_apply, Prod.map, id]
    simp [eq_comm]

/-- The tree over a filled hole. -/
def treeOf (T : TreeSpace Ω) (pick : S07.CornerPath → Option ℕ) (f : S07.CornerPath × (ℕ → Ω) → I → Ω) (o : Out Ω) (ω : Ω) : Ω :=
  f (T.path o.1.1, mix pick (T.path o.1.1) o.2.1.1 ω) o.2.2.2

lemma measurable_mix (hp : Measurable pick) :
    Measurable fun x : S07.CornerPath × ((ℕ ⊕ ℕ → Ω) × Ω) => mix pick x.1 x.2.1 x.2.2 := by
  refine Measurable.of_eval fun j => ?_
  exact Measurable.ite ((hp.comp measurable_fst) (measurableSet_singleton (some j))) measurable_snd.snd
    ((measurable_pi_apply (Sum.inl j : ℕ ⊕ ℕ)).comp measurable_snd.fst)

lemma frame_law (hT : IsDiskTree T) (hp : Measurable pick) :
    MeasurePreserving (fun x : Out Ω × Ω => ((T.path x.1.1.1, mix pick (T.path x.1.1.1) x.1.2.1.1 x.2), x.1.2.2.2))
      ((outLaw T).prod T.law) (((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)).prod volume) := by
  have := hT.1
  have := split_prob hT
  let P0 := Measure.infinitePi fun _ : ℕ ⊕ ℕ => T.law
  have h1 : MeasurePreserving (fun a : Ω × I => T.path a.1) (T.law.prod volume) (S07.uniformSplitLaw 1) :=
    (path_law hT).comp measurePreserving_fst
  have h2 : MeasurePreserving (Prod.map Prod.fst Prod.snd : ((ℕ ⊕ ℕ → Ω) × (ℕ → ℕ → I)) × ((ℕ → I) × I) → (ℕ ⊕ ℕ → Ω) × I)
      ((P0.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => volume)).prod
        ((Measure.infinitePi fun _ : ℕ => volume).prod volume)) (P0.prod volume) :=
    measurePreserving_fst.prod measurePreserving_snd
  have h3 := (h1.prod h2).prod (MeasurePreserving.id T.law)
  have h4 := rearr (S07.uniformSplitLaw 1) P0 (volume : Measure I) T.law
  have h5 : MeasurePreserving (fun x : S07.CornerPath × ((ℕ ⊕ ℕ → Ω) × Ω) => (x.1, mix pick x.1 x.2.1 x.2.2))
      ((S07.uniformSplitLaw 1).prod (P0.prod T.law)) ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) :=
    (MeasurePreserving.id (S07.uniformSplitLaw 1)).skew_product (g := fun v (z : (ℕ ⊕ ℕ → Ω) × Ω) => mix pick v z.1 z.2) (measurable_mix hp)
      (.of_forall fun v => (mix_law hT v).map_eq)
  exact (h5.prod (MeasurePreserving.id volume)).comp (h4.comp h3)

/-- **The tree is rebuilt** from path, jump samples and noise; path and shifts are the given ones. -/
theorem exists_tree [StandardBorelSpace Ω] (hT : IsDiskTree T) (hp : Measurable pick) {P : Ω → Prop} (hP : ∀ᵐ ω ∂T.law, P ω) :
    ∃ f : S07.CornerPath × (ℕ → Ω) → I → Ω, Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry (treeOf T pick f)) ∧
      ((outLaw T).prod T.law).map (Function.uncurry (treeOf T pick f)) = T.law ∧
      ∀ᵐ x ∂(outLaw T).prod T.law, P (treeOf T pick f x.1 x.2) ∧ T.path (treeOf T pick f x.1 x.2) = T.path x.1.1.1 ∧
        ∀ j, T.shift j (treeOf T pick f x.1 x.2) = mix pick (T.path x.1.1.1) x.1.2.1.1 x.2 j := by
  have := hT.1
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have hm' : Measurable fun ω => (ω, (T.path ω, fun n => T.shift n ω)) := measurable_id.prodMk hm
  obtain ⟨f, hf, h1⟩ := P191.noise (Q := T.law.map fun ω => (ω, (T.path ω, fun n => T.shift n ω)))
  rw [Measure.map_map measurable_snd hm'] at h1
  change ((T.law.map fun ω => (T.path ω, fun n => T.shift n ω)).prod volume).map _ = _ at h1
  rw [hT.2.2.2.2.2.2.1] at h1
  have h2 := frame_law hT hp
  have hfm : Measurable fun z : (S07.CornerPath × (ℕ → Ω)) × I => (f z.1 z.2, z.1) := hf.prodMk measurable_fst
  have h3 : MeasurePreserving (fun x : Out Ω × Ω => (treeOf T pick f x.1 x.2, (T.path x.1.1.1, mix pick (T.path x.1.1.1) x.1.2.1.1 x.2)))
      ((outLaw T).prod T.law) (T.law.map fun ω => (ω, (T.path ω, fun n => T.shift n ω))) :=
    (⟨hfm, h1⟩ : MeasurePreserving _ _ _).comp h2
  refine ⟨f, hf, h3.measurable.fst, ?_, ?_⟩
  · have h4 := congrArg (Measure.map Prod.fst) h3.map_eq
    rw [Measure.map_map measurable_fst h3.measurable, Measure.map_map measurable_fst hm'] at h4
    exact h4.trans Measure.map_id
  · have h5 : ∀ᵐ y ∂T.law.map (fun ω => (ω, (T.path ω, fun n => T.shift n ω))),
        P y.1 ∧ T.path y.1 = y.2.1 ∧ ∀ j, T.shift j y.1 = y.2.2 j :=
      P192.ae_map_push hm' (hP.mono fun ω hω => ⟨hω, rfl, fun j => rfl⟩)
    rw [← h3.map_eq] at h5
    exact (ae_of_ae_map h3.measurable.aemeasurable h5).mono fun x hx => hx

end CriticalFK.P488
#print axioms CriticalFK.P488.exists_tree
#print axioms CriticalFK.P488.level_law
