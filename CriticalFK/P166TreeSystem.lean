import CriticalFK.P166TreeLaws
import CriticalFK.P166Family

/-! The system of experiments used for one generation: an idle step, the reference route, and
a target tree with less fuel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

lemma ConvStarts_sub {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} {ι : ℕ → ℕ}
    (hι : StrictMono ι) (h : ConvergingStarts P b z) : ConvergingStarts (P ∘ ι) (b ∘ ι) z :=
  ⟨fun _ => h.1 _, h.2.1.comp hι.tendsto_atTop, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1.comp hι.tendsto_atTop, h.2.2.2.2.2.comp hι.tendsto_atTop⟩

lemma ConvStarts_congr {P : ℕ → ℝ} {b b' : ℕ → SideLengths} {z : ℝ × ℝ}
    (hb : ∀ᶠ n in atTop, b n = b' n) (h : ConvergingStarts P b z) : ConvergingStarts P b' z :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.congr' (hb.mono fun n hn => by simp only [hn]),
    h.2.2.2.2.2.congr' (hb.mono fun n hn => by simp only [hn])⟩

variable {k : ℕ}

lemma TreeConv.sub {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} {r : ℕ → Fin k → DiscreteRequest}
    {q : Fin k → RealRequest} {ι : ℕ → ℕ} (hι : StrictMono ι) (h : TreeConv P b z r q) :
    TreeConv (P ∘ ι) (b ∘ ι) z (r ∘ ι) q := by
  refine ⟨ConvStarts_sub hι h.starts, h.valid, fun i => ?_⟩
  have hn := h.near i
  cases hq : q i with
  | none =>
    rw [hq] at hn
    exact fun ε hε => hι.tendsto_atTop.eventually (hn ε hε)
  | some x =>
    rw [hq] at hn
    obtain ⟨m, h1, h2⟩ := hn
    exact ⟨m ∘ ι, hι.tendsto_atTop.eventually h1, h2.comp hι.tendsto_atTop⟩

lemma TreeConv.congr {P : ℕ → ℝ} {b b' : ℕ → SideLengths} {z : ℝ × ℝ}
    {r r' : ℕ → Fin k → DiscreteRequest} {q : Fin k → RealRequest}
    (hb : ∀ᶠ n in atTop, b n = b' n ∧ r n = r' n) (h : TreeConv P b z r q) :
    TreeConv P b' z r' q := by
  refine ⟨ConvStarts_congr (hb.mono fun _ h => h.1) h.starts, h.valid, fun i => ?_⟩
  have hn := h.near i
  cases hq : q i with
  | none =>
    rw [hq] at hn
    intro ε hε
    filter_upwards [hn ε hε, hb] with n g1 g2 o ho
    rw [← g2.1]; exact g1 o (by rw [g2.2]; exact ho)
  | some x =>
    rw [hq] at hn
    obtain ⟨m, h1, h2⟩ := hn
    refine ⟨m, ?_, h2⟩
    filter_upwards [h1, hb] with n g1 g2
    rw [← g2.1, ← g2.2]; exact g1

/-- Number of requests of positive height. -/
def reqCount (q : Fin k → RealRequest) : ℕ := (Finset.univ.filter fun i => q i ≠ none).card

/-- The coupling theorem for trees with `fuel` generations. -/
def TreeGood (k fuel : ℕ) : Prop :=
  ∀ P b z (r : ℕ → Fin k → DiscreteRequest) (q : Fin k → RealRequest), TreeConv P b z r q →
    reqCount q < fuel → ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath)),
      IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = targetTreeLaw fuel (b (ι n)) (r (ι n))) ∧
      μ.map Prod.snd = realTargetTreeLaw fuel z q ∧
      ∀ᵐ x ∂μ, FamilyMarked (P ∘ ι) (b ∘ ι) (r ∘ ι) x.1 x.2

abbrev DData (k : ℕ) := Fin 3 × SideLengths × (Fin k → DiscreteRequest)
abbrev RData (k : ℕ) := Fin 3 × (ℝ × ℝ) × (Fin k → RealRequest)

def deadD : Fin k → PeelingSequence := fun _ _ => none
def deadR : Fin k → S07.CornerPath := fun _ => emptyCorner

/-- Replace a measure which is not a probability by a point mass. -/
def probize {E : Type} [MeasurableSpace E] (e : E) (μ : Measure E) : Measure E :=
  if μ univ = 1 then μ else Measure.dirac e

lemma probize_prob {E : Type} [MeasurableSpace E] (e : E) (μ : Measure E) :
    IsProbabilityMeasure (probize e μ) := by
  unfold probize; split_ifs with h
  · exact ⟨h⟩
  · infer_instance

lemma probize_eq {E : Type} [MeasurableSpace E] (e : E) (μ : Measure E) [IsProbabilityMeasure μ] :
    probize e μ = μ := by unfold probize; rw [ite_eq_left measure_univ]

lemma measurable_probize {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω] (e : E)
    {f : Ω → Measure E} (hf : Measurable f) : Measurable fun ω => probize e (f ω) :=
  Measurable.ite (((Measure.measurable_coe .univ).comp hf) (measurableSet_singleton 1)) hf
    measurable_const

def discLaw (fuel : ℕ) (x : DData k) : Measure (Fin k → PeelingSequence) :=
  if x.1 = 0 then Measure.dirac deadD
  else if x.1 = 1 then (peelingSequenceLaw x.2.1).map fun w _ => w
  else targetTreeLaw fuel x.2.1 x.2.2

def realLaw0 (fuel : ℕ) (x : RData k) : Measure (Fin k → S07.CornerPath) :=
  if x.1 = 0 then Measure.dirac deadR
  else if x.1 = 1 then (S07.cornerLaw x.2.1).map fun v _ => v
  else realTargetTreeLaw fuel x.2.1 x.2.2

def realLaw (fuel : ℕ) (x : RData k) : Measure (Fin k → S07.CornerPath) :=
  probize deadR (realLaw0 fuel x)

lemma measurable_realLaw (h : S07.L5_1) (fuel : ℕ) : Measurable (realLaw (k := k) fuel) := by
  refine measurable_probize _ ?_
  refine Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const
    (Measurable.ite (measurable_fst (measurableSet_singleton 1)) ?_ ?_)
  · have hc : Measurable fun (v : S07.CornerPath) (_ : Fin k) => v :=
      Measurable.of_eval fun _ => measurable_id
    exact (Measure.measurable_map _ hc).comp ((measurable_cornerLaw h).comp measurable_snd.fst)
  · exact (measurable_realTree h k fuel).comp measurable_snd

def treeStart (x : DData k) (j : Fin k) : SideLengths :=
  if x.1 = 1 then x.2.1 else requestStart x.2.1 (x.2.2 j)

/-- Convergence of the data of one step. -/
def TreeData (fuel : ℕ) (P : ℕ → ℝ) (b : ℕ → DData k) (z : RData k) : Prop :=
  (∀ n, 1 < P n) ∧ (z.1 = 0 ∨
    (z.1 = 1 ∧ (∀ᶠ n in atTop, (b n).1 = 1) ∧ ConvergingStarts P (fun n => (b n).2.1) z.2.1) ∨
    (z.1 = 2 ∧ (∀ᶠ n in atTop, (b n).1 = 2) ∧
      TreeConv P (fun n => (b n).2.1) z.2.1 (fun n => (b n).2.2) z.2.2 ∧ reqCount z.2.2 < fuel))

lemma TreeData.sub {fuel : ℕ} {P : ℕ → ℝ} {b : ℕ → DData k} {z : RData k} {ι : ℕ → ℕ}
    (hι : StrictMono ι) (h : TreeData fuel P b z) : TreeData fuel (P ∘ ι) (b ∘ ι) z := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun n => h1 _, ?_⟩
  rcases h2 with g | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩
  · exact Or.inl g
  · exact Or.inr (Or.inl ⟨g1, hι.tendsto_atTop.eventually g2,
      ConvStarts_sub (b := fun n => (b n).2.1) hι g3⟩)
  · exact Or.inr (Or.inr ⟨g1, hι.tendsto_atTop.eventually g2,
      TreeConv.sub (b := fun n => (b n).2.1) (r := fun n => (b n).2.2) hι g3, g4⟩)

lemma discLaw_prob (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (fuel : ℕ) (x : DData k) :
    IsProbabilityMeasure (discLaw fuel x) := by
  unfold discLaw
  have := hp x.2.1
  split_ifs
  · infer_instance
  · infer_instance
  · exact disc_prob hp fuel _ _

lemma realLaw_prob (fuel : ℕ) (x : RData k) : IsProbabilityMeasure (realLaw fuel x) :=
  probize_prob _ _

def treeSys (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (k fuel : ℕ) :
    Sys (Fin k → PeelingSequence) (Fin k → S07.CornerPath) (DData k) (RData k) :=
  famSys treeStart (discLaw fuel) (realLaw fuel) (discLaw_prob hp fuel) (realLaw_prob fuel)
    (measurable_realLaw h fuel) (TreeData fuel) TreeData.sub

lemma treeSys_marked (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (fuel : ℕ)
    {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {b : ℕ → DData k} {w : ℕ → Fin k → PeelingSequence}
    {v : Fin k → S07.CornerPath} : (treeSys h hp k fuel).Marked P b w v ↔
      ∀ j, MarkedPreterminal P (fun n => treeStart (b n) j) (fun n => w n j) (v j) :=
  famRel_iff hP

theorem treeSys_approx (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) {fuel : ℕ} (H : TreeGood k fuel) : (treeSys h hp k fuel).Approx := by
  refine Sys.approx_of_coupling _ fun P b z hc => ?_
  have hc : TreeData fuel P b z := hc
  obtain ⟨hP, h0 | ⟨h1, hb, hs⟩ | ⟨h3, hb, hs, hcard⟩⟩ := hc
  · -- the idle step
    have := discLaw_prob (k := k) hp fuel
    have hr : realLaw fuel z = Measure.dirac deadR := by
      unfold realLaw realLaw0; rw [ite_eq_left h0]; exact probize_eq _ _
    refine ⟨id, strictMono_id, (Measure.infinitePi fun n => discLaw fuel (b n)).prod
      (Measure.dirac deadR), inferInstance, fun n => ?_, ?_, ?_⟩
    · have e : (fun x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) => x.1 n) =
          (fun x : ℕ → Fin k → PeelingSequence => x n) ∘ Prod.fst := rfl
      rw [e, ← Measure.map_map (measurable_pi_apply n) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact Measure.infinitePi_map_eval _ n
    · rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hr.symm
    · have hall : ∀ w : ℕ → Fin k → PeelingSequence,
          (treeSys h hp k fuel).Marked (P ∘ id) (b ∘ id) w deadR := fun w =>
        (treeSys_marked h hp fuel fun n => hP _).2 fun j => empty_marked _ _ _
      have hset : MeasurableSet {x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) |
          ∀ τ, (treeSys h hp k fuel).cell τ x.2 = (treeSys h hp k fuel).cell τ deadR} := by
        simp only [ofPred_forall]
        exact .iInter fun τ => (((treeSys h hp k fuel).cell_meas τ).comp measurable_snd)
          (measurableSet_singleton _)
      have hae : ∀ᵐ x ∂(Measure.infinitePi fun n => discLaw fuel (b n)).prod (Measure.dirac deadR),
          ∀ τ, (treeSys h hp k fuel).cell τ x.2 = (treeSys h hp k fuel).cell τ deadR := by
        rw [Measure.prod_dirac]
        exact (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable hset).2
          (.of_forall fun w τ => rfl)
      filter_upwards [hae] with x hx τ
      rw [hx τ]; exact hall x.1 τ
  · -- the reference route
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    have hsh : StrictMono fun n => n + N := fun _ _ h => Nat.add_lt_add_right h N
    obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := h2 _ _ _ (ConvStarts_sub hsh hs)
    have hcD : Measurable fun (w : PeelingSequence) (_ : Fin k) => w :=
      Measurable.of_eval fun _ => measurable_id
    have hcR : Measurable fun (v : S07.CornerPath) (_ : Fin k) => v :=
      Measurable.of_eval fun _ => measurable_id
    let X : (ℕ → PeelingSequence) × S07.CornerPath →
        (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) :=
      fun x => (fun n _ => x.1 n, fun _ => x.2)
    have hX : Measurable X := (Measurable.of_eval fun n => hcD.comp
      ((measurable_pi_apply n).comp measurable_fst)).prodMk (hcR.comp measurable_snd)
    refine ⟨fun n => ι n + N, hsh.comp hι, μ.map X, inferInstance, fun n => ?_, ?_, ?_⟩
    · have hn : Measurable fun x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) => x.1 n :=
        (measurable_pi_apply n).comp measurable_fst
      have hn' : Measurable fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n :=
        (measurable_pi_apply n).comp measurable_fst
      rw [Measure.map_map hn hX]
      change μ.map ((fun (w : PeelingSequence) (_ : Fin k) => w) ∘ fun x => x.1 n) = discLaw fuel _
      rw [← Measure.map_map hcD hn', m1 n]
      unfold discLaw
      have := hN (ι n + N) (by omega)
      rw [this]; simp
    · rw [Measure.map_map measurable_snd hX]
      change μ.map ((fun (v : S07.CornerPath) (_ : Fin k) => v) ∘ Prod.snd) = realLaw fuel z
      rw [← Measure.map_map hcR measurable_snd, m2]
      have hpr := (h.2 z.2.1 ⟨hs.2.2.1, hs.2.2.2.1⟩).1.1
      unfold realLaw realLaw0
      rw [h1]
      simp only [one_ne_zero, ite_false, ite_true]
      exact (probize_eq _ _).symm
    · have hset : MeasurableSet {x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) |
          (treeSys h hp k fuel).Marked (P ∘ fun n => ι n + N) (b ∘ fun n => ι n + N) x.1 x.2} :=
        Sys.measurableSet_marked _ _ _
      refine (ae_map_iff hX.aemeasurable hset).2 ?_
      filter_upwards [m3] with x hx
      refine (treeSys_marked h hp fuel fun n => hP _).2 fun j => ?_
      refine marked_congr (.of_forall fun n => ?_) (.of_forall fun _ => rfl) hx
      have := hN (ι n + N) (by omega)
      simp only [treeStart, Function.comp_apply, this, ite_true]
  · -- a smaller tree
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    have hsh : StrictMono fun n => n + N := fun _ _ h => Nat.add_lt_add_right h N
    obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := H _ _ _ _ _ (hs.sub hsh) hcard
    refine ⟨fun n => ι n + N, hsh.comp hι, μ, hμ, fun n => ?_, ?_, ?_⟩
    · rw [m1 n]
      change _ = discLaw fuel _
      unfold discLaw
      have := hN (ι n + N) (by omega)
      simp only [Function.comp_apply, this]
      simp
    · rw [m2]
      change _ = realLaw fuel z
      have hpr := real_prob h fuel (z := z.2.1) ⟨hs.starts.2.2.1, hs.starts.2.2.2.1⟩ hs.valid
      unfold realLaw realLaw0
      rw [h3]
      simp only [Fin.reduceEq, ite_false]
      exact (probize_eq _ _).symm
    · filter_upwards [m3] with x hx
      refine (treeSys_marked h hp fuel fun n => hP _).2 fun j => ?_
      refine marked_congr (.of_forall fun n => ?_) (.of_forall fun _ => rfl) (hx j)
      have := hN (ι n + N) (by omega)
      simp only [treeStart, Function.comp_apply, this]
      simp

end CriticalFK.P166
