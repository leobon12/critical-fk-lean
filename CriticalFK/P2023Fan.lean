import CriticalFK.P2023Law
import CriticalFK.P1691Apart
import CriticalFK.P1691Labels
import CriticalFK.P1230Null
import CriticalFK.P483Area

/-! P2023: at every node of a fan the unit areas of the children which are cut off near the target on the right side have the empirical law of the area of
the unit disk (`lln_ae`): given the path these children are disks of independent fans. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2023
open S48 S07 P660 P1691

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Law of the area of the unit disk. -/
def areaLaw : Measure ℝ := unitLaw.map LoopDisk.totalArea
def cdfA (s : ℝ) : ℝ := areaLaw.real (Iic s)

/-- The jump number n of v cuts off an arc of the right side, at distance at most δ from the target. -/
def Cuts (v : CornerPath) (δ : ℝ) (n : ℕ) : Prop :=
  (jumpEnumeration v n).isSome ∧ (jumpAt v n).2 = .right ∧ sideJump v (jumpAt v n).2 (jumpAt v n).1 < 0 ∧
    sidePath v .right (jumpAt v n).1 < P908.lowM v .right (jumpAt v n).1 ∧ P908.lowM v .right (jumpAt v n).1 ≤ δ

/-- The children which are cut off near the target, a function of the path alone. -/
def Kp (v : CornerPath) (δ : ℝ) : Set ℕ := {i | Cuts v δ (P908.rankM v i)}

theorem read_path {f : CornerPath → ℝ≥0 → ℝ} (hf : Measurable fun p : CornerPath × ℝ≥0 => f p.1 p.2) {g : CornerPath → ℝ≥0} (hg : Measurable g) :
    Measurable fun v : CornerPath => f v (g v) := hf.comp (measurable_id.prodMk hg)

theorem measurableSet_cuts (δ : ℝ) (n : ℕ) : MeasurableSet {v | Cuts v δ n} := by
  have hj : Measurable fun v : CornerPath => (jumpAt v n).1 := (measurable_jumpAt n).fst
  have h1 : Measurable fun v : CornerPath => sidePath v .right (jumpAt v n).1 :=
    read_path (f := fun v t => sidePath v .right t) (P142.measurable_side_joint .right) hj
  have h2 : Measurable fun v : CornerPath => P908.lowM v .right (jumpAt v n).1 :=
    read_path (f := fun v t => P908.lowM v .right t) (P908.measurable_lowM .right) hj
  have m1 : MeasurableSet {v : CornerPath | (jumpEnumeration v n).isSome} := P908.measurableSet_some n
  have m2 : MeasurableSet {v : CornerPath | (jumpAt v n).2 = .right} := (measurable_jumpAt n).snd (measurableSet_singleton _)
  have m3 : MeasurableSet {v : CornerPath | sideJump v (jumpAt v n).2 (jumpAt v n).1 < 0} := measurableSet_lt (measurable_height n) measurable_const
  have m4 := measurableSet_lt h1 h2
  have m5 := measurableSet_le h2 (measurable_const (a := δ))
  have e : {v | Cuts v δ n} = {v : CornerPath | (jumpEnumeration v n).isSome} ∩ ({v : CornerPath | (jumpAt v n).2 = .right} ∩
    ({v : CornerPath | sideJump v (jumpAt v n).2 (jumpAt v n).1 < 0} ∩ ({v | sidePath v .right (jumpAt v n).1 < P908.lowM v .right (jumpAt v n).1} ∩
      {v | P908.lowM v .right (jumpAt v n).1 ≤ δ}))) := by
    ext v; simp only [Cuts, mem_ofPred_eq, mem_inter_iff]
  rw [e]
  exact m1.inter (m2.inter (m3.inter (m4.inter m5)))

theorem measurableSet_kp (δ : ℝ) (i : ℕ) : MeasurableSet {v | i ∈ Kp v δ} := by
  have e : {v | i ∈ Kp v δ} = ⋃ n, ({v | P908.rankM v i = n} ∩ {v | Cuts v δ n}) := by
    ext v
    simp only [Kp, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  exact .iUnion fun n => (P908.measurable_rankM i (measurableSet_singleton n)).inter (measurableSet_cuts δ n)

theorem measurable_cnt {X : Type} [MeasurableSpace X] {K : X → Set ℕ} (h : ∀ i, MeasurableSet {x | i ∈ K x}) (n : ℕ) : Measurable fun x => cnt (K x) n :=
  Finset.measurable_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

theorem measurableSet_fair {X : Type} [MeasurableSpace X] {K : X → Set ℕ} (h : ∀ i, MeasurableSet {x | i ∈ K x}) {f : X → ℕ → ℝ}
    (hf : ∀ i, Measurable fun x => f x i) (F : ℝ → ℝ) : MeasurableSet {x | Fair F (f x) (K x)} := by
  unfold Fair
  simp only [ofPred_forall]
  refine .iInter fun s => measurableSet_tendsto _ fun n => ?_
  exact (measurable_cnt (K := fun x => {i | i ∈ K x ∧ f x i ≤ s}) (fun i => (h i).inter (measurableSet_le (hf i) measurable_const)) n).div (measurable_cnt h n)

theorem measurableSet_inf {X : Type} [MeasurableSpace X] {K : X → Set ℕ} (h : ∀ i, MeasurableSet {x | i ∈ K x}) : MeasurableSet {x | (K x).Infinite} := by
  have e : {x | (K x).Infinite} = ⋂ n : ℕ, ⋃ m : ℕ, {x | n < m ∧ m ∈ K x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, infinite_iff_exists_gt]
    exact forall_congr' fun n => ⟨fun ⟨m, a, b⟩ => ⟨m, b, a⟩, fun ⟨m, a, b⟩ => ⟨m, b, a⟩⟩
  rw [e]
  exact .iInter fun n => .iUnion fun m => (MeasurableSet.const _).inter (h m)

/-- The law of large numbers at the node a. -/
def Lln (T : TreeSpace Ω) (δ : ℝ) (a : List ℕ) (N : List ℕ → Ω) : Prop :=
  (Kp (T.path (N a)) δ).Infinite → Fair cdfA (fun k => (T.disk (N (a ++ [k]))).totalArea) (Kp (T.path (N a)) δ)

theorem measurable_area (hT : IsDiskTree T) (b : List ℕ) : Measurable fun N : List ℕ → Ω => (T.disk (N b)).totalArea :=
  P483.measurable_totalArea.comp (hT.2.1.comp (measurable_pi_apply b))

theorem measurableSet_lln (hT : IsDiskTree T) (δ : ℝ) (a : List ℕ) : MeasurableSet {N | Lln T δ a N} := by
  have hv : Measurable fun N : List ℕ → Ω => T.path (N a) := hT.2.2.1.comp (measurable_pi_apply a)
  have hK : ∀ i, MeasurableSet {N : List ℕ → Ω | i ∈ Kp (T.path (N a)) δ} := fun i => hv (measurableSet_kp δ i)
  have e : {N | Lln T δ a N} = {N : List ℕ → Ω | (Kp (T.path (N a)) δ).Infinite}ᶜ ∪
      {N | Fair cdfA (fun k => (T.disk (N (a ++ [k]))).totalArea) (Kp (T.path (N a)) δ)} := by
    ext N; exact imp_iff_not_or
  rw [e]
  exact (measurableSet_inf hK).compl.union (measurableSet_fair hK (fun i => measurable_area hT _) _)

theorem root_area {Φ : FanSpace T Z} (h : IsFan Φ) : Φ.law.map (fun z => (T.disk (Φ.node z [])).totalArea) = areaLaw := by
  have h1 := congrArg (Measure.map Prod.fst) h.2.2.2.2.2.2.1
  have m : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  rw [Measure.map_map measurable_fst m, Measure.map_fst_prod, measure_univ, one_smul] at h1
  rw [areaLaw, ← h1, Measure.map_map P483.measurable_totalArea (measurable_fst.comp m)]
  rfl

/-- **The law of large numbers at every node.** -/
theorem lln_node [StandardBorelSpace Ω] (δ : ℝ) : ∀ (a : List ℕ) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (Φ : FanSpace T Z), IsFan Φ →
    ∀ᵐ z ∂Φ.law, Lln T δ a (Φ.node z)
  | [] => by
    intro Z _ _ Φ hΦ
    have hT := hΦ.1
    let S : Set (CornerPath × (ℕ → List ℕ → Ω)) := {q | (Kp q.1 δ).Infinite → Fair cdfA (fun k => (T.disk (q.2 k [])).totalArea) (Kp q.1 δ)}
    have hK : ∀ i, MeasurableSet {q : CornerPath × (ℕ → List ℕ → Ω) | i ∈ Kp q.1 δ} := fun i => measurable_fst (measurableSet_kp δ i)
    have mS : MeasurableSet S := by
      have e : S = {q : CornerPath × (ℕ → List ℕ → Ω) | (Kp q.1 δ).Infinite}ᶜ ∪ {q | Fair cdfA (fun k => (T.disk (q.2 k [])).totalArea) (Kp q.1 δ)} := by
        ext q; exact imp_iff_not_or
      rw [e]
      exact (measurableSet_inf hK).compl.union (measurableSet_fair hK (fun i => (measurable_area hT []).comp ((measurable_pi_apply i).comp measurable_snd)) _)
    refine branch_ae hΦ mS fun N _ _ ν _ Ψ hΨ v _ => ?_
    by_cases hi : (Kp v δ).Infinite
    · have := fair_iid ν (fun i y => (T.disk ((Ψ i).node y [])).totalArea)
        (fun i => P483.measurable_totalArea.comp (hT.2.1.comp ((hΨ i).1.2.2.2.2.1 []))) areaLaw
        (fun i => by rw [← (hΨ i).2]; exact root_area (hΨ i).1) hi
      exact this.mono fun x hx _ => hx
    · exact .of_forall fun x h => absurd h hi
  | i :: a => by
    intro Z _ _ Φ hΦ
    have hT := hΦ.1
    have mS : MeasurableSet {q : CornerPath × (ℕ → List ℕ → Ω) | Lln T δ a (q.2 i)} := by
      have m : Measurable fun q : CornerPath × (ℕ → List ℕ → Ω) => q.2 i := (measurable_pi_apply i).comp measurable_snd
      exact m (measurableSet_lln hT δ a)
    refine branch_ae hΦ mS
      fun N _ _ ν _ Ψ hΨ v _ => ?_
    have h2 := lln_node δ a N (Ψ i) (hΨ i).1
    rw [(hΨ i).2, ← Measure.infinitePi_map_eval (fun _ : ℕ => ν) i] at h2
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h2

theorem lln_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, ∀ (n : ℕ) (a : List ℕ), Lln T (1 / ((n : ℝ) + 1)) a (Φ.node z) :=
  ae_all_iff.2 fun _ => ae_all_iff.2 fun a => lln_node _ a Z Φ h

end CriticalFK.P2023
