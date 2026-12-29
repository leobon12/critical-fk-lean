import CriticalFK.P1672Count

/-! P1672: "there is a matching" is universally measurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1672
open ST3 S08

local instance : PolishSpace Loop := loop_polish

section
variable {X : Type} [MeasurableSpace X]

theorem cnt_measurable {I : Type} [Fintype I] {P : X → I → Prop} (h : ∀ i, Measurable fun x => P x i) :
    Measurable fun x => cnt (P x) :=
  Finset.measurable_sum _ fun i _ => Measurable.ite (measurableSet_setOfPred.2 (h i)) measurable_const measurable_const

/-- The multiplicity is Borel in the collection and the loop. -/
theorem multiplicity_measurable {g : X → LoopCollection} {f : X → Loop} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun x => loopCounting (g x) {f x} := by
  let κ : Kernel X Loop := P170.countingKernel.comap g hg
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) (t := {w : X × Loop | w.2 = f w.1})
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
  exact h

theorem large_count_measurable (ε : ℝ) : Measurable fun Γ : LoopCollection => loopCounting Γ {x | ε < x.diameter} := by
  have h : Measurable fun Γ : LoopCollection => P170.countingKernel Γ {x | ε < x.diameter} :=
    P170.countingKernel.measurable_coe (large_measurable ε)
  exact h

section
variable {I : Type} [Fintype I] {Y : Type} [MeasurableSpace Y] {b : Y → I → Loop}

theorem close_measurable {ε : ℝ} {a : Y → I → Loop} (ha : ∀ i, Measurable fun y => a y i) (p q : I → ℝ)
    (hb : ∀ i, Measurable fun y => b y i) {l : Y → I → ℝ} (hl : ∀ i, Measurable fun y => l y i) (A : Set I) :
    Measurable fun y => ∀ i, i ∈ A → dLoop (a y i) (b y i) < ε ∧ |p i - l y i| < ε ∧ |q i - l y i| < ε := by
  have hlt {f : Y → ℝ} (hf : Measurable f) : Measurable fun y => f y < ε :=
    measurableSet_setOfPred.1 (measurableSet_lt hf measurable_const)
  have hd (i : I) : Measurable fun y => dLoop (a y i) (b y i) := by
    have h : Measurable fun y => dist (a y i) (b y i) := (ha i).dist (hb i)
    exact h
  have hn (r : ℝ) (i : I) : Measurable fun y => |r - l y i| := by
    simp only [← Real.norm_eq_abs]
    exact (measurable_const.sub (hl i)).norm
  exact Measurable.forall fun i => measurable_const.imp ((hlt (hd i)).and ((hlt (hn _ i)).and (hlt (hn _ i))))

theorem small_measurable (ε : ℝ) {a : Y → I → Loop} (ha : ∀ i, Measurable fun y => a y i) (A : Set I) :
    Measurable fun y => ∀ i, i ∉ A → (a y i).diameter ≤ ε :=
  Measurable.forall fun i => measurable_const.imp
    (measurableSet_setOfPred.1 (measurableSet_le (P39.diameter_measurable.comp (ha i)) measurable_const))

theorem fiber_measurable (hb : ∀ i, Measurable fun y => b y i) {Γ : Y → LoopCollection} (hΓ : Measurable Γ) (A : Set I) :
    Measurable fun y => ∀ i, i ∈ A → cnt (fun k => k ∈ A ∧ b y k = b y i) ≤ loopCounting (Γ y) {b y i} := by
  refine Measurable.forall fun i => measurable_const.imp (measurableSet_setOfPred.1 (measurableSet_le ?_ ?_))
  · exact cnt_measurable fun k => measurable_const.and (measurableSet_setOfPred.1 (measurableSet_eq_fun (hb k) (hb i)))
  · exact multiplicity_measurable hΓ (hb i)

theorem total_measurable (ε : ℝ) (hb : ∀ i, Measurable fun y => b y i) {Γ : Y → LoopCollection} (hΓ : Measurable Γ)
    (A : Set I) : Measurable fun y =>
      loopCounting (Γ y) {x | ε < x.diameter} ≤ cnt fun k => k ∈ A ∧ ε < (b y k).diameter := by
  have h1 : Measurable fun y => loopCounting (Γ y) {x | ε < x.diameter} := (large_count_measurable ε).comp hΓ
  refine measurableSet_setOfPred.1 (measurableSet_le h1 ?_)
  exact cnt_measurable fun k => measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (P39.diameter_measurable.comp (hb k))))
end

theorem mat_umeasurable [StandardBorelSpace X] {I : Type} [Finite I] {ε : ℝ} (hε : 0 < ε) {a : X → I → Loop}
    (ha : ∀ i, Measurable fun x => a x i) (p q : I → ℝ) {Γ : X → LoopCollection} (hΓ : Measurable Γ) {l : X → Loop → ℝ}
    (hl : Measurable fun z : X × Loop => l z.1 z.2) :
    LQGMetric.UMeasurableSet {x | Mat ε (a x) p q (Γ x) (l x)} := by
  have := Fintype.ofFinite I
  simp only [mat_iff hε]
  have e : {x | ∃ (A : Set I) (b : I → Loop), Clauses ε (a x) p q (Γ x) (l x) A b} =
      ⋃ A : Set I, {x | ∃ b : I → Loop, (x,b) ∈ {z : X × (I → Loop) | Clauses ε (a z.1) p q (Γ z.1) (l z.1) A z.2}} := by
    ext x; simp
  rw [e]
  refine .iUnion fun A => .setOf_exists (measurableSet_setOfPred.2 ?_)
  have hb (i : I) : Measurable fun z : X × (I → Loop) => z.2 i := (measurable_pi_apply i).comp measurable_snd
  have ha' (i : I) : Measurable fun z : X × (I → Loop) => a z.1 i := (ha i).comp measurable_fst
  have hl' (i : I) : Measurable fun z : X × (I → Loop) => l z.1 (z.2 i) := hl.comp (measurable_fst.prodMk (hb i))
  have hΓ' : Measurable fun z : X × (I → Loop) => Γ z.1 := hΓ.comp measurable_fst
  exact (close_measurable ha' p q hb hl' A).and ((small_measurable ε ha' A).and
    ((fiber_measurable hb hΓ' A).and (total_measurable ε hb hΓ' A)))
end
end CriticalFK.P1672
