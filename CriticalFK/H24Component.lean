import CriticalFK.H24Defs
import CriticalFK.P924

/-! H24, for the pools (P1550): what a pool shows of J' on U, one component of U at a time. The data on U can be put into the pool (`onCopies_data`), so a
statement for connected windows gives one for every connected O inside an arbitrary U (`signed_components`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H24
open I01 P1759
open P598 (Inside)

theorem frameData_measurable (U : Window) : Measurable (frameData U) :=
  (P589.localFields_measurable U).comp measurable_fst.fst

/-- Reading of a smaller window. -/
def shrink {U : Window} (C : Window) (p : S15.LocalPair U) : S15.LocalPair C := (restrictField C p.1, p.2.part C)

theorem shrink_measurable {C U : Window} (h : C ≤ U) (hU : (points U).Nonempty) : Measurable (shrink (U := U) C) :=
  ((Lib.N25_2.measurable_restrictField h).comp measurable_fst).prodMk ((P924.measurable_part h hU).comp measurable_snd)

theorem shrink_frameData {C U : Window} (h : C ≤ U) (hU : (points U).Nonempty) (u : P1759.Frame) : shrink C (frameData U u) = frameData C u :=
  Prod.ext (Lib.N21_2.restrictField_trans h le_top u.1.1.1) (P203.localField_trans h hU u.1.1.2)

/-- The pool κ together with both fields on U. -/
def withData {P : Type} [MeasurableSpace P] (U : Window) (κ : Kernel P1759.Frame P) : Kernel P1759.Frame (S15.LocalPair U × P) :=
  Kernel.deterministic (frameData U) (frameData_measurable U) ×ₖ κ

section Data
variable {P : Type} [MeasurableSpace P] {κ : Kernel P1759.Frame P} [IsMarkovKernel κ]

instance (U : Window) : IsMarkovKernel (withData U κ) := by unfold withData; infer_instance

theorem withData_law (μ : Measure P1759.Frame) [SFinite μ] (U : Window) :
    μ ⊗ₘ withData U κ = (μ ⊗ₘ κ).map fun r => (r.1,(frameData U r.1,r.2)) := by
  have hU := frameData_measurable U
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun r : P1759.Frame × P => (r.1,(frameData U r.1,r.2)) := by fun_prop
  have h1 : Measurable fun r : P1759.Frame × P => f (r.1,(frameData U r.1,r.2)) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf, Measure.lintegral_compProd h1]
  refine lintegral_congr fun u => ?_
  have h2 : Measurable fun p => f (u,p) := hf.comp measurable_prodMk_left
  unfold withData
  rw [Kernel.prod_apply, Kernel.deterministic_apply, lintegral_prod _ h2.aemeasurable, lintegral_dirac']
  exact h2.lintegral_prod_right'

/-- **The data on U as part of the pool**: the same copies. -/
theorem onCopies_data (μ : Measure P1759.Frame) [IsProbabilityMeasure μ] {C U : Window} (h : C ≤ U) (hU : (points U).Nonempty) {R : (ℕ → P1759.Frame) → Prop} :
    OnCopies μ C (withData U κ) R ↔ OnCopies μ U κ R := by
  have mU := frameData_measurable U
  have mC := frameData_measurable C
  let M := μ ⊗ₘ κ
  let E : P1759.Frame × P → P1759.Frame × (S15.LocalPair U × P) := fun r => (r.1,(frameData U r.1,r.2))
  let a : P1759.Frame × P → S15.LocalPair U × P := fun r => (frameData U r.1,r.2)
  let a' : P1759.Frame × (S15.LocalPair U × P) → S15.LocalPair C × (S15.LocalPair U × P) := fun r => (frameData C r.1,r.2)
  let g : S15.LocalPair U × P → S15.LocalPair C × (S15.LocalPair U × P) := fun l => (shrink C l.1,l)
  have mE : Measurable E := by fun_prop
  have ma : Measurable a := by fun_prop
  have ma' : Measurable a' := by fun_prop
  have mg : Measurable g := ((shrink_measurable h hU).comp measurable_fst).prodMk measurable_id
  have hM : μ ⊗ₘ withData U κ = M.map E := withData_law μ U
  have hag : a' ∘ E = g ∘ a := funext fun r => Prod.ext (shrink_frameData h hU r.1).symm rfl
  have hl : (μ ⊗ₘ withData U κ).map a' = (M.map a).map g := by
    rw [hM, Measure.map_map ma' mE, Measure.map_map mg ma, hag]
  have hj : (μ ⊗ₘ withData U κ).map (fun r => (a' r,r.1)) =
      (μ ⊗ₘ withData U κ).map a' ⊗ₘ (P598.exterior M a).comap Prod.snd measurable_snd := by
    have h1 : M.map (fun r => (a r,r.1)) = M.map a ⊗ₘ P598.exterior M a :=
      (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
    have h2 := P599.map_compProd_pull (M.map a) (P598.exterior M a) ((P598.exterior M a).comap Prod.snd measurable_snd) mg.aemeasurable
      (ae_of_all _ fun l => by rw [Kernel.comap_apply])
    have m3 : Measurable fun s : (S15.LocalPair U × P) × P1759.Frame => (g s.1,s.2) := (mg.comp measurable_fst).prodMk measurable_snd
    rw [hl, ← h2, ← h1, hM, Measure.map_map (ma'.prodMk measurable_fst) mE, Measure.map_map m3 (ma.prodMk measurable_fst)]
    exact congrArg (fun f => M.map f) (funext fun r => Prod.ext (congrFun hag r) rfl)
  have hc := condDistrib_ae_eq_of_measure_eq_compProd (μ := μ ⊗ₘ withData U κ) (X := a') (Y := Prod.fst)
    ma'.aemeasurable measurable_fst.aemeasurable hj
  constructor
  · intro hR _
    have h1 : ∀ᵐ l ∂(M.map a).map g, ∀ᵐ ω ∂P598.copies (P598.exterior M a l.2), R ω := by
      rw [← hl]
      filter_upwards [hc, hR] with l e hR
      have e : P598.exterior (μ ⊗ₘ withData U κ) a' l = P598.exterior M a l.2 := e
      rw [← e]; exact hR
    exact ae_of_ae_map mg.aemeasurable h1
  · intro hR _
    have h1 : ∀ᵐ l ∂((M.map a).map g).map Prod.snd, ∀ᵐ ω ∂P598.copies (P598.exterior M a l), R ω := by
      rw [Measure.map_map measurable_snd mg]
      change ∀ᵐ l ∂(M.map a).map id, _
      rw [Measure.map_id]; exact hR
    have h2 := ae_of_ae_map measurable_snd.aemeasurable h1
    rw [← hl] at h2
    filter_upwards [hc, h2] with l e h2
    have e : P598.exterior (μ ⊗ₘ withData U κ) a' l = P598.exterior M a l.2 := e
    change ∀ᵐ ω ∂P598.copies (P598.exterior (μ ⊗ₘ withData U κ) a' l), R ω
    rw [e]; exact h2

end Data

/-- **J' on every connected O inside U**, for a pool which shows the directions of the loops in U; U need not be connected. `SignedLocal` is `P1868.Gap3`
(proved: `P1895.Gap3'_of`). -/
theorem signed_components {μ : Measure P1759.Frame} [IsProbabilityMeasure μ] (hS : SignedLocal μ) {U : Window} (hU : LeavesRoom U)
    {P : Type} [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P) [IsMarkovKernel κ]
    (hd : OnCopies μ U κ fun ω => ∀ s t, SameDirections U (ω s) (ω t)) :
    OnCopies μ U κ fun ω => ∀ O : Window, Inside O U → IsPreconnected (O : Set ℂ) →
      Classes (fun u u' => S10.localField O u.2.1 = S10.localField O u'.2.1) ω := by
  rcases (U : Set ℂ).eq_empty_or_nonempty with h0 | hne
  · have h1 := hS U hU (by rw [h0]; exact isPreconnected_empty) P κ hd
    intro _
    filter_upwards [h1] with l hl
    filter_upwards [hl] with ω hω O hO _ using hω O hO
  have iL : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  let z : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let C : ℕ → Window := fun n => ⟨connectedComponentIn (U : Set ℂ) (z n), U.isOpen.connectedComponentIn⟩
  have hCU : ∀ n, C n ≤ U := fun n => connectedComponentIn_subset _ _
  have key : ∀ n, z n ∈ (U : Set ℂ) → OnCopies μ U κ fun ω => ∀ O : Window, Inside O (C n) →
      Classes (fun u u' => S10.localField O u.2.1 = S10.localField O u'.2.1) ω := fun n hn => by
    refine (onCopies_data μ (hCU n) hne).1 (hS (C n) ?_ isPreconnected_connectedComponentIn _ _ ((onCopies_data μ (hCU n) hne).2 ?_))
    · obtain ⟨V, h1, h2, h3⟩ := hU
      exact ⟨V, h1, h2, h3.mono_right (hCU n)⟩
    · intro _
      filter_upwards [@hd _] with l hl
      filter_upwards [hl] with ω hω s t W W' h1 h2 h3 h4
      exact hω s t W W' h1 h2 h3 (h4.trans (image_mono (hCU n)))
  intro _
  have hall := ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun hn : z n ∈ (U : Set ℂ) => @key n hn _
  filter_upwards [hall] with l hl
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun hn : z n ∈ (U : Set ℂ) => hl n hn] with ω hω O hO hOc
  rcases (O : Set ℂ).eq_empty_or_nonempty with e0 | hOne
  · obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open U.isOpen hne
    exact hω n hn O ⟨hO.1, by change closure (O : Set ℂ) ⊆ _; rw [e0, closure_empty]; exact empty_subset _⟩
  · obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open O.isOpen hOne
    have hOU : closure (O : Set ℂ) ⊆ (U : Set ℂ) := hO.2
    exact hω n (hOU (subset_closure hn)) O ⟨hO.1, hOc.closure.subset_connectedComponentIn (subset_closure hn) hOU⟩

end CriticalFK.H24
#print axioms CriticalFK.H24.signed_components
