import CriticalFK.P1759Law
import CriticalFK.P38LocalCollection

/-! P1759: `KnowsIn` passes along an equivalence of pools; the root pool leaves finitely many central loops. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1759
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11 CriticalFK.P1602

theorem localData_measurable (U : Window) : Measurable (P599.localData .marks U) := P599.localData_measurable .marks U

theorem frameData_measurable (U : Window) : Measurable (frameData U) :=
  (P589.localFields_measurable U).comp measurable_fst.fst

/-- Another code for the pool does not change what it shows. -/
theorem knows_encode {Λ : Measure Full} [IsProbabilityMeasure Λ] {U : Window} {P : Type} [MeasurableSpace P]
    (κ : Kernel Full P) [IsMarkovKernel κ] (e : P ≃ᵐ Seeds) (h : KnowsIn Λ U κ) : KnowsIn Λ U (κ.map e) := by
  intro _
  have := Kernel.IsMarkovKernel.map κ e.measurable
  let M := Λ ⊗ₘ κ
  let a : Full × P → S15.LocalPair U × P := fun r => (P599.localData .marks U r.1.1,r.2)
  let a' : Full × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  let g : S15.LocalPair U × P → S15.LocalPair U × Seeds := Prod.map id e
  let g' : S15.LocalPair U × Seeds → S15.LocalPair U × P := Prod.map id e.symm
  have ma : Measurable a := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have ma' : Measurable a' := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have mg : Measurable g := measurable_id.prodMap e.measurable
  have mg' : Measurable g' := measurable_id.prodMap e.symm.measurable
  have mE : Measurable (Prod.map id e : Full × P → Full × Seeds) := measurable_id.prodMap e.measurable
  have hM : Λ ⊗ₘ κ.map e = M.map (Prod.map id e) := Measure.compProd_map e.measurable
  have hl : (Λ ⊗ₘ κ.map e).map a' = (M.map a).map g := by
    rw [hM, Measure.map_map ma' mE, Measure.map_map mg ma]; rfl
  have hj : (Λ ⊗ₘ κ.map e).map (fun r => (a' r,r.1)) =
      (Λ ⊗ₘ κ.map e).map a' ⊗ₘ (P598.exterior M a).comap g' mg' := by
    have h1 : M.map (fun r => (a r,r.1)) = M.map a ⊗ₘ P598.exterior M a :=
      (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
    have h2 := P599.map_compProd_pull (M.map a) (P598.exterior M a) ((P598.exterior M a).comap g' mg') mg.aemeasurable
      (ae_of_all _ fun l => by
        rw [Kernel.comap_apply]; congr 1
        exact Prod.ext rfl (e.symm_apply_apply l.2).symm)
    have m3 : Measurable fun s : (S15.LocalPair U × P) × Full => (g s.1,s.2) :=
      (mg.comp measurable_fst).prodMk measurable_snd
    rw [hl, ← h2, ← h1, hM, Measure.map_map (ma'.prodMk measurable_fst) mE,
      Measure.map_map m3 (ma.prodMk measurable_fst)]
    rfl
  have hc := condDistrib_ae_eq_of_measure_eq_compProd (μ := Λ ⊗ₘ κ.map e) (X := a') (Y := Prod.fst)
    ma'.aemeasurable measurable_fst.aemeasurable hj
  have hk := h
  have hk' : ∀ᵐ l ∂((Λ ⊗ₘ κ.map e).map a').map g', ∀ᵐ ω ∂P598.copies (P598.exterior M a l),
      ∀ V O : Window, P598.Inside V O → P598.Inside O U → Classes (fun w w' => P598.SameLocal V O w.2 w'.2) ω := by
    have : ((Λ ⊗ₘ κ.map e).map a').map g' = M.map a := by
      rw [hl, Measure.map_map mg' mg]
      conv_rhs => rw [← Measure.map_id (μ := M.map a)]
      congr 1
      funext l; exact Prod.ext rfl (e.symm_apply_apply l.2)
    rw [this]; exact hk
  filter_upwards [hc, ae_of_ae_map mg'.aemeasurable hk'] with l h1 h2
  change ∀ᵐ ω ∂P598.copies (condDistrib Prod.fst a' (Λ ⊗ₘ κ.map e) l), _
  rw [h1]
  exact h2

theorem inside_measurable (U : Window) : MeasurableSet {a : ST3.Loop | a.trace ⊆ onSphere U} :=
  P38.measurableSet_trace_subset_open (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen)

/-- A list for the central loop in the ring leaves finitely many of them in copies. -/
theorem root_classes {μ : Measure Frame} [IsProbabilityMeasure μ] {U : Window} (ρ : Kernel RootView Seeds) [IsMarkovKernel ρ]
    (D : Kernel Frame Seeds) [IsMarkovKernel D] {N : S15.LocalPair U × Seeds → ℕ}
    {f : S15.LocalPair U × Seeds → ℕ → ST3.Loop} (hN : Measurable N) (hf : ∀ j, Measurable fun l => f l j)
    (h : ∀ᵐ r ∂(μ.map Prod.fst) ⊗ₘ ρ, r.1.2.trace ⊆ onSphere U →
      ∃ j < N (S16.localFields U r.1.1,r.2), r.1.2 = f (S16.localFields U r.1.1,r.2) j) :
    OnCopies μ U (ρ.comap Prod.fst measurable_fst ×ₖ D) (Classes fun u u' => u.1.2.trace ⊆ onSphere U → u.1.2 = u'.1.2) := by
  intro _
  let κ := ρ.comap (Prod.fst : Frame → RootView) measurable_fst ×ₖ D
  let a : Frame × (Seeds × Seeds) → S15.LocalPair U × (Seeds × Seeds) := fun r => (frameData U r.1,r.2)
  have ma : Measurable a := ((frameData_measurable U).comp measurable_fst).prodMk measurable_snd
  let p : S15.LocalPair U × (Seeds × Seeds) → Frame → Prop := fun l u =>
    u.1.2.trace ⊆ onSphere U → ∃ j < N (l.1,l.2.1), u.1.2 = f (l.1,l.2.1) j
  have ml : Measurable fun r : (S15.LocalPair U × (Seeds × Seeds)) × Frame => (r.1.1,r.1.2.1) := by fun_prop
  have hp : MeasurableSet {r : (S15.LocalPair U × (Seeds × Seeds)) × Frame | p r.1 r.2} := by
    have e : {r : (S15.LocalPair U × (Seeds × Seeds)) × Frame | p r.1 r.2} =
        (fun r => r.2.1.2) ⁻¹' {a : ST3.Loop | a.trace ⊆ onSphere U}ᶜ ∪
          ⋃ j, {r | j < N (r.1.1,r.1.2.1)} ∩ {r | r.2.1.2 = f (r.1.1,r.1.2.1) j} := by
      ext r; simp [p, imp_iff_not_or]
    rw [e]
    exact ((by fun_prop : Measurable fun r : (S15.LocalPair U × (Seeds × Seeds)) × Frame => r.2.1.2)
      (inside_measurable U).compl).union (.iUnion fun j => (measurableSet_lt measurable_const (hN.comp ml)).inter
        (measurableSet_eq_fun (by fun_prop) ((hf j).comp ml)))
  have h1 : ∀ᵐ r ∂μ ⊗ₘ κ, p (a r) r.1 := by
    have e : (μ ⊗ₘ κ).map (fun r => (r.1.1,r.2.1)) = (μ.map Prod.fst) ⊗ₘ ρ := by
      have h2 := P599.map_compProd_pull μ (ρ.comap Prod.fst measurable_fst) ρ measurable_fst.aemeasurable
        (ae_of_all _ fun u => rfl)
      rw [← h2]
      have h3 : κ.map Prod.fst = ρ.comap Prod.fst measurable_fst :=
        (Kernel.fst_eq κ).symm.trans (Kernel.fst_prod _ _)
      rw [← h3, Measure.compProd_map measurable_fst, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [← e] at h
    exact ae_of_ae_map (by fun_prop) h
  refine (P598.copies_typical (μ ⊗ₘ κ) ma h1 hp).mono fun l hl => hl.mono fun ω hω => ?_
  have hc : ∀ s, ∃ j : Fin (N (l.1,l.2.1) + 1), (ω s).1.2.trace ⊆ onSphere U → (ω s).1.2 = f (l.1,l.2.1) j := fun s => by
    by_cases hs : (ω s).1.2.trace ⊆ onSphere U
    · obtain ⟨j, hj, e⟩ := hω s hs
      exact ⟨⟨j, by omega⟩, fun _ => e⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose c hc using hc
  -- the class also remembers whether the loop lies in U
  let c' : ℕ → Fin (N (l.1,l.2.1) + 1) × Bool := fun s => (c s,decide ((ω s).1.2.trace ⊆ onSphere U))
  let q := Fintype.equivFin (Fin (N (l.1,l.2.1) + 1) × Bool)
  refine ⟨_, fun s => q (c' s), fun s t hst hs => ?_⟩
  have h2 : c' s = c' t := q.injective hst
  have h3 : (ω t).1.2.trace ⊆ onSphere U := by
    have := congrArg Prod.snd h2
    simpa [c', hs] using this.symm
  have h4 : c s = c t := congrArg Prod.fst h2
  rw [hc s hs, hc t h3, h4]

end CriticalFK.P1759
