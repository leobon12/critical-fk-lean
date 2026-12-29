import CriticalFK.P1552Defs
import CriticalFK.P192Push

/-! P1552: the probability. From finitely many classes of copies of (input, exploration) to finitely many classes of copies of the input
(`finitelyMany_of`, for every transitive relation; `K13.Gap6` and `K13.Gap8` can use it too), and what holds for almost every sample holds for all copies. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open K13 (Data IsExploration)

/-- Copies of an image are images of copies. -/
theorem copies_map {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (ν : Measure A) [IsProbabilityMeasure ν] {f : A → B} (hf : Measurable f) :
    P598.copies (ν.map f) = (P598.copies ν).map fun ω n => f (ω n) :=
  (Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := fun _ => f) fun _ => hf).symm

/-- What holds for almost every sample holds for all copies; no measurability is asked. -/
theorem copies_all_ae {V P A : Type} [MeasurableSpace V] [MeasurableSpace P] [MeasurableSpace A] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure V) [SFinite μ] (κ : Kernel V P) [IsMarkovKernel κ] [IsFiniteMeasure (μ ⊗ₘ κ)] {a : V × P → A} (ha : Measurable a) {p : V → Prop}
    (h : ∀ᵐ v ∂μ, p v) : ∀ᵐ l ∂(μ ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (μ ⊗ₘ κ) a l), ∀ n, p (ω n) := by
  obtain ⟨t,ht,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have k := P598.copies_typical (μ ⊗ₘ κ) ha (p := fun _ v => v ∉ t)
    (P599.ae_fst_compProd _ κ (measure_eq_zero_iff_ae_notMem.1 h0)) (measurable_snd hm).compl
  exact k.mono fun l hl => hl.mono fun ω hω n => by_contra fun hn => hω n (ht hn)

/-- Two finite classifications give a common one. -/
theorem Classes.and {A : Type} {R S : A → A → Prop} {ω : ℕ → A} (h : Classes R ω) (h' : Classes S ω) : Classes (fun x y => R x y ∧ S x y) ω := by
  obtain ⟨m,c,hc⟩ := h
  obtain ⟨m',c',hc'⟩ := h'
  let e := Fintype.equivFin (Fin m × Fin m')
  refine ⟨_,fun s => e (c s,c' s),fun s t hst => ?_⟩
  have := Prod.mk.inj (e.injective hst)
  exact ⟨hc s t this.1,hc' s t this.2⟩

theorem Classes.mono {A : Type} {R S : A → A → Prop} {ω : ℕ → A} (h : Classes R ω) (hS : ∀ s t, R (ω s) (ω t) → R (ω t) (ω s) → S (ω s) (ω t)) :
    Classes S ω := by
  obtain ⟨m,c,hc⟩ := h
  exact ⟨m,c,fun s t hst => hS s t (hc s t hst) (hc t s hst.symm)⟩

/-- A finite classification for a transitive relation gives the form of `P598.FinitelyMany`. -/
theorem Classes.bound {A B : Type} {R : Set (B × B)} (hR : ∀ u v w, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R) {f : A → B} {ω : ℕ → A}
    (h : Classes (fun x y => (f x,f y) ∈ R) ω) : ∃ M, ∀ n, ∃ k < M, (f (ω k),f (ω n)) ∈ P598.SameClass R := by
  obtain ⟨m,c,hc⟩ := h
  let r : Fin m → ℕ := fun y => if h : ∃ n, c n = y then h.choose else 0
  refine ⟨Finset.univ.sup r + 1,fun n => ⟨r (c n),Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ _)),?_⟩⟩
  have h : ∃ k, c k = c n := ⟨n,rfl⟩
  have e : c (r (c n)) = c n := by
    change c (if h : ∃ k, c k = c n then h.choose else 0) = c n
    rw [dite_eq_left h]; exact h.choose_spec
  exact fun u => ⟨fun hu => hR _ _ _ hu (hc _ _ e),fun hu => hR _ _ _ hu (hc _ _ e.symm)⟩

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel K13.Input Data} [IsMarkovKernel q]
  [IsProbabilityMeasure (fieldInputLaw .marks x)] {U : Window}

theorem localPool_measurable (U : Window) : Measurable fun r : Full × Seeds => (P599.localData .marks U r.1.1,r.2) :=
  ((P599.localData_measurable .marks U).comp measurable_fst.fst).prodMk measurable_snd

/-- **From copies with exploration to copies of the input.** -/
theorem finitelyMany_of (κ : Kernel Full Seeds) [IsMarkovKernel κ] [IsFiniteMeasure (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ)]
    {R : Set (SurfaceInput × SurfaceInput)} (hR : ∀ u v w, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R)
    (h : OnCopies x q U κ (Classes fun w w' => (w.1.1,w'.1.1) ∈ R)) :
    P598.FinitelyMany (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ) (P598.localOf .marks U) (P598.onField (P598.SameClass R)) := by
  let M := K13.jointInput x q ⊗ₘ κ
  let a : Full × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  let π : Full × Seeds → FieldInput × Seeds := fun r => (r.1.1,r.2)
  have ma : Measurable a := localPool_measurable U
  have mπ : Measurable π := measurable_fst.fst.prodMk measurable_snd
  have mb := P598.localOf_measurable .marks U
  have hM : fieldInputLaw .marks x ⊗ₘ K13.averaged q κ = M.map π := K13.averaged_law q (fieldInputLaw .marks x) κ
  have hl : (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ).map (P598.localOf .marks U) = M.map a := by
    rw [hM, Measure.map_map mb mπ]; rfl
  -- the conditional law of the input is the image of the conditional law of input and exploration
  have hc : ∀ᵐ l ∂M.map a, P598.exterior (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ) (P598.localOf .marks U) l =
      (P598.exterior M a l).map Prod.fst := by
    have h1 : M.map (fun r => (a r,r.1)) = M.map a ⊗ₘ P598.exterior M a :=
      (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
    have h2 : (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ).map (fun r => (P598.localOf .marks U r,r.1)) =
        (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ).map (P598.localOf .marks U) ⊗ₘ (P598.exterior M a).map Prod.fst := by
      rw [hl, Measure.compProd_map measurable_fst, ← h1, hM, Measure.map_map (mb.prodMk measurable_fst) mπ,
        Measure.map_map (measurable_id.prodMap measurable_fst) (ma.prodMk measurable_fst)]
      rfl
    have h3 := condDistrib_ae_eq_of_measure_eq_compProd (μ := fieldInputLaw .marks x ⊗ₘ K13.averaged q κ) (X := P598.localOf .marks U)
      (Y := Prod.fst) mb.aemeasurable measurable_fst.aemeasurable h2
    rw [hl] at h3
    exact h3.mono fun l e => e.trans (Kernel.map_apply _ measurable_fst _)
  unfold P598.FinitelyMany
  rw [hl]
  have h' : ∀ᵐ l ∂M.map a, ∀ᵐ ω ∂P598.copies (P598.exterior M a l), Classes (fun w w' : Full => (w.1.1,w'.1.1) ∈ R) ω := h
  filter_upwards [hc,h'] with l e hω
  rw [e, copies_map _ measurable_fst]
  exact P192.ae_map_push (measurable_pi_iff.2 fun n => measurable_fst.comp (measurable_pi_apply n))
    (P := fun ω : ℕ → FieldInput => ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ P598.onField (P598.SameClass R))
    (hω.mono fun ω h1 => h1.bound (f := fun w : Full => w.1.1) hR)

end Surface

end CriticalFK.P1552
#print axioms CriticalFK.P1552.finitelyMany_of
