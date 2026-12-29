import CriticalFK.P210Step

/-! P210 (Lemma 6.5): the tree of pockets. A node of depth `n` has an address in `Idx n`, a type,
a field `fd` and a curve `cv`. The fields of depth `n` are independent, with the laws of their
types, and independent of all curves of smaller depth. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

def Idx : ℕ → Type
  | 0 => Unit
  | n + 1 => Idx n × ℕ

instance instCountableIdx : ∀ n, Countable (Idx n)
  | 0 => inferInstanceAs (Countable Unit)
  | n + 1 => have := instCountableIdx n; inferInstanceAs (Countable (Idx n × ℕ))

def ty : (n : ℕ) → Idx n → Ty
  | 0, _ => .root
  | n + 1, i => cty (ty n i.1) i.2

/-- The fields: the root field at depth `0`, the fresh noise at the other depths. -/
abbrev Smp : Type := (n : ℕ) → Idx n → HField

def lev (n : ℕ) : Measure (Idx n → HField) := Measure.infinitePi fun i => (ty n i).law

instance (n : ℕ) : IsProbabilityMeasure (lev n) := by unfold lev; infer_instance

def smp : Measure Smp := Measure.infinitePi lev

instance : IsProbabilityMeasure smp := by unfold smp; infer_instance

def fd (ω : Smp) : (n : ℕ) → Idx n → HField
  | 0 => ω 0
  | n + 1 => fun i => chd (ty n i.1) i.2 (cur (ty n i.1) (fd ω n i.1)) (fd ω n i.1) (ω (n + 1) i)

def cv (ω : Smp) (n : ℕ) (i : Idx n) : Curve := cur (ty n i) (fd ω n i)

theorem measurable_fd : ∀ n, Measurable fun ω : Smp => fd ω n
  | 0 => measurable_pi_apply 0
  | n + 1 => measurable_pi_iff.2 fun i => by
    have h1 : Measurable fun ω : Smp => fd ω n i.1 := (measurable_pi_apply i.1).comp (measurable_fd n)
    have h2 : Measurable fun ω : Smp => ω (n + 1) i := (measurable_pi_apply i).comp (measurable_pi_apply (n + 1))
    exact (measurable_chd (ty n i.1) i.2).comp ((((measurable_cur _).comp h1).prodMk h1).prodMk h2)

theorem measurable_cv (n : ℕ) : Measurable fun ω : Smp => cv ω n :=
  measurable_pi_iff.2 fun i => (measurable_cur _).comp ((measurable_pi_apply i).comp (measurable_fd n))

abbrev Cvs : Type := (n : ℕ) → Idx n → Curve

/-- The curves of depth smaller than `n`. -/
def past (n : ℕ) (ω : Smp) : Cvs := fun j => if j < n then cv ω j else fun _ => default

theorem measurable_past (n : ℕ) : Measurable (past n) := measurable_pi_iff.2 fun j => by
  unfold past
  by_cases h : j < n
  · simp only [h, ite_true]; exact measurable_cv j
  · simp only [h, ite_false]; exact measurable_const

/-- Only the levels up to `n`. -/
def low (n : ℕ) (ω : Smp) : Smp := fun j => if j ≤ n then ω j else fun _ => 0

theorem fd_low {n : ℕ} (ω : Smp) : ∀ j ≤ n, fd (low n ω) j = fd ω j
  | 0, _ => by simp [fd, low]
  | j + 1, h => by
    funext i
    show chd _ _ (cur _ (fd (low n ω) j i.1)) (fd (low n ω) j i.1) (low n ω (j + 1) i) = _
    rw [fd_low ω j (by omega)]
    simp [fd, low, h]

theorem past_low (n : ℕ) (ω : Smp) : past n (low n ω) = past n ω := by
  funext j
  unfold past
  by_cases h : j < n
  · simp only [h, ite_true]
    funext i
    unfold cv
    rw [fd_low ω j h.le]
  · simp only [h, ite_false]

theorem low_indep (n : ℕ) : IndepFun (low n) (fun ω : Smp => ω (n + 1)) smp := by
  have h1 : iIndepFun (fun (j : ℕ) (ω : Smp) => ω j) smp := iIndepFun_infinitePi (P := lev) (X := fun _ => id) fun _ => measurable_id
  have h2 := h1.indepFun_finset (Finset.range (n + 1)) {n + 1} (by simp) fun j => measurable_pi_apply j
  let E : ((j : Finset.range (n + 1)) → Idx j → HField) → Smp := fun x j => if h : j ≤ n then x ⟨j, Finset.mem_range.2 (by omega)⟩ else fun _ => 0
  have hE : Measurable E := measurable_pi_iff.2 fun j => by
    by_cases h : j ≤ n
    · simp only [E, h, dite_true]; exact measurable_pi_apply _
    · simp only [E, h, dite_false]; exact measurable_const
  have hp : Measurable fun x : (j : ({n + 1} : Finset ℕ)) → Idx j → HField => (x ⟨n + 1, by simp⟩ : Idx (n + 1) → HField) :=
    measurable_pi_apply _
  have h3 := h2.comp hE hp
  refine h3.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl)
  funext j
  by_cases h : j ≤ n
  · simp [E, low, h]
  · simp [E, low, h]

/-- One step in all nodes of depth `n` at once. -/
def stp (n : ℕ) (q : (Idx n → HField) × (Idx (n + 1) → HField)) : (Idx n → Curve) × (Idx (n + 1) → HField) :=
  (fun i => cur (ty n i) (q.1 i), fun i => chd (ty n i.1) i.2 (cur (ty n i.1) (q.1 i.1)) (q.1 i.1) (q.2 i))

theorem measurable_stp (n : ℕ) : Measurable (stp n) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => (measurable_cur _).comp (by fun_prop)) (measurable_pi_iff.2 fun i => ?_)
  have h1 : Measurable fun q : (Idx n → HField) × (Idx (n + 1) → HField) => q.1 i.1 := by fun_prop
  have h2 : Measurable fun q : (Idx n → HField) × (Idx (n + 1) → HField) => q.2 i := by fun_prop
  exact (measurable_chd (ty n i.1) i.2).comp ((((measurable_cur _).comp h1).prodMk h1).prodMk h2)

def unc (n : ℕ) (f : Idx n → ℕ → HField) : Idx (n + 1) → HField := fun i => f i.1 i.2

theorem measurable_unc (n : ℕ) : Measurable (unc n) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)

theorem lev_succ (n : ℕ) : lev (n + 1) = (Measure.infinitePi fun i : Idx n => nse (ty n i)).map (unc n) :=
  (Measure.infinitePi_map_curry_symm (fun (i : Idx n) (m : ℕ) => (cty (ty n i) m).law)).symm

theorem stp_law (n : ℕ) : ((lev n).prod (lev (n + 1))).map (stp n) = (Measure.infinitePi fun i => clw (ty n i)).prod (lev (n + 1)) := by
  let N : Measure (Idx n → ℕ → HField) := Measure.infinitePi fun i : Idx n => nse (ty n i)
  have hu := measurable_unc n
  let f : (i : Idx n) → HField × (ℕ → HField) → Curve × (ℕ → HField) := fun i p =>
    (cur (ty n i) p.1, fun m => chd (ty n i) m (cur (ty n i) p.1) p.1 (p.2 m))
  have hf : ∀ i, Measurable (f i) := fun i => ((measurable_cur _).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun m => (measurable_chd (ty n i) m).comp
      ((((measurable_cur _).comp measurable_fst).prodMk measurable_fst).prodMk ((measurable_pi_apply m).comp measurable_snd)))
  have h1 := zip_law (fun i => (ty n i).law) fun i => nse (ty n i)
  have h2 := zip_law (fun i => clw (ty n i)) fun i => nse (ty n i)
  have h3 := Measure.infinitePi_map_pi (μ := fun i => ((ty n i).law).prod (nse (ty n i))) (f := f) hf
  have h4 : (fun i => (((ty n i).law).prod (nse (ty n i))).map (f i)) = fun i => (clw (ty n i)).prod (nse (ty n i)) :=
    funext fun i => one_step (ty n i)
  have hz1 : Measurable fun (p : (Idx n → HField) × (Idx n → ℕ → HField)) i => (p.1 i, p.2 i) := by fun_prop
  have hz2 : Measurable fun (p : (Idx n → Curve) × (Idx n → ℕ → HField)) i => (p.1 i, p.2 i) := by fun_prop
  have hun : Measurable fun (g : Idx n → Curve × (ℕ → HField)) => ((fun i => (g i).1, fun i => (g i).2) : (Idx n → Curve) × (Idx n → ℕ → HField)) := by fun_prop
  have hpf : Measurable fun (g : Idx n → HField × (ℕ → HField)) i => f i (g i) := measurable_pi_iff.2 fun i => (hf i).comp (measurable_pi_apply i)
  have h5 : (((lev n).prod N).map (fun p i => (p.1 i, p.2 i))).map (fun g i => f i (g i)) =
      ((Measure.infinitePi fun i => clw (ty n i)).prod N).map (fun p i => (p.1 i, p.2 i)) := by
    rw [h2]
    refine Eq.trans ?_ (h3.trans ?_)
    · exact congrArg (Measure.map fun g i => f i (g i)) h1
    · congr 1
  have h6 := congrArg (Measure.map fun (g : Idx n → Curve × (ℕ → HField)) => ((fun i => (g i).1, fun i => (g i).2) : (Idx n → Curve) × (Idx n → ℕ → HField))) h5
  rw [Measure.map_map hun hz2, Measure.map_map hun (hpf), Measure.map_map (hun.comp hpf) hz1] at h6
  have h7 : ((lev n).prod N).map (Prod.map id (unc n)) = (lev n).prod (lev (n + 1)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hu, Measure.map_id, lev_succ]
  have h8 : ((Measure.infinitePi fun i => clw (ty n i)).prod N).map (Prod.map id (unc n)) =
      (Measure.infinitePi fun i => clw (ty n i)).prod (lev (n + 1)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hu, Measure.map_id, lev_succ]
  rw [← h7, ← h8, Measure.map_map (measurable_stp n) (measurable_id.prodMap hu)]
  have h9 := h6.trans ((Measure.map_congr (ae_of_all _ fun _ => rfl)).trans Measure.map_id)
  rw [← h9, Measure.map_map (measurable_id.prodMap hu) ((hun.comp hpf).comp hz1)]
  rfl

/-- **The law of the tree.** The fields of depth `n` are independent of the curves of smaller
depth, and independent with the laws of their types. -/
theorem tree_law : ∀ n, smp.map (fun ω => (past n ω, fd ω n)) = (smp.map (past n)).prod (lev n)
  | 0 => by
    have h1 : past 0 = fun _ => (fun _ _ => default : Cvs) := by funext ω j; simp [past]
    have h2 : smp.map (fun ω : Smp => ω 0) = lev 0 := Measure.infinitePi_map_eval lev 0
    rw [h1]
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map (μ := smp) (f := fun _ : Smp => (fun _ _ => default : Cvs)) (g := fun ω : Smp => ω 0)
      measurable_const.aemeasurable (measurable_pi_apply 0).aemeasurable).1 (indepFun_const_left _ _)
    rw [h2] at h3; exact h3
  | n + 1 => by
    have ih := tree_law n
    have hpf : Measurable fun ω => (past n ω, fd ω n) := (measurable_past n).prodMk (measurable_fd n)
    have h1 : IndepFun (fun ω => (past n ω, fd ω n)) (fun ω : Smp => ω (n + 1)) smp := by
      refine ((low_indep n).comp hpf measurable_id).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
      show (past n (low n ω), fd (low n ω) n) = _
      rw [past_low, fd_low ω n le_rfl]
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hpf.aemeasurable (measurable_pi_apply (n + 1)).aemeasurable).1 h1
    have h3 : smp.map (fun ω : Smp => ω (n + 1)) = lev (n + 1) := Measure.infinitePi_map_eval lev (n + 1)
    rw [h3, ih] at h2
    let U : Cvs × (Idx n → Curve) → Cvs := fun q => Function.update q.1 n q.2
    have hU : Measurable U := measurable_pi_iff.2 fun j => by
      by_cases h : j = n
      · subst h; simp only [U, Function.update_self]; exact measurable_snd
      · simp only [U, Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst
    have hpast : ∀ ω, past (n + 1) ω = U (past n ω, cv ω n) := fun ω => by
      funext j
      by_cases h : j = n
      · subst h; simp [U, past]
      · have : (j < n + 1) ↔ j < n := by omega
        simp [U, past, Function.update_of_ne h, this]
    let W : (Cvs × (Idx n → HField)) × (Idx (n + 1) → HField) → Cvs × (Idx (n + 1) → HField) := fun q =>
      (U (q.1.1, (stp n (q.1.2, q.2)).1), (stp n (q.1.2, q.2)).2)
    have hs : Measurable fun q : (Cvs × (Idx n → HField)) × (Idx (n + 1) → HField) => stp n (q.1.2, q.2) :=
      (measurable_stp n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hW : Measurable W := (hU.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp hs))).prodMk (measurable_snd.comp hs)
    have h4 : (fun ω => (past (n + 1) ω, fd ω (n + 1))) = W ∘ fun ω => ((past n ω, fd ω n), ω (n + 1)) := by
      funext ω
      rw [hpast]; rfl
    have h5 : (((smp.map (past n)).prod (lev n)).prod (lev (n + 1))).map W =
        (((smp.map (past n)).prod (Measure.infinitePi fun i => clw (ty n i))).map U).prod (lev (n + 1)) := by
      have hp1 : IsProbabilityMeasure (smp.map (past n)) := (Measure.isProbabilityMeasure_map_iff (measurable_past n).aemeasurable).2 inferInstance
      have e1 : W = (Prod.map U id ∘ MeasurableEquiv.prodAssoc.symm) ∘ Prod.map id (stp n) ∘ MeasurableEquiv.prodAssoc := rfl
      rw [e1, ← Measure.map_map ((hU.prodMap measurable_id).comp (MeasurableEquiv.measurable _)) ((measurable_id.prodMap (measurable_stp n)).comp (MeasurableEquiv.measurable _)),
        ← Measure.map_map (measurable_id.prodMap (measurable_stp n)) (MeasurableEquiv.measurable _)]
      rw [(measurePreserving_prodAssoc _ _ _).map_eq, ← Measure.map_prod_map _ _ measurable_id (measurable_stp n), Measure.map_id, stp_law,
        ← Measure.map_map (hU.prodMap measurable_id) (MeasurableEquiv.measurable _), (measurePreserving_prodAssoc _ _ _).symm.map_eq,
        ← Measure.map_prod_map _ _ hU measurable_id, Measure.map_id]
    have h6 : smp.map (fun ω => (past (n + 1) ω, fd ω (n + 1))) =
        (((smp.map (past n)).prod (Measure.infinitePi fun i => clw (ty n i))).map U).prod (lev (n + 1)) := by
      rw [h4, ← Measure.map_map hW (hpf.prodMk (measurable_pi_apply (n + 1))), h2, h5]
    have hp2 : IsProbabilityMeasure (((smp.map (past n)).prod (Measure.infinitePi fun i => clw (ty n i))).map U) := by
      have hp1 : IsProbabilityMeasure (smp.map (past n)) := (Measure.isProbabilityMeasure_map_iff (measurable_past n).aemeasurable).2 inferInstance
      exact (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
    have h7 := congrArg (Measure.map Prod.fst) h6
    rw [Measure.map_map measurable_fst ((measurable_past (n + 1)).prodMk (measurable_fd (n + 1))), Measure.map_fst_prod, measure_univ, one_smul] at h7
    rw [h6, ← h7]; rfl

end CriticalFK.P210
