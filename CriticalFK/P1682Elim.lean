import CriticalFK.P1682Defs

/-! P1682: **one step of the elimination on the whole tree** (as `P1680.elim_ae`, but everything which is not below the address is given, on both sides). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1645 P1680

/-- The value of a tree combination, read from what is given; the part number `i` belongs to the address number `i`. -/
def giVal (h : ℕ) (m : MosaicMarks) (e : ℤ) {N : ℕ} (C : Fin N → Lv) (U : Given N) : ℝ :=
  e * U.2.1 + ∑ i, lvVal h m (U.1 i).1 (U.1 i).2 (C i)

theorem lv_meas {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {m : X → MosaicMarks} (hM : LowMeasurable) (hm : AEMeasurable m μ)
    {W : X → S12.SidePath} {Y : X → ℝ} (h1 : AEMeasurable W μ) (h2 : AEMeasurable Y μ) (h : ℕ) (c : Lv) :
    AEMeasurable (fun z => lvVal h (m z) (W z) (Y z) c) μ :=
  (lowSum_meas hM hm h1 h _).add ((h2.const_mul _).mul ((at_meas h1 0 0).add (at_meas h1 0 1)))

theorem gi_meas {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {m : X → MosaicMarks} (hM : LowMeasurable) (hm : AEMeasurable m μ)
    {N : ℕ} {U : X → Given N} (hU : AEMeasurable U μ) (h : ℕ) (e : ℤ) (C : Fin N → Lv) : AEMeasurable (fun z => giVal h (m z) e C (U z)) μ := by
  refine (hU.snd.fst.const_mul _).add (Finset.aemeasurable_fun_sum _ fun i _ => ?_)
  have hi := (measurable_pi_apply i).comp_aemeasurable hU.fst
  exact lv_meas hM hm hi.fst hi.snd h _

/-- The step for fixed marks (the proof is the one of `P1680.elim_fixed`). -/
theorem elim_fixed (hP : PathGeneric) (hM : LowMeasurable) {N : ℕ} {ν : Measure (Given N)} [IsFiniteMeasure ν] {ρ : Measure (Given N × ℝ)} [IsFiniteMeasure ρ]
    {κ : Measure ((Given N × ℝ) × S12.SidePath)} (h1 : ρ ≪ ν.prod seedLaw)
    (h2 : κ ≪ (ρ.prod (S07.uniformSplitLaw 1)).map fun q => (q.1, P661.limPath q.2 q.1.1.2.2)) (h : ℕ) (m : MosaicMarks) (c : Lv) (e : ℤ) (C : Fin N → Lv) :
    ∀ᵐ y ∂κ, Elim h m y.2 y.1.2 y.1.1.2.2 (giVal h m e C y.1.1) c := by
  have fU := split_finite
  have fs : SFinite seedLaw := by unfold seedLaw; infer_instance
  have mv : ∀ (μ : Measure (Given N)) [SFinite μ], AEMeasurable (fun U : Given N => giVal h m e C U) μ := fun μ _ =>
    gi_meas hM aemeasurable_const aemeasurable_id h e C
  have k0 : ∀ᵐ r ∂ρ, 0 < r.1.2.2 → c.2 ≠ 0 → ∀ d : ℤ, -(giVal h m e C r.1 + c.2 * r.2 * r.1.2.2) ≠ d * r.1.2.2 := by
    refine h1.ae_le ?_
    have ml : AEMeasurable (fun r : Given N × ℝ => r.1.2.2) (ν.prod seedLaw) := measurable_fst.snd.snd.aemeasurable
    have mA : NullMeasurableSet {r : Given N × ℝ | ¬ (0 < r.1.2.2 → c.2 ≠ 0 → ∀ d : ℤ, -(giVal h m e C r.1 + c.2 * r.2 * r.1.2.2) ≠ d * r.1.2.2)}
        (ν.prod seedLaw) := by
      refine (((nullMeasurableSet_lt (aemeasurable_const (b := (0 : ℝ))) ml).inter (MeasurableSet.const (c.2 ≠ 0)).nullMeasurableSet).inter
        (NullMeasurableSet.iUnion fun d : ℤ => nullMeasurableSet_eq_fun
          (((mv ν).comp_fst.add ((measurable_snd.aemeasurable.const_mul (c.2 : ℝ)).mul ml)).neg) (ml.const_mul (d : ℝ)))).congr (.of_forall fun r => propext ?_)
      change r ∈ _ ↔ ¬ _
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
      push Not
      tauto
    refine (P1644.ae_swap mA (.of_forall fun U => ?_)).mono fun r hr => not_not.1 hr
    by_cases hl : 0 < U.2.2
    swap
    · exact .of_forall fun x hx => hx fun h => absurd h hl
    by_cases hc : c.2 = 0
    · exact .of_forall fun x hx => hx fun _ h => absurd hc h
    have hne : (c.2 : ℝ) * U.2.2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hl.ne'
    have k1 : ∀ᵐ x ∂seedLaw, ∀ d : ℤ, x ≠ -(d * U.2.2 + giVal h m e C U) / (c.2 * U.2.2) := ae_all_iff.2 fun d => by
      unfold seedLaw
      exact ae_restrict_of_ae (Measure.ae_ne _ _)
    filter_upwards [k1] with x hx hn
    refine hn fun _ _ d he => hx d ?_
    rw [eq_div_iff hne]
    linarith
  let g : (Given N × ℝ) × S07.CornerPath → (Given N × ℝ) × S12.SidePath := fun q => (q.1, P661.limPath q.2 q.1.1.2.2)
  have mg : Measurable g := measurable_fst.prodMk (limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd))
  refine h2.ae_le ?_
  have mB : NullMeasurableSet {y : (Given N × ℝ) × S12.SidePath | Elim h m y.2 y.1.2 y.1.1.2.2 (giVal h m e C y.1.1) c}ᶜ
      ((ρ.prod (S07.uniformSplitLaw 1)).map g) :=
    (elim_meas hM aemeasurable_const measurable_snd.aemeasurable measurable_fst.snd.aemeasurable measurable_fst.fst.snd.snd.aemeasurable
      (gi_meas hM aemeasurable_const measurable_fst.fst.aemeasurable h e C) h c).compl
  change (ρ.prod (S07.uniformSplitLaw 1)).map g _ᶜ = 0
  rw [Measure.map_apply₀ mg.aemeasurable mB]
  refine measure_eq_zero_iff_ae_notMem.2 (P1644.ae_swap (mB.preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) ?_)
  filter_upwards [k0] with r hr
  by_cases hl : 0 < r.1.2.2
  swap
  · exact .of_forall fun v hv => hv fun h => absurd h hl
  filter_upwards [hP r.1.2.2 hl (-(giVal h m e C r.1 + c.2 * r.2 * r.1.2.2)) c.1.length
    (fun k => ((c.1.get k).2.1, specOf (mosaicRequests h) m (c.1.get k).2.2.1, specOf (mosaicRequests h) m (c.1.get k).2.2.2)) (fun k => (c.1.get k).1)]
    with v hv hn
  refine hn fun _ hgood he => ?_
  obtain ⟨d, e1, e2⟩ := hv hgood (by
    rw [lowSum_eq] at he
    simp only [limLow] at he
    linarith)
  have hc : c.2 = 0 := by
    by_contra hc
    exact hr hl hc d e1
  refine ⟨hc, d, ?_, e2⟩
  rw [← e1, hc]; push_cast; ring

theorem tree_given (h : ℕ) (m : MosaicMarks) (L : PrimaryLimit) (A : S12.Address) (C : Tree) :
    treeVal h m L C = giVal h m C.1 (fun i : Fin C.2.length => (C.2.get i).2) (given L A fun i : Fin C.2.length => (C.2.get i).1) := by
  unfold treeVal giVal given lims
  rw [← Fin.sum_univ_fun_getElem]; rfl

/-- **The step at almost every sample and marks, for one combination.** -/
theorem elim_ae (hB : BranchLaw) (hP : PathGeneric) (hM : LowMeasurable) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law]
    (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) (A : S12.Address) (c : Lv) (C : Tree) (hC : ∀ q ∈ C.2, ¬ Below A q.1) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Elim h z.2 (pathAt (p.limit z.1) A) ((p.limit z.1).sources (Encodable.encode A)) ((p.limit z.1).perimeter A)
      (treeVal h z.2 (p.limit z.1) C) c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hB Ω p hp hm A C.2.length (fun i => (C.2.get i).1) fun i => hC _ (List.get_mem _ _)
  have fm : SFinite mosaicMarkLaw := by have := P657.seeds_probability; unfold mosaicMarkLaw; infer_instance
  simp only [tree_given h _ _ A C]
  have mA := (elim_meas (μ := p.law.prod mosaicMarkLaw) hM measurable_snd.aemeasurable a3.comp_fst a2.comp_fst a1.comp_fst.snd.snd
    (gi_meas hM measurable_snd.aemeasurable a1.comp_fst h C.1 fun i => (C.2.get i).2) h c).compl
  have sw : Measure.QuasiMeasurePreserving Prod.swap (mosaicMarkLaw.prod p.law) (p.law.prod mosaicMarkLaw) :=
    ⟨measurable_swap, by rw [Measure.prod_swap]⟩
  have key := P1644.ae_swap (mA.preimage sw) (.of_forall fun m => ?_)
  · have sw' : Measure.QuasiMeasurePreserving Prod.swap (p.law.prod mosaicMarkLaw) (mosaicMarkLaw.prod p.law) :=
      ⟨measurable_swap, by rw [Measure.prod_swap]⟩
    exact (sw'.ae key).mono fun z hz => not_not.1 hz
  have b2 := a1.prodMk a2
  have f1 : IsFiniteMeasure (p.law.map fun ω => given (p.limit ω) A fun i => (C.2.get i).1) := inferInstance
  have f2 : IsFiniteMeasure (p.law.map fun ω => (given (p.limit ω) A fun i => (C.2.get i).1, (p.limit ω).sources (Encodable.encode A))) := inferInstance
  exact (ae_of_ae_map (b2.prodMk a3) (elim_fixed hP hM a4 a5 h m c C.1 fun i => (C.2.get i).2)).mono fun ω hω hn => hn hω

/-- **The step for all addresses and combinations at once.** -/
theorem elim_all (hB : BranchLaw) (hP : PathGeneric) (hM : LowMeasurable) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law]
    (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (A : S12.Address) (c : Lv) (C : Tree), (∀ q ∈ C.2, ¬ Below A q.1) →
      Elim h z.2 (pathAt (p.limit z.1) A) ((p.limit z.1).sources (Encodable.encode A)) ((p.limit z.1).perimeter A) (treeVal h z.2 (p.limit z.1) C) c := by
  have cS : Countable F14.Side := Function.Injective.countable (f := fun s : F14.Side => decide (s = .left)) fun a b => by cases a <;> cases b <;> simp
  refine ae_all_iff.2 fun A => ae_all_iff.2 fun c => ae_all_iff.2 fun C => ?_
  by_cases hC : ∀ q ∈ C.2, ¬ Below A q.1
  · exact (elim_ae hB hP hM hp hm h A c C hC).mono fun z hz _ => hz
  · exact .of_forall fun z hz => absurd hz hC

end CriticalFK.P1682
#print axioms CriticalFK.P1682.elim_all
