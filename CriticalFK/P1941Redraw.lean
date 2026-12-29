import CriticalFK.P1941World
import CriticalFK.P1941Cond

/-! P1941, part 8: the last clause of `IsFan`: given the past, the nodes of the generation d are independent, each drawn by the conditional law of the tree space
given its disk with loops and its target (`redraw_law`). The past is a function of what is known and of the loops of the disks of the generation d (`past_same`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open S48 (StepData LoopDisk unitLaw TreeSpace FanSpace ask)
open P650
open P1854 (seedLaw germLaw gift Gift ChainAt gift_snoc)
open Gen (Lv Lo)

abbrev Kz (d : ℕ) := Kd d × (Lo d → Nz)
instance kz_space (d : ℕ) : MeasurableSpace (Kz d) := Prod.instMeasurableSpace
/-- What is known, with the noises of the shorter addresses. -/
def knz (d : ℕ) (z : Zw) : Kz d := (known d z.1, fun b => z.2 b.1)
/-- The noises of the generation d. -/
def nds (d : ℕ) (z : Zw) (a : Lv d) : Nd := (fes d z.1 a, z.2 a.1)

theorem fes_meas (C : ∀ a, ChainAt a) (d : ℕ) : AEMeasurable (fes d) seedLaw := AEMeasurable.of_eval fun a =>
  (aemeasurable_pi_iff.1 (flds_meas C d) a).prodMk ((measurable_pi_apply a.1).comp measurable_snd.snd).aemeasurable

theorem knz_meas (C : ∀ a, ChainAt a) (d : ℕ) : AEMeasurable (knz d) (seedLaw.prod vsLaw) := by
  have m : Measurable fun (z : Zw) (b : Lo d) => z.2 b.1 := measurable_pi_iff.2 fun b => (measurable_pi_apply b.1).comp measurable_snd
  exact ((known_meas C d).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk m.aemeasurable

theorem nds_meas (C : ∀ a, ChainAt a) (d : ℕ) : AEMeasurable (nds d) (seedLaw.prod vsLaw) := AEMeasurable.of_eval fun a =>
  ((aemeasurable_pi_iff.1 (fes_meas C d) a).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
    ((measurable_pi_apply a.1).comp measurable_snd).aemeasurable

/-- **The noises of a generation are independent of what is known.** -/
theorem nodes_law (F : Facts) (C : ∀ a, ChainAt a) (d : ℕ) : (seedLaw.prod vsLaw).map (fun z => (knz d z, nds d z)) =
    ((seedLaw.prod vsLaw).map (knz d)).prod (Measure.infinitePi fun _ : Lv d => ndLaw) := by
  have aK := known_meas C d
  have aF := fes_meas C d
  set κ := seedLaw.map (known d) with hκ
  have : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff aK).2 inferInstance
  set E := Measure.infinitePi fun _ : Lv d => feLaw
  set P := Measure.infinitePi fun _ : Lo d => nzLaw
  have pr : MeasurePreserving (fun (V : Vs) (b : Lo d) => V b.1) vsLaw P := Gen.pull_law nzLaw (Subtype.val_injective (p := fun a : List ℕ => a.length < d))
  have aD : AEMeasurable (fun ζ => (known d ζ, fes d ζ)) seedLaw := aK.prodMk aF
  have pD : MeasurePreserving (aD.mk _) seedLaw (κ.prod E) := ⟨aD.measurable_mk, by
    rw [← Measure.map_congr aD.ae_eq_mk]; exact draws_law C (level_law F C d)⟩
  -- known part, noises of the shorter addresses, fields and spare variables
  let G : Zw → Kz d × (Lv d → Fe) := fun z => (knz d z, fes d z.1)
  have q1 := (P1854.swap_right κ E P).comp (pD.prod pr)
  have aG : AEMeasurable G (seedLaw.prod vsLaw) := (knz_meas C d).prodMk (aF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have l1 : (seedLaw.prod vsLaw).map G = (κ.prod P).prod E := by
    rw [← q1.map_eq]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae aD.ae_eq_mk] with z hz
    show ((known d z.1, _), fes d z.1) = (((aD.mk _ z.1).1, _), (aD.mk _ z.1).2)
    rw [← hz]; rfl
  have l2 : (seedLaw.prod vsLaw).map (knz d) = κ.prod P := by
    have h := congrArg (Measure.map Prod.fst) l1
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable aG, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  have l3 := Gen.past_fresh (ρ := seedLaw) (l := nzLaw) (F := G) aG d fun y T T' hT => by
    refine Prod.ext (Prod.ext rfl (funext fun b => hT b.1 b.2)) rfl
  change (seedLaw.prod vsLaw).map _ = ((seedLaw.prod vsLaw).map G).prod _ at l3
  rw [l1] at l3
  have mr : Measurable fun (z : Zw) (a : Lv d) => z.2 a.1 := measurable_pi_iff.2 fun a => (measurable_pi_apply a.1).comp measurable_snd
  have q2 := ((MeasurePreserving.id (κ.prod P)).prod (Gen.zip_law (fun _ : Lv d => feLaw) nzLaw)).comp
    (measurePreserving_prodAssoc (κ.prod P) E (Measure.infinitePi fun _ : Lv d => nzLaw))
  have l4 := q2.map_eq
  rw [← l3, AEMeasurable.map_map_of_aemeasurable q2.measurable.aemeasurable (aG.prodMk mr.aemeasurable)] at l4
  rw [l2]
  exact l4

variable {S : Code → StepData} {f : LoopDisk → I → Code} {M : List ℕ → Sd → Smp}

/-- The loops of the disks down to the generation d. -/
theorem loops_same {ζ ζ' : Sd} (g : ∀ a, Good (sm ζ a)) (g' : ∀ a, Good (sm ζ' a)) {d : ℕ} (h : raw d ζ = raw d ζ')
    (l : ∀ a : Lv d, nst (gf ζ a.1).field = nst (gf ζ' a.1).field) (k : ℕ) :
    ∀ a : List ℕ, a.length + k = d → nst (gf ζ a).field = nst (gf ζ' a).field := by
  induction k with
  | zero => exact fun a ha => l ⟨a, ha⟩
  | succ k ih =>
    intro a ha
    have hk : kn (sm ζ a) = kn (sm ζ' a) := congrFun (congrArg (fun z : Raw d => z.2) h) ⟨a, by omega⟩
    have hl : kidLoops (sm ζ a) = kidLoops (sm ζ' a) := funext fun i => by
      have e := ih (a ++ [i]) (by rw [List.length_append, List.length_singleton]; omega)
      unfold gf at e
      rw [gift_snoc, gift_snoc] at e
      exact e
    exact congrArg (fun s : StepData => s.disk.2) (step_same (g a) (g' a) hk hl)

/-- The past of the generation d. -/
def pastOf (S : Code → StepData) (f : LoopDisk → I → Code) (M : List ℕ → Sd → Smp) (d : ℕ) (z : Zw) : (Lo d → Om) × LoopDisk × (List ℕ → ℕ → ℝ) :=
  ((fun a => (fanOf S f M).node z a.1), (treeOf S f).disk ((fanOf S f M).node z []), (fanOf S f M).marks z)

theorem past_same {z z' : Zw} (h : FineZ S f M z) (h' : FineZ S f M z') {d : ℕ} (e : knz d z = knz d z')
    (l : (fun a => loopsOf (nds d z a)) = fun a => loopsOf (nds d z' a)) : pastOf S f M d z = pastOf S f M d z' := by
  have hr : raw d z.1 = raw d z'.1 := congrArg (fun x : Kz d => x.1.1) e
  have hl : ∀ a : List ℕ, a.length ≤ d → nst (gf z.1 a).field = nst (gf z'.1 a).field := fun a ha =>
    loops_same h.fine.good h'.fine.good hr (fun a => congrFun l a) (d - a.length) a (by omega)
  refine Prod.ext (funext fun b => ?_) (Prod.ext ?_ (congrArg (fun x : Raw d => x.1.2) hr))
  · show (code (M b.1 z.1), z.2 b.1) = (code (M b.1 z'.1), z'.2 b.1)
    rw [h.fine.read, h'.fine.read]
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (congrFun (congrArg (fun x : Kz d => x.2) e) b)
    · exact congrFun (congrArg (fun x : Raw d => x.2) hr) b
    · show nst (kidM (sm z.1 b.1) i) = nst (kidM (sm z'.1 b.1) i)
      rw [← h.fine.kid, ← h'.fine.kid]
      have e2 := hl (b.1 ++ [i]) (by rw [List.length_append, List.length_singleton]; exact b.2)
      unfold gf at e2
      rw [gift_snoc, gift_snoc] at e2
      exact e2
  · show (treeOf S f).disk _ = (treeOf S f).disk _
    rw [h.disk, h'.disk]
    have hq : (sm z.1 []).1.1 = (sm z'.1 []).1.1 := congrArg (fun q : Qu => q.1) (ques_same h.fine.good h'.fine.good hr [] (Nat.zero_le _))
    exact Prod.ext hq (hl [] (Nat.zero_le _))

theorem past_meas (F : Facts) (h : Steps S) (hf : Draws S f) (R : Reads M) (d : ℕ) : Measurable (pastOf S f M d) := by
  have m1 : Measurable fun (z : Zw) (a : Lo d) => (fanOf S f M).node z a.1 := measurable_pi_iff.2 fun a => node_meas_at R a.1
  have m2 : Measurable fun z : Zw => (treeOf S f).disk ((fanOf S f M).node z []) := (tree_isDisk F h hf).2.1.comp (node_meas_at R [])
  exact m1.prodMk (m2.prodMk measurable_fst.snd.fst)

theorem std_kz (d : ℕ) : StandardBorelSpace (Kz d) := by
  have := std_kd d
  have a4 : StandardBorelSpace Grow := StandardBorelSpace.pi_countable
  have a5 : StandardBorelSpace Nz := StandardBorelSpace.pi_countable
  have a6 : StandardBorelSpace (Lo d → Nz) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod
theorem std_zw : StandardBorelSpace Zw := by
  have a4 : StandardBorelSpace Grow := StandardBorelSpace.pi_countable
  have a5 : StandardBorelSpace Nz := StandardBorelSpace.pi_countable
  have a6 : StandardBorelSpace Vs := StandardBorelSpace.pi_countable
  have a7 : StandardBorelSpace Sd := inferInstance
  exact StandardBorelSpace.prod

/-- **The last clause.** -/
theorem redraw_law (F : Facts) (C : ∀ a, ChainAt a) (h : Steps S) (hf : Draws S f) (R : Reads M) {g : ST3.LoopCollection → I → Nd}
    (hg : Gen.Redraws ndLaw loopsOf g) (d : ℕ) (T : Finset (List ℕ)) {A : Set ((Lo d → Om) × LoopDisk × (List ℕ → ℕ → ℝ))} {B : List ℕ → Set Om}
    (hT : ∀ a ∈ T, a.length = d) (mA : MeasurableSet A) (mB : ∀ a, MeasurableSet (B a)) :
    (seedLaw.prod vsLaw) (pastOf S f M d ⁻¹' A ∩ {z | ∀ a ∈ T, (fanOf S f M).node z a ∈ B a}) =
      ∫⁻ z in pastOf S f M d ⁻¹' A, ∏ a ∈ T, redrawK g hg.meas (ask (treeOf S f) ((fanOf S f M).node z a)) (B a) ∂(seedLaw.prod vsLaw) := by
  have := std_kz d
  have := std_zw
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have s1 : StandardBorelSpace (Lv d → ST3.LoopCollection) := StandardBorelSpace.pi_countable
  have mP := past_meas F h hf R d
  have aK := knz_meas C d
  have aN := nds_meas C d
  have hZ : ∀ᵐ z ∂seedLaw.prod vsLaw, FineZ S f M z := fineZ_ae F C h hf R
  let W : Zw → Kz d × (Lv d → ST3.LoopCollection) := fun z => (knz d z, fun a => loopsOf (nds d z a))
  have aW : AEMeasurable W (seedLaw.prod vsLaw) :=
    aK.prodMk (AEMeasurable.of_eval fun a => loops_pres.measurable.comp_aemeasurable (aemeasurable_pi_iff.1 aN a))
  obtain ⟨z0, -⟩ := hZ.exists
  let _ : Nonempty Zw := ⟨z0⟩
  obtain ⟨A', mA', hA⟩ := Gen.event_factor aW mP.aemeasurable (J := fun w => pastOf S f M d (Function.invFunOn W {z | FineZ S f M z} w)) (hZ.mono fun z hz => by
    have hx : ∃ z' ∈ {z | FineZ S f M z}, W z' = W z := ⟨z, hz, rfl⟩
    have e := (Function.invFunOn_eq hx).symm
    exact past_same hz (Function.invFunOn_mem hx) (congrArg Prod.fst e) (congrArg Prod.snd e)) mA
  let T' : Finset (Lv d) := T.subtype fun a => a.length = d
  let G : Kz d × (Lv d → ST3.LoopCollection) → ℝ≥0∞ := fun w => if w ∈ A' then 1 else 0
  have mG : Measurable G := Measurable.ite mA' measurable_const measurable_const
  let φ : Lv d → Kz d × Nd → ℝ≥0∞ := fun a p => if node (p.1.1.2 a, p.2) ∈ B a.1 then 1 else 0
  have mφ : ∀ a, Measurable (φ a) := fun a => by
    have m : Measurable fun p : Kz d × Nd => node (p.1.1.2 a, p.2) :=
      node_meas.comp (((measurable_pi_apply a).comp measurable_fst.fst.snd).prodMk measurable_snd)
    exact Measurable.ite (m (mB a.1)) measurable_const measurable_const
  have key := Gen.cond_law hg aK aN (nodes_law F C d) mG T' mφ
  -- the nodes of the generation
  have hn : ∀ z, FineZ S f M z → ∀ a : Lv d, (fanOf S f M).node z a.1 = node ((knz d z).1.2 a, nds d z a) := fun z hz a => by
    show (code (M a.1 z.1), z.2 a.1) = _
    rw [hz.fine.read]; rfl
  have mE : MeasurableSet (pastOf S f M d ⁻¹' A ∩ {z | ∀ a ∈ T, (fanOf S f M).node z a ∈ B a}) := by
    refine (mP mA).inter ?_
    have : {z | ∀ a ∈ T, (fanOf S f M).node z a ∈ B a} = ⋂ a ∈ T, (fun z => (fanOf S f M).node z a) ⁻¹' B a := by ext z; simp
    rw [this]
    exact Finset.measurableSet_biInter T fun a _ => node_meas_at R a (mB a)
  have eL : (seedLaw.prod vsLaw) (pastOf S f M d ⁻¹' A ∩ {z | ∀ a ∈ T, (fanOf S f M).node z a ∈ B a}) =
      ∫⁻ z, G (W z) * ∏ a ∈ T', φ a (knz d z, nds d z a) ∂(seedLaw.prod vsLaw) := by
    rw [← lintegral_indicator_one mE]
    refine lintegral_congr_ae ?_
    filter_upwards [hZ, hA] with z hz hz2
    have e1 : ∏ a ∈ T', φ a (knz d z, nds d z a) = if ∀ a ∈ T, (fanOf S f M).node z a ∈ B a then 1 else 0 := by
      have e2 : ∀ a ∈ T', φ a (knz d z, nds d z a) = (fun a : List ℕ => if (fanOf S f M).node z a ∈ B a then (1 : ℝ≥0∞) else 0) a.1 := fun a _ => by
        simp only [φ]; rw [← hn z hz a]
      have e3 : ∏ a ∈ T', (fun a : List ℕ => if (fanOf S f M).node z a ∈ B a then (1 : ℝ≥0∞) else 0) a.1 =
          ∏ a ∈ T, if (fanOf S f M).node z a ∈ B a then (1 : ℝ≥0∞) else 0 :=
        Finset.prod_subtype_of_mem (fun a : List ℕ => if (fanOf S f M).node z a ∈ B a then (1 : ℝ≥0∞) else 0) hT
      refine (Finset.prod_congr rfl e2).trans (e3.trans ?_)
      rw [Finset.prod_ite_zero, Finset.prod_const_one]
    rw [e1]
    by_cases h1 : pastOf S f M d z ∈ A <;> by_cases h2 : ∀ a ∈ T, (fanOf S f M).node z a ∈ B a
    · have hm : z ∈ pastOf S f M d ⁻¹' A ∩ {z | ∀ a ∈ T, (fanOf S f M).node z a ∈ B a} := ⟨h1, h2⟩
      rw [indicator_of_mem hm, ite_eq_left h2]; simp only [G]; rw [ite_eq_left (hz2.1 h1)]; simp
    · rw [indicator_of_notMem fun x => h2 x.2, ite_eq_right h2, mul_zero]
    · rw [indicator_of_notMem fun x => h1 x.1]; simp only [G]; rw [ite_eq_right fun x => h1 (hz2.2 x), zero_mul]
    · rw [indicator_of_notMem fun x => h2 x.2, ite_eq_right h2, mul_zero]
  have eR : ∫⁻ z in pastOf S f M d ⁻¹' A, ∏ a ∈ T, redrawK g hg.meas (ask (treeOf S f) ((fanOf S f M).node z a)) (B a) ∂(seedLaw.prod vsLaw) =
      ∫⁻ z, G (W z) * ∏ a ∈ T', (∫⁻ u, φ a (knz d z, g (loopsOf (nds d z a)) u) ∂(volume : Measure I)) ∂(seedLaw.prod vsLaw) := by
    rw [← lintegral_indicator (mP mA)]
    refine lintegral_congr_ae ?_
    filter_upwards [hZ, hA] with z hz hz2
    have e1 : ∏ a ∈ T', (∫⁻ u, φ a (knz d z, g (loopsOf (nds d z a)) u) ∂(volume : Measure I)) =
        ∏ a ∈ T, redrawK g hg.meas (ask (treeOf S f) ((fanOf S f M).node z a)) (B a) := by
      rw [← Finset.prod_subtype_of_mem (fun a => redrawK g hg.meas (ask (treeOf S f) ((fanOf S f M).node z a)) (B a)) hT]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hy : ask (treeOf S f) ((fanOf S f M).node z a.1) = ((((ques (sm z.1 a.1)).1, loopsOf (nds d z a)) : LoopDisk), (ques (sm z.1 a.1)).2) := by
        refine Prod.ext (hz.disk a.1) ?_
        show S07.sidePath ((fanOf S f M).path z a.1) .left 0 = _
        rw [hz.path]
        exact congrArg Prod.fst (hz.fine.good a.1).start
      rw [hy]
      have mr : Measurable (redraw g ((((ques (sm z.1 a.1)).1, loopsOf (nds d z a)) : LoopDisk), (ques (sm z.1 a.1)).2)) :=
        (redraw_meas hg.meas).comp measurable_prodMk_left
      show _ = ((volume : Measure I).map (redraw g _)) (B a.1)
      rw [Measure.map_apply mr (mB a.1), ← lintegral_indicator_one (mr (mB a.1))]
      refine lintegral_congr fun u => ?_
      rw [indicator_apply]
      rfl
    rw [e1]
    by_cases h1 : pastOf S f M d z ∈ A
    · have hm : z ∈ pastOf S f M d ⁻¹' A := h1
      rw [indicator_of_mem hm]; simp only [G]; rw [ite_eq_left (hz2.1 h1), one_mul]
    · have hm : z ∉ pastOf S f M d ⁻¹' A := h1
      rw [indicator_of_notMem hm]; simp only [G]; rw [ite_eq_right fun x => h1 (hz2.2 x), zero_mul]
  rw [eL, eR]
  exact key

end CriticalFK.P1941
#print axioms CriticalFK.P1941.redraw_law
