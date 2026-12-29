import CriticalFK.P1942Plan
import CriticalFK.P1965Tools
import CriticalFK.P1965Rec

/-! P1965: **`P1942.Gap3`, the records with fresh loops.** J0 is a law of cut records (`S08.P5_9`). Its loops are forgotten; J' is drawn by Q from the central
loop and its flag; the new loops are the walls of J', the new decorations are the nested loops of the two fields which J' shows in the charts of J0. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1965
open ST3 S08 P1699 P1942
open S10 (AuxiliaryField)
open S44 (levelLaw)

local instance : PolishSpace Loop := loop_polish
local instance : PolishSpace LoopCollection := collection_polish
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : StandardBorelSpace (Fld dWin) := P650.standard_fld
local instance : IsProbabilityMeasure (levelLaw 0) := P202.isProbability_gff Lib.N31_1Fin.dwin_adm 0
local instance : IsProbabilityMeasure S48.fairBit := P659.fairBit_probability
local instance : IsProbabilityMeasure halfLaw := by unfold halfLaw; infer_instance

/-- Central loop with its flag, and the charts. -/
abbrev Key := (Loop × Bool) × (Bool → SphereClosureMap)
def key (r : CutRecord) : Key := (r.1.2.2,r.2.2.1)
theorem key_measurable : Measurable key := by unfold key; fun_prop

/-- The charts of a valid record. -/
theorem side_charts {r : CutRecord} (h : r.Valid 2) : SideCharts (key r).1.1 (key r).1.2 (key r).2 := by
  obtain ⟨-, -, -, -, -, h1, h2, i1, i2, -⟩ := h.1
  intro b
  cases b
  · obtain ⟨M, φ, a1, a2, a3, a4, a5, -⟩ := h1
    refine ⟨i1, M, φ, a1, a2, a3, ?_, a5⟩
    simpa [key, forgetPalm] using a4
  · obtain ⟨M, φ, a1, a2, a3, a4, a5, -⟩ := h2
    refine ⟨i2, M, φ, a1, a2, a3, ?_, a5⟩
    simpa [key, forgetPalm] using a4

/-- State, central loop, flag; and J'. -/
def look (y : DecoratedPalmPoint × AuxiliaryField) : (ST2.State × Loop × Bool) × AuxiliaryField := ((y.1.1,y.1.2.2),y.2)
theorem look_measurable : Measurable look := by unfold look; fun_prop

/-- `signedPalm` lies over the Palm measure. If there were no companion kernel, both would be 0. -/
theorem signed_fst [SFinite criticalDecoratedPalm] {Q : Kernel (Loop × Bool) AuxiliaryField} (hQ : IsHalves Q) : signedPalm.map Prod.fst = criticalDecoratedPalm := by
  have := hQ.markov
  by_cases h : ∃ K, I01.FieldCompanionKernelSpec K
  · have : IsMarkovKernel I01.fieldCompanionKernel := by
      unfold I01.fieldCompanionKernel; rw [dite_eq_left h]; exact h.choose_spec.1
    have : IsMarkovKernel P1853.seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
    exact Measure.fst_compProd _ _
  · have h0 : I01.fieldCompanionKernel = 0 := by unfold I01.fieldCompanionKernel; rw [dite_eq_right h]
    have h1 : P1853.seenKernel.comap tgt tgt_measurable = 0 := by
      have : IsSFiniteKernel I01.fieldCompanionKernel := by rw [h0]; infer_instance
      ext1 d
      rw [Kernel.comap_apply, P1853.seenKernel, Kernel.map_apply _ measurable_fst, P705.targetKernel_apply, h0]
      simp
    have h2 : signedPalm = 0 := by unfold signedPalm; rw [h1]; simp
    have m : Measurable fun d : DecoratedPalmPoint => (d.1,d.2.2) := by fun_prop
    have h3 := congrArg (Measure.map Prod.fst) hQ.given
    rw [h2, Measure.map_zero, Measure.map_zero] at h3
    have h4 : criticalDecoratedPalm.map (fun d => (d.1,d.2.2)) = 0 := (Measure.fst_compProd _ _).symm.trans h3.symm
    rw [h2, Measure.map_zero, (Measure.map_eq_zero_iff m.aemeasurable).1 h4]

theorem palm_standard : StandardBorelSpace DecoratedPalmPoint := by
  have := P189.state_standard
  infer_instance

/-- The loops of J' are a Borel map of state, central loop, flag, J', up to null sets. -/
theorem loops_aem {Q : Kernel (Loop × Bool) AuxiliaryField} (hQ : IsHalves Q) :
    AEMeasurable (fun s : (ST2.State × Loop × Bool) × AuxiliaryField => loopsOf s.2) (signedPalm.map look) := by
  have := palm_standard
  have := P189.state_standard
  have : SFinite signedPalm := by unfold signedPalm; infer_instance
  let := upgradeStandardBorel ((ST2.State × Loop × Bool) × AuxiliaryField)
  exact aem_of_comp look_measurable (by fun_prop : Measurable fun y : DecoratedPalmPoint × AuxiliaryField => y.1.2.1) hQ.loops

theorem Gap3_of (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) : CriticalFK.P1942.Gap3 := by
  intro Q hQ hN
  have := hQ.markov
  have := P189.record_standard
  have := P189.state_standard
  have := palm_standard
  obtain ⟨J₀, i₁, i₂, jv, -, -⟩ := h9.1
  have j₁ : J₀.map Prod.fst = criticalDecoratedPalm := i₁
  have j₂ : J₀.map P495.recordPair = pairsLaw := i₂
  have hσ : SigmaFinite J₀ := P495.record_sigmaFinite j₂
  have sD : SFinite criticalDecoratedPalm := by rw [← j₁]; infer_instance
  -- the law of the charts, made finite
  have f0 : IsFiniteMeasure J₀.toFinite := by infer_instance
  have s0 : SFinite J₀.toFinite := P1853.sfin _
  have mk := key_measurable
  let ν : Measure Key := J₀.toFinite.map key
  have fν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have sν : SFinite ν := P1853.sfin ν
  have ac : J₀.map key ≪ ν := (absolutelyContinuous_toFinite J₀).map mk
  have mc : Measurable fun d : DecoratedPalmPoint => d.2.2 := by fun_prop
  have n1 : ν.map Prod.fst ≪ criticalDecoratedPalm.map (fun d => d.2.2) := by
    rw [← j₁, Measure.map_map mc measurable_fst, Measure.map_map measurable_fst mk]
    exact (toFinite_absolutelyContinuous J₀).map (mc.comp measurable_fst)
  have n2 : ∀ᵐ k ∂ν, SideCharts k.1.1 k.1.2 k.2 := by
    rcases (isEmpty_or_nonempty CutRecord).symm with h0 | h0
    · refine MoT.S15O3.ae_map_law (p := fun k : Key => SideCharts k.1.1 k.1.2 k.2) mk.aemeasurable ?_
      rw [ae_toFinite]
      exact jv.mono fun r hr => side_charts hr
    · have h1 : ν = 0 := by change J₀.toFinite.map key = 0; rw [Measure.eq_zero_of_isEmpty J₀.toFinite, Measure.map_zero]
      simp [h1]
  obtain ⟨F, mF, lF, rF⟩ := hQ.free ν sν n1 n2
  have dF := hN ν sν n1 n2
  -- the sample space
  let M : Measure (CutRecord × AuxiliaryField) := J₀ ⊗ₘ Q.comap (fun r => r.1.2.2) (by fun_prop)
  have hM : M.map Prod.fst = J₀ := Measure.fst_compProd _ _
  have mq : Measurable fun y : CutRecord × AuxiliaryField => (key y.1,y.2) := (mk.comp measurable_fst).prodMk measurable_snd
  have up {p : Key × AuxiliaryField → Prop} (h : ∀ᵐ y ∂ν ⊗ₘ Q.comap Prod.fst measurable_fst, p y) : ∀ᵐ y ∂M, p (key y.1,y.2) := by
    have e : ν ⊗ₘ Q.comap Prod.fst measurable_fst = _ := map_compProd_comap J₀.toFinite mk (Q.comap Prod.fst measurable_fst)
    rw [e] at h
    have h1 := ae_of_ae_map (mk.prodMap measurable_id).aemeasurable h
    exact ((absolutelyContinuous_toFinite J₀).compProd_left _).ae_le h1
  have reads : ∀ᵐ y ∂M, ReadsAt y.2 y.1.1.2.2.1 y.1.2.2.1 (F (key y.1,y.2)) := up rF
  have decos : ∀ᵐ y ∂M, ∀ v, ReadsAt y.2 y.1.1.2.2.1 y.1.2.2.1 v → ∀ b, InteriorDecoration (loopsOf y.2) (P650.nst (v.2 b))
      (sideDomain y.1.1.2.2.1 (xor y.1.1.2.2.2 b)) (y.1.2.2.1 b) ∧ (P650.nst (v.2 b)).IsSimpleDisjoint := up dF
  -- the loops of J'
  let p₁ : CutRecord × AuxiliaryField → (ST2.State × Loop × Bool) × AuxiliaryField := fun y => ((y.1.1.1,y.1.1.2.2),y.2)
  have mp₁ : Measurable p₁ := by fun_prop
  have ms : Measurable fun d : DecoratedPalmPoint => (d.1,d.2.2) := by fun_prop
  have eS : M.map p₁ = signedPalm.map look := by
    have e1 : signedPalm.map look = _ := hQ.given
    rw [e1, ← j₁, Measure.map_map ms measurable_fst, map_compProd_comap J₀ (ms.comp measurable_fst)]
    rfl
  have aL := loops_aem hQ
  let N := aL.mk _
  have mN : Measurable N := aL.measurable_mk
  have eN : ∀ᵐ s ∂signedPalm.map look, loopsOf s.2 = N s := aL.ae_eq_mk
  have eN' : ∀ᵐ y ∂M, loopsOf y.2 = N (p₁ y) := ae_of_ae_map mp₁.aemeasurable (by rw [eS]; exact eN)
  have eN'' : ∀ᵐ y ∂signedPalm, loopsOf y.2 = N (look y) := ae_of_ae_map look_measurable.aemeasurable eN
  -- the new records
  have mnst : Measurable P650.nst := P650.nst_spec.1
  have mD : Measurable fun v : Bool × (Bool → Fld dWin) => fun b => P650.nst (v.2 b) := by fun_prop
  let R : CutRecord × AuxiliaryField → CutRecord := fun y =>
    ((y.1.1.1,N (p₁ y),y.1.1.2.2),y.1.2.1,y.1.2.2.1,fun b => P650.nst ((F (key y.1,y.2)).2 b))
  have mR : Measurable R := by
    have a1 := mN.comp mp₁
    have a2 := mD.comp (mF.comp mq)
    exact ((by fun_prop : Measurable fun y : CutRecord × AuxiliaryField => y.1.1.1).prodMk (a1.prodMk (by fun_prop))).prodMk
      ((by fun_prop : Measurable fun y : CutRecord × AuxiliaryField => y.1.2.1).prodMk
        ((by fun_prop : Measurable fun y : CutRecord × AuxiliaryField => y.1.2.2.1).prodMk a2))
  have k₁ : (M.map R).map Prod.fst = criticalDecoratedPalm := by
    let t : (ST2.State × Loop × Bool) × AuxiliaryField → DecoratedPalmPoint := fun s => (s.1.1,N s,s.1.2)
    have mt : Measurable t := by fun_prop
    rw [Measure.map_map measurable_fst mR]
    have e1 : M.map (Prod.fst ∘ R) = (M.map p₁).map t := (Measure.map_map mt mp₁).symm
    rw [e1, eS, Measure.map_map mt look_measurable, ← signed_fst hQ]
    refine Measure.map_congr ?_
    filter_upwards [eN'', hQ.loops] with y h1 h2
    change (y.1.1,N (look y),y.1.2.2) = y.1
    rw [← h1, ← h2]
  have k₂ : (M.map R).map P495.recordPair = pairsLaw := by
    have mpair : Measurable fun r : CutRecord => r.2.1 := by fun_prop
    have e0 : J₀.map (fun r : CutRecord => r.2.1) = quantumPairLaw 2 criticalPalmConstant := by
      have h := congrArg (Measure.map Prod.fst) j₂
      rw [Measure.map_map measurable_fst P495.measurable_recordPair] at h
      refine h.trans ?_
      exact Measure.fst_prod
    have e1 := free_lift mk (Q.comap Prod.fst measurable_fst) mF lF ac mpair
    have e2 : halfLaw.map (fun v => fun b => P650.nst (v.2 b)) =
        Measure.pi fun _ : Bool => (nestedDiskLaw 1 zero_lt_one : Measure LoopCollection) := by
      have h : halfLaw.map Prod.snd = Measure.pi fun _ : Bool => levelLaw 0 := Measure.snd_prod
      have m2 : Measurable fun f : Bool → Fld dWin => fun b => P650.nst (f b) := by fun_prop
      have h' : halfLaw.map (fun v => fun b => P650.nst (v.2 b)) = (halfLaw.map Prod.snd).map fun f => fun b => P650.nst (f b) :=
        (Measure.map_map m2 measurable_snd).symm
      rw [h', h, Measure.pi_map_pi fun _ => mnst.aemeasurable]
      exact congrArg Measure.pi (funext fun _ => P650.nst_spec.2.1)
    have sq := (P189.pair_facts P192.intrinsic_version_closed).1
    rw [Measure.map_map P495.measurable_recordPair mR, pairsLaw, decoratedPairLaw, ← e2, ← e0]
    have e3 := Measure.map_prod_map (J₀.map fun r : CutRecord => r.2.1) halfLaw measurable_id mD
    rw [Measure.map_id] at e3
    rw [e3, ← e1]
    exact (Measure.map_map (μ := M) (measurable_id.prodMap mD) ((mpair.comp measurable_fst).prodMk (mF.comp mq))).symm
  have kv : ∀ᵐ r ∂M.map R, r.Valid 2 := by
    have h1 : ∀ᵐ y ∂M, y.1.Valid 2 := ae_of_ae_map measurable_fst.aemeasurable (by rw [hM]; exact jv)
    have h2 : ∀ᵐ y ∂M, (R y).Valid 2 := by
      filter_upwards [h1, reads, decos, eN'] with y a1 a2 a3 a4
      have a5 := a3 _ a2
      rw [a4] at a5
      refine ⟨a1.1, ?_, ?_⟩
      · have := (a5 false).1; rwa [Bool.xor_false] at this
      · have := (a5 true).1; rwa [Bool.xor_true] at this
    rcases (isEmpty_or_nonempty (CutRecord × AuxiliaryField)).symm with h0 | h0
    · exact MoT.S15O3.ae_map_law mR.aemeasurable h2
    · have h1 : M = 0 := Measure.eq_zero_of_isEmpty _
      simp [h1]
  refine ⟨M.map R, isRec_of h9 hL hC k₁ k₂ kv, ?_⟩
  -- the loops are fresh
  have msk := skel_measurable
  have e1 : (M.map R).map skel = J₀.map skel := by
    rw [Measure.map_map msk mR, ← hM, Measure.map_map msk measurable_fst]; rfl
  have mpr : Measurable (Prod.map skel (id : AuxiliaryField → AuxiliaryField)) := msk.prodMap measurable_id
  have e2 : ((M.map R).map skel) ⊗ₘ Q.comap (fun k : Skel => k.1.2) (by fun_prop) = M.map (Prod.map skel id) := by
    rw [e1, map_compProd_comap J₀ msk]; rfl
  let q : Skel × AuxiliaryField → (ST2.State × Loop × Bool) × AuxiliaryField := fun y => (y.1.1,y.2)
  have mq' : Measurable q := by fun_prop
  have a1 : AEMeasurable (fun y : Skel × AuxiliaryField => (y.1,loopsOf y.2)) (M.map (Prod.map skel id)) := by
    refine measurable_fst.aemeasurable.prodMk (AEMeasurable.comp_measurable (g := fun s : (ST2.State × Loop × Bool) × AuxiliaryField => loopsOf s.2) (f := q) ?_ mq')
    rw [Measure.map_map mq' mpr]
    exact eS ▸ aL
  unfold Loose
  rw [e2, AEMeasurable.map_map_of_aemeasurable a1 mpr.aemeasurable,
    Measure.map_map (msk.prodMk (by fun_prop : Measurable fun r : CutRecord => r.1.2.1)) mR]
  refine Measure.map_congr ?_
  filter_upwards [eN'] with y hy
  change (skel y.1,N (p₁ y)) = (skel y.1,loopsOf y.2)
  rw [hy]

end CriticalFK.P1965
#print axioms CriticalFK.P1965.Gap3_of
