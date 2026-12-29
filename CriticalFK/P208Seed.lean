import CriticalFK.P208Propagation
import CriticalFK.P202Atoms
import CriticalFK.P209Single

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202 LQGMetric

/-- The auxiliary law has no atoms. -/
theorem auxiliary_no_atom (J₀ : AuxiliaryField) : ∀ᵐ J ∂auxiliaryLaw, J ≠ J₀ := by
  have := P206.auxiliary_standardBorel
  have : Nonempty PlaneField := ⟨0⟩
  obtain ⟨φ, hφ, -⟩ := P209.exists_unit_test (U := ⊤) (by exact Set.univ_nonempty)
  obtain ⟨P, hP, hg, -⟩ := plane_regular 0
  rw [← phaseMixture_eq P hg]
  unfold phaseMixture
  refine ae_map_of measurable_addPhase' ?_
  let N : Set (PlaneField × ℝ) := {x | cis (x.1 φ + commonPeriod * x.2) = J₀.character φ}
  have hm : Measurable fun x : PlaneField × ℝ => cis (x.1 φ + commonPeriod * x.2) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (((measurable_distOn_apply φ).comp measurable_fst).add
      (measurable_snd.const_mul _))
  have hN : MeasurableSet N := measurableSet_eq_fun hm measurable_const
  have h0 : (P.prod phaseLaw) N = 0 := by
    rw [Measure.measure_prod_null hN]
    refine ae_of_all _ fun h => ?_
    show phaseLaw (Prod.mk h ⁻¹' N) = 0
    have h1 : (Prod.mk h ⁻¹' N).Countable := by
      refine ((countable_cis (J₀.character φ)).preimage (f := fun u : ℝ => h φ + commonPeriod * u) ?_)
      intro a b hab
      exact mul_left_cancel₀ commonPeriod_pos.ne' (add_left_cancel hab)
    exact Measure.restrict_apply_eq_zero' measurableSet_Icc |>.2 ((h1.mono inter_subset_left).measure_zero _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx he
  refine hx ?_
  show cis (x.1 φ + commonPeriod * x.2) = J₀.character φ
  have h2 : IsRealLift J₀ (LQGMetric.addConst x.1 (commonPeriod * x.2)) := he
  rw [P209.character_lift h2 hφ, GFFInv.addConst_apply]
  congr 2
  change commonPeriod * x.2 = mass φ * (commonPeriod * x.2)
  rw [hφ, one_mul]


/-- Reconstruction and the diffuse field marginal exclude the empty
preliminary system, before wall determination has been proved. -/
theorem preliminary_nonempty (hb : S10.U6_1b) (p : Bool) :
    ∀ᵐ x ∂preliminaryLaw p, ∃ W, Occurs x.2 W := by
  obtain ⟨rec, -, hre⟩ := (hb p).2.2.2.2.2
  have hne := auxiliary_no_atom (rec fun _ => none)
  rw [← (hb p).1.2.1] at hne
  filter_upwards [hre, ae_of_ae_map measurable_fst.aemeasurable hne] with x hr hn
  by_contra h
  have he : x.2 = fun _ => none := by
    funext n
    by_contra hn
    obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.mp hn
    exact h ⟨W, n, hW⟩
  exact hn (hr.symm.trans (congrArg rec he))

theorem conditional_pairs_nonempty (hb : S10.U6_1b) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      (∃ W, Occurs x.2.1 W) ∧ (∃ V, Occurs x.2.2 V) := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsMarkovKernel (wallKernel q) := (hb q).2.1.1
  have hp := preliminary_nonempty hb p
  have hq := preliminary_nonempty hb q
  rw [← (hb p).2.1.2] at hp
  rw [← (hb q).2.1.2] at hq
  exact (P206.ae_conditional_product_left hp).and (P206.ae_conditional_product_right hq)

/-- A precise reduction of determination to one shared unmarked loop.
This is an equivalence, not an additional premise in a statement wrapper. -/
theorem U6_1h_iff_shared_loop (hb : S10.U6_1b) :
    S10.U6_1h ↔ ∀ p : Bool,
      ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
        ∃ W V, Occurs x.2.1 W ∧ Occurs x.2.2 V ∧ W.loop = V.loop := by
  rw [U6_1h_iff_joint_sameLoops hb]
  constructor
  · intro h p
    filter_upwards [h p, conditional_pairs_nonempty hb p p] with x hx hn
    obtain ⟨W, hW⟩ := hn.1
    obtain ⟨V, hV, he⟩ := hx.1 W hW
    exact ⟨W, V, hW, hV, he⟩
  · intro h p
    filter_upwards [h p, conditional_sameLoops_of_shared_loop hb p p] with x hx hs
    exact hs hx

/-- Conditional copies either have exactly the same physical walls or
every wall of one is disjoint from every wall of the other. -/
theorem conditional_same_or_disjoint (hb : S10.U6_1b) (hl : S10.L6_2)
    (h4 : S10.L6_4) (p : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
      SameSystem x.2.1 x.2.2 ∨
        ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V →
          Disjoint W.loop.trace V.loop.trace := by
  filter_upwards [conditional_sameLoops_of_shared_loop hb p p,
    conditional_sameWall_of_loop_eq hb p p,
    conditional_sameParity_disjoint_of hb hl h4 p] with x hs hm hd
  by_cases he : ∃ W V, Occurs x.2.1 W ∧ Occurs x.2.2 V ∧ W.loop = V.loop
  · left
    have h := hs he
    constructor
    · intro W hW
      obtain ⟨V, hV, hWV⟩ := h.1 W hW
      exact ⟨V, hV, hm W V hW hV hWV⟩
    · intro V hV
      obtain ⟨W, hW, hWV⟩ := h.2 V hV
      exact ⟨W, hW, hm W V hW hV hWV⟩
  · exact Or.inr fun W V hW hV => hd W V hW hV fun hWV => he ⟨W, V, hW, hV, hWV⟩

end CriticalFK.P208
