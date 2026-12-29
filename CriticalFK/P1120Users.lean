import CriticalFK.P1120Roots

/-! P1120: the corrected rerooting theorem suffices for both users of `P801.Gap6`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1120
open S10 P801

/-- First user: the two-sided certificate chooses its own common root. -/
theorem sameLoops_of_certificate {p : Bool} {S T : WallSystem} (hS : ValidSystem p S)
    (hT : ValidSystem p T) (hc : GlobalPairSample S T) : P208.SameLoops S T := by
  obtain ⟨h, k, j, hs, hk, hst, hts, hsmall⟩ := hc
  obtain ⟨a, ea, eb⟩ := P801.exists_common_exhaustion hS hT hsmall
  exact rerootingOneRoot p a h k S T j hS hT ea eb
    (rooted_of_spherical hs a) (rooted_of_spherical hk a)
    (rootedComparison_of_full hst a a) (rootedComparison_of_full hts a a) hsmall

/-- `P801.determination_of_certificates` without its rerooting premise. -/
theorem determination_of_certificates (hb : S10.U6_1b) (hg : UniversalGibbs)
    (hc : ConditionalCoalescence) : S10.U6_1h := by
  apply (P208.U6_1h_iff_joint_sameLoops hb).2
  intro p
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
    rw [← (hb p).1.2.1]
    infer_instance
  have hp := (hb p).1
  have hv : ∀ᵐ x ∂auxiliaryLaw.compProd (wallKernel p), ValidSystem p x.2 := by
    rw [(hb p).2.1.2]
    exact hp.2.2.1.mono fun _ h => h.1
  have hpair := hc p (preliminaryLaw p) (preliminaryLaw p) hp hp
    (hg p _ hp) (hg p _ hp) (wallKernel p) (wallKernel p)
    inferInstance inferInstance (hb p).2.1.2 (hb p).2.1.2
  filter_upwards [hpair, P206.ae_conditional_product_left (η := wallKernel p) hv,
    P206.ae_conditional_product_right (κ := wallKernel p) hv] with x hx hleft hright
  exact sameLoops_of_certificate hleft hright hx

/-- The unmarked collection only depends on the loops. -/
theorem unmarked_eq_of_sameLoops {p : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem p T) (he : P208.SameLoops S T) :
    unmarked S = unmarked T := by
  apply P203.unmarked_eq_of_enumerates
  intro L
  rw [P203.valid_enumerates_unmarked hT L]
  by_cases hx : ∃ n W, S n = some W ∧ W.loop = L.val
  · obtain ⟨n, W, hn, hW⟩ := hx
    obtain ⟨V, ⟨m, hm⟩, hWV⟩ := he.1 W ⟨n, hn⟩
    rw [slots_singleton hS hn hW, slots_singleton hT hm (hWV.symm.trans hW)]
    simp
  · have hs : {n | ∃ W, S n = some W ∧ W.loop = L.val} = ∅ := by
      ext n
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hx ⟨n, h⟩
    have ht : {n | ∃ W, T n = some W ∧ W.loop = L.val} = ∅ := by
      ext n
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨V, hn, hV⟩
      obtain ⟨W, ⟨m, hm⟩, hWV⟩ := he.2 V ⟨n, hn⟩
      exact hx ⟨m, W, hm, hWV.trans hV⟩
    rw [hs, ht]

/-- The corrected `P801.TransportPair`: the two comparisons of separating cells are added. -/
def TransportPair (ν : ProbabilityMeasure ST3.LoopCollection)
    (f : ST3.Sphere ≃ₜ ST3.Sphere) : Prop :=
  ∃ P : Measure (WallSystem × WallSystem), IsProbabilityMeasure P ∧
    P.map (fun x => unmarked x.1) = (ν : Measure _) ∧
    P.map (fun x => unmarked x.2) = (ν.map (ST3.mapCollection f) : Measure _) ∧
    ∀ᵐ x ∂P, ValidSystem false x.1 ∧ ValidSystem false x.2 ∧
      ∃ (a b : ST3.Sphere) (h k : PlaneField) (j : ℤ),
        P801.RootExhaustion a x.1 ∧ P801.RootExhaustion b x.2 ∧
        RootedSphereHierarchy a h x.1 ∧ RootedSphereHierarchy b k x.2 ∧
        RootedComparison a b h k x.1 x.2 ((j : ℝ) * commonPeriod) ∧
        RootedComparison b a k h x.2 x.1 (-((j : ℝ) * commonPeriod)) ∧
        SeparatorComparison a b h k x.1 x.2 ((j : ℝ) * commonPeriod) ∧
        SeparatorComparison b a k h x.2 x.1 (-((j : ℝ) * commonPeriod)) ∧
        SmallCommonCells univ x.1 x.2

/-- Second user: invariance of the law under a transport, without a rerooting premise. -/
theorem law_eq_of_transport {ν : ProbabilityMeasure ST3.LoopCollection}
    {f : ST3.Sphere ≃ₜ ST3.Sphere} (hc : TransportPair ν f) :
    ν.map (ST3.mapCollection f) = ν := by
  obtain ⟨P, _, hleft, hright, hgood⟩ := hc
  have he : P.map (fun x => unmarked x.2) = P.map (fun x => unmarked x.1) := by
    apply Measure.map_congr
    filter_upwards [hgood] with x hx
    obtain ⟨hs, hk, a, b, h, k, j, ea, eb, hS, hT, hST, hTS, hA, hA', hsmall⟩ := hx
    exact (unmarked_eq_of_sameLoops hs hk
      (rerooting false a b h k x.1 x.2 j hs hk ea eb hS hT hST hTS hA hA' hsmall)).symm
  exact Subtype.ext (hright.symm.trans (he.trans hleft))

/-- An old transport pair with one root is a corrected one: affine maps need nothing new. -/
theorem separators_of_one_root {a : ST3.Sphere} {h k : PlaneField} {S T : WallSystem} {d : ℝ} :
    SeparatorComparison a a h k S T d ∧ SeparatorComparison a a k h T S (-d) :=
  ⟨separator_one_root a h k S T d, separator_one_root a k h T S (-d)⟩

/-- `P801.mobius_of_transport` without its rerooting premise. -/
theorem mobius_of_transport (hc : ∃ ν : ProbabilityMeasure ST3.LoopCollection,
    S43.IsWholePlaneNestedCLE4 ν ∧
    (∀ (a b : ℂ) (ha : a ≠ 0), TransportPair ν (P38.affineSphere a b ha)) ∧
    TransportPair ν IGBlueprint.Lib.SphereTopology.invertHomeo) : S43.WholePlaneMobius := by
  obtain ⟨ν, hν, haff, hinv⟩ := hc
  intro μ hμ a b c d had f hf
  let M : ST3.Mobius := ⟨a, b, c, d, had⟩
  rw [P38.fractional_homeomorph_unique M f hf,
    P38.s43_wholePlane_law_unique hμ hν]
  exact P38.law_mobius_invariant_of_generators ν
    (fun a b ha => law_eq_of_transport (haff a b ha)) (law_eq_of_transport hinv) M

end CriticalFK.P1120
