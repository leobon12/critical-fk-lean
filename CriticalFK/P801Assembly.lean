import CriticalFK.P801RecoveryDefs
import CriticalFK.P801Roots

/-! Short, checked assembly of the probabilistic and deterministic
interfaces. No open analytic assertion is proved in this file. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

theorem rooted_of_spherical {h : PlaneField} {S : WallSystem}
    (hS : SphericalHierarchy h S) (a : ST3.Sphere) : RootedSphereHierarchy a h S :=
  ⟨hS.1, fun W hW s _ => hS.2 W hW s⟩

theorem rootedComparison_of_full {h k : PlaneField} {S T : WallSystem} {d : ℝ}
    (hc : CellComparison univ h k S T d) (a b : ST3.Sphere) :
    RootedComparison a b h k S T d := by
  refine ⟨?_, ?_, ?_⟩
  · intro W V s t hW hV _ _ hsub hne
    exact hc.star W V s t hW hV (subset_univ _) (subset_univ _) hsub hne
  · intro W V s t hW hV _ _ hgap
    exact hc.crosscut W V s t hW hV (subset_univ _) (subset_univ _) hgap
  · intro W V s t hW hV _ _ he
    exact hc.equal_height W V s t hW hV (subset_univ _) (subset_univ _) he

/-- With one root the comparison of separating cells is empty. -/
theorem separator_one_root (a : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) :
    SeparatorComparison a a h k S T d := fun _ _ _ _ _ _ h1 h2 => (h1 h2).elim

theorem sameLoops_of_certificate (ht : RerootingTopology) {p : Bool}
    {S T : WallSystem} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hc : GlobalPairSample S T) : P208.SameLoops S T := by
  obtain ⟨h, k, j, hs, hk, hst, hts, hsmall⟩ := hc
  obtain ⟨a, ea, eb⟩ := exists_common_exhaustion hS hT hsmall
  exact ht p a a h k S T j hS hT ea eb
    (rooted_of_spherical hs a) (rooted_of_spherical hk a)
    (rootedComparison_of_full hst a a) (rootedComparison_of_full hts a a)
    (separator_one_root a h k S T _) (separator_one_root a k h T S _) hsmall

theorem slots_singleton {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {L : ST3.NonconstantLoop} {n : ℕ} {W : S10.Wall}
    (hn : S n = some W) (hW : W.loop = L.val) :
    {j | ∃ V, S j = some V ∧ V.loop = L.val} = {n} := by
  ext j
  constructor
  · rintro ⟨V, hj, hV⟩
    exact hS.2.1 j n V W hj hn (hV.trans hW.symm)
  · intro hj
    have he : j = n := hj
    subst j
    exact ⟨W, hn, hW⟩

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

theorem law_eq_of_transport (ht : RerootingTopology)
    {ν : ProbabilityMeasure ST3.LoopCollection} {f : ST3.Sphere ≃ₜ ST3.Sphere}
    (hc : TransportPair ν f) : ν.map (ST3.mapCollection f) = ν := by
  obtain ⟨P, _, hleft, hright, hgood⟩ := hc
  have he : P.map (fun x => unmarked x.2) = P.map (fun x => unmarked x.1) := by
    apply Measure.map_congr
    filter_upwards [hgood] with x hx
    obtain ⟨hs, hk, a, b, h, k, j, ea, eb, hS, hT, hST, hTS, hA, hA', hsmall⟩ := hx
    exact (unmarked_eq_of_sameLoops hs hk
      (ht false a b h k x.1 x.2 j hs hk ea eb hS hT hST hTS hA hA' hsmall)).symm
  exact Subtype.ext (hright.symm.trans (he.trans hleft))

theorem mobius_of_transport (ht : RerootingTopology) (hc : GeneratorTransport) :
    S43.WholePlaneMobius := by
  obtain ⟨ν, hν, haff, hinv⟩ := hc
  intro μ hμ a b c d had f hf
  let M : ST3.Mobius := ⟨a, b, c, d, had⟩
  rw [P38.fractional_homeomorph_unique M f hf,
    P38.s43_wholePlane_law_unique hμ hν]
  exact P38.law_mobius_invariant_of_generators ν
    (fun a b ha => law_eq_of_transport ht (haff a b ha)) (law_eq_of_transport ht hinv) M

theorem determination_of_certificates (hb : S10.U6_1b) (hg : UniversalGibbs)
    (hc : ConditionalCoalescence) (ht : RerootingTopology) : S10.U6_1h := by
  apply (P208.U6_1h_iff_joint_sameLoops hb).2
  intro p
  letI : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  letI : IsProbabilityMeasure auxiliaryLaw := by
    letI : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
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
  exact sameLoops_of_certificate ht hleft hright hx

theorem local_of_realization (hh : S10.U6_1h) (hr : PairRealization)
    (ht : ArcPropagation) : S10.P6_1_local := by
  intro Ω mΩ P hP U J hJ
  apply ae_all_iff.2
  intro m
  apply ae_all_iff.2
  intro n
  apply ae_all_iff.2
  intro p
  by_cases hmn : m = n
  · subst n
    exact Filter.Eventually.of_forall fun ω => P208.sameSystem_local
      (P208.sameSystem_refl _) _
  have hm := ((P203.measurable_localField U).comp (hJ.1 m).1).prodMk
    ((hJ.1 m).1.prodMk (hJ.1 n).1)
  have hs := hr.1 U p
  unfold exteriorPairLaw at hs
  rw [← hJ.2 m n hmn] at hs
  have hsample := ae_of_ae_map hm.aemeasurable hs
  have hvm := (hh p).1.2.2
  have hvn := (hh p).1.2.2
  rw [← (hJ.1 m).2] at hvm
  rw [← (hJ.1 n).2] at hvn
  filter_upwards [hsample, ae_of_ae_map (hJ.1 m).1.aemeasurable hvm,
    ae_of_ae_map (hJ.1 n).1.aemeasurable hvn] with ω hs hvm hvn
  obtain ⟨h, k, hg, hk, halign, hd, hd', hc⟩ := hs
  exact ht p h k _ _ _ (P202.isOpen_onSphere U) hvm hvn hg hk halign hd hd' hc

theorem compatible_of_real_contact {J : AuxiliaryField} {S T : WallSystem}
    {h : PlaneField}
    (hc : ∀ W V, Occurs S W → Occurs T V → NoCrossing W V ∧
      ∀ s, TouchesFrom W V s → actualLevel h W = realSideMean h V s)
    (hl : ∀ W V, Occurs S W → Occurs T V →
      actualLevel (liftAtWall J V) W - V.datum Side.left =
        actualLevel h W - realSideMean h V Side.left) : CompatibleSystem J S T := by
  intro W V hW hV
  refine ⟨(hc W V hW hV).1, ?_⟩
  intro s hs
  have he := (hc W V hW hV).2 s hs
  have hd := hl W V hW hV
  unfold realSideMean Wall.datum sideHeight at *
  linarith

theorem geometry_of_realization (hh : S10.U6_1h) (hr : PairRealization)
    (ht : ContactTopology) : S10.P6_1_geometry := by
  have hv : ∀ᵐ J ∂auxiliaryLaw, ∀ p, ValidSystem p (walls p J) :=
    ae_all_iff.2 fun p => (hh p).1.2.2
  filter_upwards [hr.2, hv] with J hj hv
  obtain ⟨h, _, hS, hT, hST, hTS, hleft, hright⟩ := hj
  obtain ⟨hc, hc'⟩ := ht h _ _ (hv false) (hv true) hS hT hST hTS
  exact ⟨compatible_of_real_contact hc hleft,
    compatible_of_real_contact hc' hright, hv⟩

end CriticalFK.P801
