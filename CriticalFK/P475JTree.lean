import CriticalFK.P475Cvr
import CriticalFK.P475Kids
import CriticalFK.P475Read

/-! P475: **the jump tree**: at every node the branch is like a critical cut of random size; first clause of `S44.JumpNodes`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular CornerPath Node RecursiveInput LaunchState freshTreeUniforms)
open S44 (levelLaw critLaw)

/-- The branch at the node `a` of the jump tree. -/
def jX (c : ℝ) (a : Node) (w : RecursiveInput) : CriticalBranch :=
  match nd S11.jumpChild c w a with
  | some st => st.branch
  | none => S07.emptyBranch S05.D (S07.parentComponent (S07.geometricMarks 0 0))

/-- The node exists. -/
def jF (c : ℝ) (a : Node) : Set RecursiveInput := {w | (nd S11.jumpChild c w a).isSome}

theorem jX_some {c : ℝ} {a : Node} {w : RecursiveInput} {st : LaunchState} (h : nd S11.jumpChild c w a = some st) : jX c a w = st.branch := by
  unfold jX; rw [h]

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

/-- The stations cover the node. -/
theorem jcover (I : Inp) (hρ : ∀ᵐ l ∂ρ, 0 < l) (c : ℝ) (a : Node) : Cvr S11.jumpChild (ρ.bind (S05.K 2)) c (jF c a) (jX c a) := by
  obtain ⟨ι, i0, S, dE, h2⟩ := stations I (jump_choosy I.map) hρ (near_mix hρ) c a
  refine ⟨ι, i0, fun _ => a, S, fun i j h => (dE h).aedisjoint, ?_, fun i => (S i).state.mono fun w hw => (jX_some hw).trans rfl⟩
  have h3 : ∀ i, ∀ᵐ w ∂Lw (ρ.bind (S05.K 2)) c, w ∈ (S i).E → w ∈ jF c a := fun i =>
    (ae_restrict_iff' (S i).mE).1 ((S i).state.mono fun w hw => by show (nd S11.jumpChild c w a).isSome = true; rw [hw]; rfl)
  filter_upwards [h2, ae_all_iff.2 h3] with w b1 b2
  refine propext ⟨fun h => mem_iUnion.2 (b1 h), fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact b2 i hi

/-- **The branches of the jump tree.** -/
theorem jtree (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (c : ℝ) (a : Node) :
    ∃ (ρ' : Measure ℝ) (_ : IsFiniteMeasure ρ'), (∀ᵐ l ∂ρ', 0 < l) ∧ Nd ρ' ((Lw (ρ.bind (S05.K 2)) c).restrict (jF c a)) (jX c a) := by
  induction a using List.reverseRecOn with
  | nil =>
    refine ⟨ρ, inferInstance, hρ, (jcover I hρ c []).nd I hc hL ?_⟩
    have e : jF c [] = univ := eq_univ_of_forall fun w => rfl
    have e2 : (fun w => (jX c [] w).parent.disk) = (Prod.fst : RecursiveInput → S05.D) := rfl
    have e3 : (Lw (ρ.bind (S05.K 2)) c).map Prod.fst = ρ.bind (S05.K 2) := by
      have := level_prob c
      exact (measurePreserving_fst (μ := ρ.bind (S05.K 2)) (ν := (levelLaw c).prod freshTreeUniforms)).map_eq
    rw [e, Measure.restrict_univ, e2, e3]
    exact sim_mix hρ
  | append_singleton a k ih =>
    obtain ⟨ρ1, _, h1, hN⟩ := ih
    have C := jcover I hρ c (a ++ [k])
    have hsub : jF c (a ++ [k]) ⊆ jF c a := fun w hw => by
      have hw' : (nd S11.jumpChild c w (a ++ [k])).isSome = true := hw
      rw [nd_snoc] at hw'
      show (nd S11.jumpChild c w a).isSome = true
      cases hv : nd S11.jumpChild c w a with
      | none => rw [hv] at hw'; exact hw'
      | some st => rfl
    have hR : ((Lw (ρ.bind (S05.K 2)) c).restrict (jF c a)).restrict (jF c (a ++ [k])) = (Lw (ρ.bind (S05.K 2)) c).restrict (jF c (a ++ [k])) :=
      Measure.restrict_restrict_of_subset hsub
    have hin : ∀ᵐ w ∂(Lw (ρ.bind (S05.K 2)) c).restrict (jF c a), w ∈ jF c a := ae_restrict_mem₀ (jcover I hρ c a).null
    have st := hN.step (X' := jX c (a ++ [k])) (hN.full I hc hL h1) (hN.path I h1) k MeasurableSet.univ (F' := jF c (a ++ [k])) ?_ ?_ (by
      rw [hR]; exact C.disk)
    · rw [hR] at st
      exact ⟨_, inferInstance, st.2, C.nd I hc hL st.1⟩
    · filter_upwards [hin] with w hw
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hw
      rw [jX_some hs]
      show (nd S11.jumpChild c w (a ++ [k])).isSome = true ↔ _
      rw [nd_snoc, hs, Option.bind_some, Option.isSome_map]
      exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    · filter_upwards [hin] with w hw _ ch hch
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hw
      rw [jX_some hs] at hch
      have h3 : nd S11.jumpChild c w (a ++ [k]) = some (S44.childLaunch s ch (w.2.2 (a ++ [k]))) := by
        rw [nd_snoc, hs, Option.bind_some, hch]; rfl
      rw [jX_some h3]; rfl

/-- **`S44.R_jumpNodes`**, from the two equations for the texts of the definitions. -/
theorem jumpNodes_two (lengthReadout_two : LengthReadoutTwo) (outside : P463.Outside) (I : Inp) (hc : S44.Q17_clock) : S44.R_jumpNodes := by
  intro ρ hρ c
  have := hρ.1
  refine ⟨fun a => ?_, jumpNodes_fields I hρ c⟩
  obtain ⟨ρ', _, h1, hN⟩ := jtree I hc lengthReadout_two hρ.2 c a
  let g : (S05.D × Fld dWin) × (Node → ℝ) ≃ᵐ S05.D × (Fld dWin × (Node → ℝ)) := MeasurableEquiv.prodAssoc
  have hg : MeasurePreserving g (S44.treeMix ρ c) (Lw (ρ.bind (S05.K 2)) c) := by
    have := level_prob c
    exact measurePreserving_prodAssoc (ρ.bind (S05.K 2)) (levelLaw c) freshTreeUniforms
  have eN : ∀ w, S44.nodeAt c a w = nd S11.jumpChild c (g w) a := fun w => jump_nd c w a
  have eX : S44.nodeBranch c a = fun w => jX c a (g w) := by
    funext w
    unfold S44.nodeBranch jX
    rw [eN]
    cases nd S11.jumpChild c (g w) a <;> rfl
  have eF : {w | (S44.nodeAt c a w).isSome} = g ⁻¹' jF c a := by
    ext w
    show (S44.nodeAt c a w).isSome = true ↔ (nd S11.jumpChild c (g w) a).isSome = true
    rw [eN]
  have hr : MeasurePreserving g ((S44.treeMix ρ c).restrict (g ⁻¹' jF c a)) ((Lw (ρ.bind (S05.K 2)) c).restrict (jF c a)) :=
    hg.restrict_preimage_emb g.measurableEmbedding _
  have hP := hN.pull hr
  show AEMeasurable (S44.nodeBranch c a) ((S44.treeMix ρ c).restrict {w | (S44.nodeAt c a w).isSome}) ∧ _ ∧
    S07.FullMarkedLaw ((S44.treeMix ρ c).restrict {w | (S44.nodeAt c a w).isSome}) _ ∧
    S07.MarkedPastLaw ((S44.treeMix ρ c).restrict {w | (S44.nodeAt c a w).isSome}) _
  rw [eF, eX]
  exact ⟨hP.aem outside I h1, hP.reg, hP.full I hc lengthReadout_two h1, hP.past I hc lengthReadout_two h1⟩

end CriticalFK.P475
