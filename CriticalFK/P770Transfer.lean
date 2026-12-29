import CriticalFK.P463Readout
import CriticalFK.P463Chord
import CriticalFK.P104Limit
import CriticalFK.P104Meas
import CriticalFK.P156Readout
import CriticalFK.P231Tests
import CriticalFK.S44StatementsNest
import CriticalFK.P469ConditionalPath

/-! Two facts about the sample space. A marked law passes from the field samples to
`cutLaw`, and the critical map exists as soon as the length path has a positive lifetime. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P770
open S07 S44

/-- The converse of `P470.full_map`. -/
theorem full_unmap {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω}
    {f : Ω → Y} {X : Y → CriticalBranch} (hf : AEMeasurable f μ)
    (hX : AEMeasurable X (μ.map f)) (h : FullMarkedLaw μ fun ω => X (f ω)) :
    FullMarkedLaw (μ.map f) X := by
  intro n pick hp hi F hF hFi hF1 A hA hj
  have hb : AEMeasurable (fun y => branchPath (X y)) (μ.map f) :=
    measurable_branchPath.comp_aemeasurable hX
  have hq : ∀ i, Measurable fun v => pick v i := fun i => measurable_pi_iff.1 hp i
  have hN : NullMeasurableSet ((fun y => branchPath (X y)) ⁻¹' A) (μ.map f) := hb.nullMeasurable hA
  have hE : AEMeasurable (fun y => (X y).exploration) (μ.map f) :=
    P231.measurable_explore.comp_aemeasurable hX
  have m1 : AEMeasurable (fun y => ∏ i, branchJumpPayload (X y) (pick (branchPath (X y)) i) (F i))
      (μ.map f) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have m3 : Measurable fun e : S05.E => ((e.lifetime, e.lengths) : CornerPath) :=
      P231.measurable_parts.snd.snd.fst.prodMk P231.measurable_parts.snd.fst
    have m4 : Measurable fun e : S05.E =>
        ((pick (e.lifetime, e.lengths) i).1, toBool (pick (e.lifetime, e.lengths) i).2) :=
      ((hq i).comp m3).fst.prodMk ((measurable_from_top (f := toBool)).comp ((hq i).comp m3).snd)
    exact (P104.measurable_payload m4 (hF i)).comp_aemeasurable hE
  have m2 : AEMeasurable (fun y => ∏ i, branchJumpKernel (X y) (pick (branchPath (X y)) i) (F i))
      (μ.map f) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have h1 : Measurable fun s : ℝ => ∫⁻ d, F i d ∂S05.K 2 s :=
      (Measure.measurable_lintegral (hF i)).comp (P101.measurable_K (Or.inr rfl))
    have h2 : Measurable fun v : CornerPath => |sideJump v (pick v i).2 (pick v i).1| := by
      have h3 : ∀ a, Measurable fun v : CornerPath => sideJump v a (pick v i).1 := fun a =>
        (P156.measurable_sideJump a).comp (measurable_id.prodMk (hq i).fst)
      have h4 : (fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1) =
          fun v => if (pick v i).2 = .left then sideJump v .left (pick v i).1
            else sideJump v .right (pick v i).1 := by
        funext v
        rcases h5 : (pick v i).2 with _ | _ <;> simp
      have h6 : Measurable fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1 := by
        rw [h4]
        exact Measurable.ite ((hq i).snd (measurableSet_singleton _)) (h3 _) (h3 _)
      exact h6.abs
    exact (h1.comp h2).comp_aemeasurable hb
  rw [(P104.setLIntegral_map_ae hf hN m1).2, (P104.setLIntegral_map_ae hf hN m2).2]
  exact h n pick hp hi F hF hFi hF1 A hA hj

theorem elim_clP (o : Option (S05.PinchDisk S05.D)) (F : S05.D → ℝ≥0∞) :
    (match o.map P463.clP with | none => 0 | some c => F c.disk) =
      match o with | none => 0 | some c => F c.disk := by
  cases o <;> rfl

/-- Clipping the charts does not change the disk at a time and side. -/
theorem payload_clB (b : CriticalBranch) (j : ℝ≥0 × S07.Side) (F : S05.D → ℝ≥0∞) :
    branchJumpPayload (P463.clB b) j F = branchJumpPayload b j F := by
  have hp : ∀ n, (∃ c, (P463.clE b.exploration).offspring n = some c ∧ c.time = j.1 ∧
      c.side = toBool j.2) ↔
      ∃ c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2 := by
    intro n
    change (∃ c, (b.exploration.offspring n).map P463.clP = some c ∧ _) ↔ _
    cases b.exploration.offspring n with
    | none => simp
    | some x => simp [P463.clP]
  have hc : S05.cutAt (P463.clE b.exploration) j.1 (toBool j.2) =
      (S05.cutAt b.exploration j.1 (toBool j.2)).map P463.clP := by
    unfold S05.cutAt
    by_cases h : ∃ n c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2
    · have h' : ∃ n c, (P463.clE b.exploration).offspring n = some c ∧ c.time = j.1 ∧
          c.side = toBool j.2 := h.imp fun n hn => (hp n).2 hn
      rw [dite_eq_left h, dite_eq_left h', show Nat.find h' = Nat.find h from
        Nat.find_congr' fun {n} => hp n]
      rfl
    · rw [dite_eq_right h, dite_eq_right fun h' => h (h'.imp fun n hn => (hp n).1 hn)]
      rfl
  change (match S05.cutAt (P463.clE b.exploration) j.1 (toBool j.2) with
    | none => 0 | some c => F c.disk) = _
  rw [hc]
  exact elim_clP _ F

theorem full_clip {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch} :
    FullMarkedLaw μ (fun ω => P463.clB (X ω)) ↔ FullMarkedLaw μ X := by
  have h1 : ∀ b : CriticalBranch, branchPath (P463.clB b) = branchPath b := fun _ => rfl
  have h2 : ∀ (b : CriticalBranch) j F, branchJumpKernel (P463.clB b) j F = branchJumpKernel b j F :=
    fun _ _ _ => rfl
  unfold FullMarkedLaw
  simp only [payload_clB, h1, h2]

/-! ### The critical map exists -/

theorem empty_time (d : S05.MarkedD) {n : ℕ} {c : S05.PinchDisk S05.D}
    (h : S05.rawCut 2 d S05.emptyGeometry n = some c) : c.time = 0 := by
  have hT : ∀ s t : ℝ≥0, S05.targetComponent d S05.emptyGeometry s =
      S05.targetComponent d S05.emptyGeometry t := by
    have hC : ∀ s : ℝ≥0, S05.complementAt d S05.emptyGeometry s =
        IGBlueprint.D \ {value (S05.parentChart d (pt 0))} := by
      intro s
      unfold S05.complementAt
      congr 1
      have hne : (Icc (0 : ℝ≥0) s).Nonempty := ⟨0, le_rfl, bot_le⟩
      change (fun _ : ℝ≥0 => value (S05.parentChart d (pt 0))) '' Icc 0 s = _
      exact hne.image_const _
    intro s t
    have : S05.IsTargetComponent d S05.emptyGeometry s =
        S05.IsTargetComponent d S05.emptyGeometry t := by
      funext U; unfold S05.IsTargetComponent; rw [hC s, hC t]
    unfold S05.targetComponent
    simp only [this]
  unfold S05.rawCut at h
  dsimp only at h
  by_cases hlt : S05.birthTime d S05.emptyGeometry (S05.rationalPoint n) < ⊤
  swap
  · rw [ite_eq_right fun hc => hlt hc.2.1] at h
    exact absurd h (by simp)
  have h0 : S05.birthTime d S05.emptyGeometry (S05.rationalPoint n) = 0 := by
    unfold S05.birthTime at hlt ⊢
    obtain ⟨⟨s, hs⟩, -⟩ := iInf_lt_iff.1 hlt
    exact le_antisymm (iInf_le_of_le ⟨0, hT 0 s ▸ hs⟩ (by simp)) bot_le
  split at h
  · have ht := congrArg S05.PinchDisk.time (Option.some.inj h)
    change (S05.birthTime d S05.emptyGeometry (S05.rationalPoint n)).toNNReal = c.time at ht
    rw [← ht, h0]; rfl
  · exact absurd h (by simp)

theorem empty_duration (d : S05.MarkedD) : S05.duration 2 d S05.emptyGeometry = 0 := by
  have h : ∀ s, S05.quantumClock 2 d S05.emptyGeometry s = 0 := by
    intro s
    have hc : ∀ ε, S05.positiveCount (S05.rawCut 2 d S05.emptyGeometry) 0 s ε = 0 := by
      intro ε
      unfold S05.positiveCount
      have he : {n | ∃ e, S05.rawCut 2 d S05.emptyGeometry n = some e ∧ e.positive = true ∧
          S05.InWindow 0 s ε (2 * ε) e} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun n hn => ?_
        obtain ⟨e, he, -, hw⟩ := hn
        exact hw.1.1.ne' (empty_time d he)
      rw [he]; simp
    unfold S05.quantumClock S05.recoveredClock
    simp only [hc, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  simp [S05.duration, h]

theorem critMap_of_path (h : Q15_path) : CritMap_exists := by
  by_contra H
  have hcrit : ∀ x, S44.crit x = S05.emptyGeometry := fun x => by
    unfold S44.crit; rw [dite_eq_right (show ¬ ∃ G, IsCritMap G from H)]
  have hu := (h 1 one_pos).and (ae_restrict_mem measurableSet_Ioo)
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot]; intro h0
    have := congrArg (fun m : Measure ℝ => m univ) h0
    simp at this
  obtain ⟨u, ⟨-, hp⟩, hu⟩ := hu.exists
  have hz : ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
    ⟨by simpa using hu.1, by simpa using hu.2⟩
  obtain ⟨hm, he⟩ := P463.transport_law hz 0
  rw [← he] at hp
  have := P469.signedInput_probability hz 0
  obtain ⟨w, hw, hg⟩ := ((ae_of_ae_map hm hp).and (P469.ae_input_marks hz 0)).exists
  have h0 : 0 < S05.duration 2 w.1 (S44.signedSample 0 w).2 := hw.1.1
  have hs : (S44.signedSample 0 w).2 = S05.emptyGeometry :=
    (geometry_eq 0 _ _ w.2 hg).trans (hcrit _)
  rw [hs, empty_duration] at h0
  exact lt_irrefl _ h0

end CriticalFK.P770

#print axioms CriticalFK.P770.critMap_of_path
