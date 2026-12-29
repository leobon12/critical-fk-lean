import CriticalFK.P475Obs
import CriticalFK.P475Cvr

/-! P475: **covers of the numeric tree with the past of the ancestors.** -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (branchPath cutReadout CriticalBranch CornerPath Node RecursiveInput cutIndex freshTreeUniforms)
open S44 (levelLaw critLaw)

/-- The branch at the jump address `a` in the numeric tree (`S44.jumpBranch`; the loops are not read). -/
def nX (c : ℝ) (a : List ℕ) (w : RecursiveInput) : CriticalBranch := S44.jumpBranch c (w, default) a

/-- The node exists. -/
def nF (c : ℝ) (a : List ℕ) : Set RecursiveInput := {w | (jnode c a w).isSome}

/-- The length paths of the strict ancestors. -/
def nW (c : ℝ) (a : List ℕ) (w : RecursiveInput) : Fin a.length → CornerPath := fun k => branchPath (nX c (a.take k.val) w)

theorem nX_some {c : ℝ} {a : List ℕ} {w : RecursiveInput} {v : Node} (h : jnode c a w = some v) : nX c a w = nbr c v w := by
  unfold nX S44.jumpBranch
  rw [show S44.jumpNode c (w, default) a = some v from h]; rfl

/-- **The cover.** -/
theorem ncover (I : Inp) {s : ℝ} (hs : 0 < s) (c : ℝ) (a : List ℕ) {B : Set (Fin a.length → CornerPath)} (mB : MeasurableSet B) :
    Cvr byNum (S05.K 2 s) c (nF c a ∩ nW c a ⁻¹' B) (nX c a) := by
  have hF := fin_K s
  have h0 : ∀ᵐ l ∂Measure.dirac s, 0 < l := (ae_dirac_iff measurableSet_Ioi).2 hs
  have st := fun v => stations I (num_choosy I.map) h0 (near_K hs) c v
  choose ι i0 S dE hc using st
  let T : Node → Set RecursiveInput := fun v => {w | jnode c a w = some v} ∩ nW c a ⁻¹' B
  have obs : ∀ v i, (S v i).Obs (T v) := fun v i => by
    by_cases hl : v.length = a.length
    · have h1 := ((S v i).obs_node I a v (List.prefix_refl v)).inter
        ((Stn.ObsF.pi fun k : Fin a.length => (S v i).obs_path I (i := k.val) (by rw [hl]; exact k.2)).pre mB)
      convert h1 using 1
      ext w
      refine and_congr_right fun hw => ?_
      have e : nW c a w = fun k : Fin a.length => branchPath (nbr c (v.take k.val) w) := funext fun k => by
        unfold nW; rw [nX_some ((jnode_take a v hw).2 k.val)]
      show nW c a w ∈ B ↔ (fun k : Fin a.length => branchPath (nbr c (v.take k.val) w)) ∈ B
      rw [e]
    · convert (S v i).obs_empty using 1
      exact eq_empty_of_forall_notMem fun w hw => hl (jnode_take a v hw.1).1
  choose A mA hA using obs
  let S' : ∀ p : Σ v, ι v, Stn byNum (S05.K 2 s) c p.1 := fun p => (S p.1 p.2).cut (mA p.1 p.2)
  have eE : ∀ p, (S' p).E = (S p.1 p.2).E ∩ (S p.1 p.2).X ⁻¹' A p.1 p.2 := fun p => rfl
  have hin : ∀ p : Σ v, ι v, ∀ᵐ w ∂Lw (S05.K 2 s) c, w ∈ (S' p).E → w ∈ T p.1 := fun p => by
    filter_upwards [(ae_restrict_iff' (S p.1 p.2).mE).1 (hA p.1 p.2)] with w hw h1
    exact (hw h1.1).2 h1.2
  refine ⟨Σ v, ι v, inferInstance, fun p => p.1, S', fun p q hpq => ?_, ?_, fun p => ?_⟩
  · show Lw (S05.K 2 s) c ((S' p).E ∩ (S' q).E) = 0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hin p, hin q] with w h1 h2 h3
    have e : p.1 = q.1 := Option.some.inj ((h1 h3.1).1.symm.trans (h2 h3.2).1)
    obtain ⟨v, i⟩ := p
    obtain ⟨v', i'⟩ := q
    obtain rfl : v = v' := e
    have hi : i ≠ i' := fun hi => hpq (by rw [hi])
    exact disjoint_left.1 (dE v hi) h3.1.1 h3.2.1
  · have h2 : ∀ᵐ w ∂Lw (S05.K 2 s) c, ∀ v i, w ∈ (S v i).E → (w ∈ T v ↔ (S v i).X w ∈ A v i) :=
      ae_all_iff.2 fun v => ae_all_iff.2 fun i => (ae_restrict_iff' (S v i).mE).1 (hA v i)
    filter_upwards [ae_all_iff.2 hin, ae_all_iff.2 hc, h2] with w h1 h3 h4
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.1
      obtain ⟨st, hst⟩ := jnode_some c a w v hv
      obtain ⟨i, hi⟩ := h3 v (by rw [hst]; rfl)
      exact mem_iUnion.2 ⟨⟨v, i⟩, hi, (h4 v i hi).1 ⟨hv, h.2⟩⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h
      have h5 := h1 p hp
      exact ⟨Option.isSome_iff_exists.2 ⟨p.1, h5.1⟩, h5.2⟩
  · filter_upwards [(S' p).state, ae_restrict_mem (S' p).mE, ae_restrict_of_ae (hin p)] with w h1 h2 h3
    rw [nX_some (h3 h2).1, nbr_some c h1]; rfl

/-- The length path at a covered node is measurable. -/
theorem Cvr.path {pk : Pick} {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {F : Set RecursiveInput} {X : RecursiveInput → CriticalBranch}
    (I : Inp) (h : Cvr pk μ c F X) : AEMeasurable (fun w => branchPath (X w)) ((Lw μ c).restrict F) := by
  obtain ⟨ι, _, v, S, dE, hF, hX⟩ := h
  rw [sum_cover (fun i => (S i).mE) dE hF, aemeasurable_sum_measure_iff]
  intro i
  obtain ⟨ρ', _, h1, h2⟩ := (S i).near
  have m := AEMeasurable.comp_quasiMeasurePreserving (path_ae I (mkd_marks (h2.ok h1))) ((S i).smpl_law I).quasiMeasurePreserving
  exact m.congr ((hX i).mono fun w hw => congrArg branchPath hw.symm)

end CriticalFK.P475
