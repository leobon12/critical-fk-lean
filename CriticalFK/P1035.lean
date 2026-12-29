import CriticalFK.P988Plan
import CriticalFK.P609Main
import CriticalFK.P468ChartMatch
import CriticalFK.P467Ker
import CriticalFK.P467Nest
import CriticalFK.P611Loop

/-! P1035: the loops in the canonical disks of S44 (`P988.Gap2`): the loops in a disk of the tree are read in the chart of the node,
then the dilation from this chart to the canonical chart is the median radius `P988.nodeScale`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1035
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)
open P609 P25 P25.Tr P988
open CriticalFK.S44 (Duo Node bead cell duoLaw)
open CriticalFK.S49 (LoopsBy withEdge)
open P467 (dl dp md G0 md_pos md_dl dl_G0)

theorem dil_cl {a : ℝ} (ha : 0 < a) : dilation a '' closure half = closure half := by
  rw [← image_cl (gd_dil ha).cont subset_closure, dilation_half ha]

/-- A loop whose image under the dilation is in the closed half-plane is itself there. -/
theorem dil_sub {a : ℝ} (ha : 0 < a) {A : Set Sph} (h : dilation a '' A ⊆ closure half) : A ⊆ closure half := by
  intro z hz
  obtain ⟨w, hw, e⟩ := (dil_cl ha).symm ▸ h (mem_image_of_mem _ hz)
  exact dil_inj ha e ▸ hw

/-- A reading in a chart, followed by a dilation. -/
theorem seen_dil {f : SphereMap} {a : ℝ} (ha : 0 < a) {U : Set Sph} {Γ Δ Θ : LoopCollection}
    (h1 : LoopsBy f (closure half) U Γ Δ) (h2 : LoopsBy (dilation a) univ univ Δ Θ) :
    LoopsBy (f ∘ dilation a) (closure half) U Γ Θ := by
  obtain ⟨b, hb⟩ := h1
  obtain ⟨d, hd⟩ := h2
  refine ⟨(d.trans (Equiv.subtypeUnivEquiv fun i => subset_univ _)).trans b, fun i => ⟨(hd i).1, ?_, ?_⟩⟩
  · exact dil_sub ha ((hd i).2.2 ▸ (hb (d i).1).2.1)
  · show (occurrenceLoop (b (d i).1).1).trace = _
    rw [(hb (d i).1).2.2, (hd i).2.2, image_comp]

theorem dp_shift {a : ℝ} (ha : 0 < a) (c : ℝ) (ψ : HField) : dp a (shift ψ c) = shift (dp a ψ) c :=
  P467.dp_aff ha true c ψ

/-- The loops in a disk are read after a dilation. -/
theorem Lc_dil {s : Side} {e : Bool} {a : ℝ} (ha : 0 < a) {u : HField}
    (h : L (shift u (-cv s e)) = big a (L (dp a (shift u (-cv s e))))) :
    LoopsBy (dilation a) univ univ (Lc s e u) (Lc s e (dp a u)) := by
  have h1 : LoopsBy (dilation a) univ univ (L (shift u (-cv s e))) (L (shift (dp a u) (-cv s e))) := by
    rw [h, dp_shift ha]
    exact big_loops ha (L_sm _)
  unfold Lc
  cases e
  · exact h1
  · exact P611.withEdge_dil ha h1

/-- The dilation to a chart with median radius 1 is the scale of the node. -/
theorem scale_eq {ν : Nd} {ω : Om} {φ h : HField} {a : ℝ} (ha : 0 < a)
    (he : h = dl a (P468.nodeQuantum Tr0 ν ω φ)) (hg : h ∈ G0) (h1 : md h = 1) : nodeScale ν φ ω = a := by
  subst he
  have hg' := (dl_G0 ha).1 hg
  rw [md_dl hg' ha] at h1
  have e : md (P468.nodeQuantum Tr0 ν ω φ) = a := by
    rw [inv_mul_eq_div, div_eq_one_iff_eq ha.ne'] at h1; exact h1
  unfold nodeScale
  rw [e, Real.exp_log ha]

theorem match_of {f g : SphereMap} {a : ℝ} (h : EqOn f (g ∘ dilation a) (closure half)) : P468.ChartMatch f g a := by
  have e : MoT.S16RB.mul (a : ℂ) = dilation a := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  unfold P468.ChartMatch
  rw [e]; exact h

theorem conf_gd {f : SphereMap} (h : Gd f) : Conf (localCoord f) hWin hWin := ⟨h.diff, h.injOn, fun _ hz => (h.coe hz).1⟩

theorem Gap2_of : CriticalFK.P988.Gap2 := by
  intro c2 hD hC hn
  obtain ⟨N, hN⟩ := exists_ker (show Kn.Vk .root from trivial) one_pos'
  have := hN.mar
  have := (ok1 (show Kn.Vk .root from trivial)).prob
  apply to_duo hN
  have hT : ∀ᵐ z ∂S41.D2.prod (Tr0.P ⊗ₘ N), P467.TreeOK (z.1, z.2.2) := by
    have h := P467.tree_ok P467.c1_holds c2
    rw [← duo_map hN] at h
    exact ae_of_ae_map (measurable_fst.prodMk measurable_snd.snd).aemeasurable h
  filter_upwards [hT, hD N hN, hn N hN, Measure.quasiMeasurePreserving_snd.ae (hC N hN)] with z hT hD hn hC
  intro s σ v hv
  obtain ⟨ν, hd, hω, a, ha, he⟩ := hn.2.1 s σ v hv
  have hG : Gd (Tr0.ch ν z.2.1) := (ok1 (show Kn.Vk .root from trivial)).gd ν z.2.1
  have hm := match_of he
  obtain ⟨-, u, k, hu, -⟩ := P468.cell_entry hv
  have hok : P467.NodeOK s σ.length u.duo := by
    have h1 := P467.bead_mb hT s σ
    rw [hu] at h1
    exact hT s σ (P467.nd u) h1.symm
  have e1 : v.duo.1 = dl a (P468.nodeQuantum Tr0 ν z.2.1 z.1) :=
    (P468.cell_charted hv).field.trans (hm.quantum (conf_gd hG) ha z.1)
  have e2 : v.duo.2 = dp a (pr (Tr0.ch ν z.2.1) z.2.2) :=
    (P468.cell_auxCharted hv).trans (hm.aux (conf_gd hG) ha z.2.2)
  have hs := scale_eq ha e1 (cell_G0 hu hok hv) (cell_one hv)
  have h3 := hD s _ ν hd hω
  rw [hs] at h3
  have h4 := seen_dil ha (hC s _ ν hd hω) (Lc_dil ha h3)
  show LoopsBy v.chart (closure half) (closure (v.chart '' half)) (L z.2.2) (Lc s _ v.duo.2)
  rw [e2, sameChart_image ⟨hω, a, ha, he⟩]
  exact P612.loopsBy_congr he.symm h4

end CriticalFK.P1035

#print axioms CriticalFK.P1035.Gap2_of
