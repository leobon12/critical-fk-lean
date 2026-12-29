import CriticalFK.P1104Geometry
import CriticalFK.P615Good
import CriticalFK.P611Split
import CriticalFK.P611Nodes
import CriticalFK.P468ChartMatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P1104
open S49 ST3 S44

/-- The occupied cut lists have simple Jordan pocket charts. -/
def CutsGood (x : Duo) : Prop := ∀ s σ v, bead s x σ = some v →
  let d := nodeLists s σ.length v
  let a := (v.duo.1, nodeLine s σ.length v.duo.2)
  S41.IsCut 2 (S41.Cut.raw a) d ∧ S41.Weldable2 (S41.Cut.weld a d)

theorem cuts_good_ae (c1 : S41.C1) (c2 : S41.C2) :
    ∀ᵐ x ∂duoLaw, CutsGood x := by
  have hlines := P615.lines_ok (𝒞 := Set.univ)
    (fun _ _ _ _ => Filter.Eventually.of_forall fun _ => mem_univ _) c1 c2
  have hroot := ae_all_iff.2 (P467.root_ok c1)
  filter_upwards [hlines, hroot] with x hx hr s σ v hv
  obtain ⟨hN, hL⟩ := hx s σ v hv
  have hT : ∀ t, S41.Cut.side 2 t (v.duo.1, nodeLine s σ.length v.duo.2) ∈
      P467.T0 (if σ.length = 0 then t.opp else s.opp) := by
    intro t
    by_cases h0 : σ.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      simp only [bead, Option.some.injEq] at hv
      subst v
      simpa only [List.length_nil, ite_true, P467.node_zero] using (hr t).side t
    · simpa only [if_neg h0] using hN.side t
  have hcut : S41.IsCut 2 (S41.Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2))
      (nodeLists s σ.length v) :=
    fun t => (P467.cutList_row (s := t) (x := v.duo) hN.gc (hT t)).1
  exact ⟨hcut, hL.1 _ hcut⟩

theorem bead_inj {x : Duo} (hg : CutsGood x) (s : Side) (σ : List ℕ)
    {v : Node} (hv : bead s x σ = some v) : InjOn v.chart (closure half) := by
  induction σ generalizing v with
  | nil =>
    simp only [bead, Option.some.injEq] at hv
    subst v
    exact injOn_id _
  | cons k σ ih =>
    rw [S49.bead_cons] at hv
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    have hn : P611.IsNext s σ.length u (if σ.length = 0 then s else s.opp) k v := by
      simpa only [List.length_eq_zero_iff] using P611.isNext_map huv
    obtain ⟨hcut, hweld⟩ := hg s σ u hu
    have hp := P611.piece_of (x := S41.Cut.weld (u.duo.1, nodeLine s σ.length u.duo.2)
      (nodeLists s σ.length u)) hcut hn.1
    rw [hn.2.2]
    exact (ih hu).comp (P611.piece_inj hweld hp) (P468.piece_closure hp)

/-- Two components cannot have an interior point of one in the closure
of the other unless the components coincide. -/
theorem component_closure_eq {A U V : Set Sph} (hA : IsOpen A)
    (hU : IsComp A U) (hV : IsComp A V) {z : Sph}
    (hzU : z ∈ closure U) (hzV : z ∈ V) : U = V := by
  by_contra hne
  have hVo : IsOpen V := by
    obtain ⟨v, -, rfl⟩ := hV
    exact hA.connectedComponentIn
  have hd : Disjoint U V := disjoint_left.2 fun w hw hw' =>
    hne (MoT.S12E2.comp_eq hU hV hw hw')
  exact disjoint_left.1 (hd.closure_left hVo) hzU hzV

/-- One geometric restriction of an occurrence. The mark is expressed
in the global disk chart, so no interior transport is required. -/
theorem restrict_piece {x : Weld} {d : Side → CutData}
    (hx : S41.Weldable2 x) (hd : S41.IsCut 2 x.raw d)
    {Γ : LoopCollection} {Δ : Side → ℕ → LoopCollection}
    (hS : SplitLoops Γ d Δ) {F : SphereMap}
    (hc : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    (hm : MapsTo F (closure half) (closure disc))
    {t : Side} {k : ℕ} (hk : ((d t).out k).isSome)
    {z : Sph} (hz : z ∈ ((d t).piece k).U) (hzero : F z = pt 0)
    {L : Loop} (hL : L.IsSimple) (h0 : S08.surroundsZero L)
    (i : Occurrence Γ) (he : L.trace = F '' (occurrenceLoop i).trace) :
    ∃ j : Occurrence (Δ t k),
      L.trace = (F ∘ ((d t).piece k).F) '' (occurrenceLoop j).trace := by
  obtain ⟨q, ⟨hq, htrace⟩, -⟩ := hS.2 i
  have hp := P611.piece_of hd hq
  obtain ⟨a, b, hchart⟩ := MoT.S12E2.piece_chart hp
  have hcl := MoT.S12E2.chart_closure hchart
  have hmc := P468.piece_closure hp
  have hsub : L.trace ⊆ (F ∘ ((d q.1).piece q.2).F) '' closure half := by
    rw [image_comp, hcl, he]
    exact image_mono htrace
  have hmark := marked_in_chart (hc.comp (P468.piece_cont hp) hmc)
    (hi.comp (P611.piece_inj hx hp) hmc) (hm.comp hmc) hL h0 hsub
  obtain ⟨w, hw, hwz⟩ := hmark
  have hpk := P611.piece_of hd hk
  have hzh : z ∈ closure half := subset_closure (MoT.S12E2.piece_sub hpk hz).1
  have hez : ((d q.1).piece q.2).F w = z := hi (hmc hw) hzh (hwz.trans hzero.symm)
  have hzq : z ∈ closure ((d q.1).piece q.2).U :=
    hcl ▸ ⟨w, hw, hez⟩
  have hU : ((d q.1).piece q.2).U = ((d t).piece k).U :=
    component_closure_eq ((OnePoint.isOpenMap_coe _ hWin.isOpen).sdiff (Lib.N19_2.isCompact_trace x.c).isClosed)
      (MoT.S12E2.piece_comp hp) (MoT.S12E2.piece_comp hpk) hzq hz
  obtain ⟨e, he'⟩ := hS.1 t k hk
  let j := e.symm ⟨i, hU ▸ htrace⟩
  have hj := (he' j).2.2
  have hei : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
  rw [hei] at hj
  exact ⟨j, by rw [image_comp, ← hj, ← he]⟩

end CriticalFK.P1104
#print axioms CriticalFK.P1104.restrict_piece
#print axioms CriticalFK.P1104.cuts_good_ae
