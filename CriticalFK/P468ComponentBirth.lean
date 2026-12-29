import CriticalFK.P212Birth
import CriticalFK.P100Match

/-! A component of the full trace is recorded when it loses the target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open S05 hiding D
open P211 P212

theorem full_component_born {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P106.Gen g)
    (hlim : Tendsto (parentTrace d g) atTop (𝓝 d.2)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ D \ insert d.2 (range (parentTrace d g)))
    (hyC : d.2 ∉ closure (piece (insert d.2 (range (parentTrace d g))) z₀)) :
    ∃ s, Born d g (piece (insert d.2 (range (parentTrace d g))) z₀) s := by
  set F := insert d.2 (range (parentTrace d g)) with hFd
  set C := piece F z₀ with hC
  have hFc : IsClosed F :=
    ((hlim.mono_left (cocompact_le_atTop : cocompact ℝ≥0 ≤ atTop)).isCompact_insert_range_of_cocompact
      (P103.parentTrace_continuous d hg.tame)).isClosed
  have hCo : IsOpen C := (isOpen_ball.sdiff hFc).connectedComponentIn
  have hCs : C ⊆ D \ F := piece_sub _ _
  have hzC : z₀ ∈ C := mem_connectedComponentIn hz₀
  have hβF : ∀ t, parentTrace d g t ∈ F := fun t => mem_insert_of_mem _ ⟨t, rfl⟩
  have hprobe : rationalPoint (firstProbe C) ∈ C := by
    have hex := P112.exists_probe hCo ⟨z₀, hzC⟩
    rw [firstProbe, dite_eq_left hex]
    exact Nat.find_spec hex
  set n := rationalPoint (firstProbe C) with hn
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := C)).isOpen_compl _ hyC
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds d.2 hr))
  have hgone : n ∉ targetComponent d g s₀ := by
    intro hnT
    obtain ⟨e, he, hed⟩ := target_close hd hg.tame s₀ hr
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame s₀).1)
      hCo ⟨n, hnT, hprobe⟩ ⟨e, he, fun k => hb hed (subset_closure k)⟩
    have hwc := frontier_subset_closure hwf
    have hwF := frontier_piece hFc hwf (target_off hd hg.tame s₀ hw).1
    rcases hwF with rfl | ⟨u, rfl⟩
    · exact hyC hwc
    · rcases le_total u s₀ with hu | hu
      · exact (target_off hd hg.tame s₀ hw).2 ⟨u, ⟨zero_le, hu⟩, rfl⟩
      · exact hb (hs₀ u hu) hwc
  have hfin : birthTime d g n < ⊤ :=
    lt_of_le_of_lt (iInf_le_of_le ⟨s₀, hgone⟩ le_rfl) ENNReal.coe_lt_top
  set s := (birthTime d g n).toNNReal with hs
  have hnot := not_mem_birth hd hg.tame hfin
  have hnA : n ∈ D \ parentTrace d g '' Icc 0 s :=
    ⟨(hCs hprobe).1, by rintro ⟨t, -, ht⟩; exact (hCs hprobe).2 (ht ▸ hβF t)⟩
  have hB : IsComp (D \ parentTrace d g '' Icc 0 s) (bornRegion d g n) := ⟨n, hnA, rfl⟩
  have hnB : n ∈ bornRegion d g n := mem_connectedComponentIn hnA
  have hoff : ∀ t : ℝ≥0, C ⊆ D \ parentTrace d g '' Icc 0 t := fun t x hx =>
    ⟨(hCs hx).1, by rintro ⟨u, -, hu⟩; exact (hCs hx).2 (hu ▸ hβF u)⟩
  have hTd : Disjoint (bornRegion d g n) (targetComponent d g s) :=
    disjoint_left.2 fun x hx hx' =>
      hnot (P112.comp_eq hB (P112.target_spec hd hg.tame s).1 hx hx' ▸ hnB)
  have hBo := P112.comp_open (P104.trace_closed hg.tame s) hB
  have hreg : bornRegion d g n = C := by
    refine Subset.antisymm ?_ (P112.comp_max hB (piece_conn _ _) (hoff s) hprobe hnB)
    have h1 : bornRegion d g n ⊆ D \ F := by
      refine fun w hw => ⟨(P112.comp_sub hB hw).1, fun hwF => ?_⟩
      rcases hwF with e | ⟨t, rfl⟩
      · have h1 := mem_ball_zero_iff.1 (P112.comp_sub hB hw).1
        have h2 : ‖d.2‖ = 1 := hd.2.1
        rw [e] at h1
        linarith
      · rcases le_total t s with ht | ht
        · exact (P112.comp_sub hB hw).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
        · exact no_return hd hg ht hBo hTd hw
    rw [hC, piece, connectedComponentIn_eq (show n ∈ connectedComponentIn (D \ F) z₀ from hprobe)]
    exact (P112.comp_conn hB).subset_connectedComponentIn hnB h1
  refine ⟨s, hfin, rfl, hprobe, hreg, hreg ▸ hB, fun r hr => ?_, hreg ▸ hTd⟩
  exact target_grow hd hg.tame r (piece_conn _ _) (hoff r) ⟨n, hprobe, mem_before hr⟩

theorem born_cuts {d : MarkedD} {g : Geometry} {C : Set ℂ} {s : ℝ≥0}
    (B : Born d g C s) : P100.Cuts d g (rationalPoint (firstProbe C)) := by
  refine ⟨(P112.comp_sub B.comp B.probe).1, B.fin, B.region.symm ▸ B.probe, ?_⟩
  rw [B.region, B.time]
  intro he
  exact disjoint_left.1 B.after B.probe (he ▸ B.probe)

theorem cuts_full_component {d : MarkedD} {g : Geometry} {q : ℂ}
    (hd : P112.Marks d) (hg : P106.Gen g) (hq : P100.Cuts d g q) :
    bornRegion d g q = piece (insert d.2 (range (parentTrace d g))) q := by
  let s := (birthTime d g q).toNNReal
  have hdis : Disjoint (bornRegion d g q) (targetComponent d g s) := by
    exact disjoint_left.2 fun z hz hzt =>
      hq.2.2.2 (P112.comp_eq hq.comp (P112.target_spec hd hg.tame s).1 hz hzt)
  have hopen := P112.comp_open (P104.trace_closed hg.tame s) hq.comp
  have hsub : bornRegion d g q ⊆ D \ insert d.2 (range (parentTrace d g)) := by
    intro z hz
    refine ⟨hq.sub hz, ?_⟩
    rintro (rfl | ⟨t, rfl⟩)
    · have hlt := mem_ball_zero_iff.1 (hq.sub hz)
      rw [hd.2.1] at hlt
      exact (lt_irrefl _ hlt)
    · rcases le_total t s with ht | ht
      · exact (P112.comp_sub hq.comp hz).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
      · exact no_return hd hg ht hopen hdis hz
  have hqF := hsub hq.2.2.1
  refine Subset.antisymm
    ((P112.comp_conn hq.comp).subset_connectedComponentIn hq.2.2.1 hsub) ?_
  refine P112.comp_max hq.comp (piece_conn _ _) ?_ (mem_connectedComponentIn hqF) hq.2.2.1
  intro z hz
  have hh := piece_sub _ _ hz
  exact ⟨hh.1, fun ⟨t, _, ht⟩ => hh.2 (mem_insert_of_mem _ ⟨t, ht⟩)⟩

theorem born_raw {d : MarkedD} {g : Geometry} {C : Set ℂ} {s : ℝ≥0}
    (B : Born d g C s) (γ : ℝ) :
    rawCut γ d g (firstProbe C) = some (P100.recd γ d g (rationalPoint (firstProbe C))) := by
  exact P100.raw_iff.2 ⟨born_cuts B, by rw [B.region], rfl⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.full_component_born
#print axioms CriticalFK.P468.born_cuts
