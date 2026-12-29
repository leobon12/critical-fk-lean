import CriticalFK.P468LoopGeometry
import CriticalFK.P468LoopBirth
import CriticalFK.S44Bridge

/-! Loop tours and positive births in parent disk coordinates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open S44
open S05 hiding D

theorem parent_tour {d : MarkedD} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hg : IsTour ψ g) (hdis : DisjointRings ψ)
    {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b))
    (hn : Met ψ n) (hh : Tours ψ g n a b) :
    IsLoopTour (parentTrace d g) a b ∧
      Disjoint (parentTrace d g '' Ioo a b) (parentTrace d g '' Icc 0 a) ∧
      parentTrace d g '' Icc a b = P114.Ma d '' ring ψ n := by
  have he : parentTrace d g = P114.Ma d ∘ g.full :=
    funext (P114.ma_trace hd hg.full)
  rw [he]
  refine ⟨⟨hh.lt, congrArg (P114.Ma d) hh.closed, ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    exact hh.once hu hv (P114.ma_inj hd (hg.full.2 u) (hg.full.2 v) huv)
  · apply disjoint_left.2
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    exact disjoint_left.1 (tour_past_disjoint hg hdis hj hn hh) ⟨u, hu, rfl⟩
      ⟨v, hv, P114.ma_inj hd (hg.full.2 v) (hg.full.2 u) hvu⟩
  · rw [image_comp, hh.onto]

theorem born_loop_positive {d : MarkedD} {ψ : HField} {g : Geometry} {s : ℝ≥0}
    (hd : P112.Marks d) (hg : IsTour ψ g) (hl : LoopDomains ψ)
    (hdis : DisjointRings ψ) {n : ℕ} (hn : Met ψ n)
    (B : P212.Born d g (P114.Ma d '' filling ψ n) s) : isPositiveBirth g s := by
  obtain ⟨j, ⟨a, b, hj, hh⟩, _⟩ := hg.all n hn
  obtain ⟨hloop, hpast, hrim⟩ := parent_tour hd hg hdis hj hn hh
  have hdom := parent_loop_domain hd hl hn.1
  have he := loop_birth_time hd hg.fine.1 B hdom.2.2.1 hloop hpast
    (hdom.2.2.2.trans hrim.symm)
  exact ⟨j, a, b, hj, he⟩

theorem positive_born_loop {d : MarkedD} {ψ : HField} {g : Geometry}
    {C : Set ℂ} {s : ℝ≥0}
    (hd : P112.Marks d) (hg : IsTour ψ g) (hl : LoopDomains ψ)
    (hdis : DisjointRings ψ)
    (hfree : ∀ n, Met ψ n → filling ψ n ⊆ H \ range g.full)
    (B : P212.Born d g C s) (hpos : isPositiveBirth g s) :
    ∃ n, Met ψ n ∧ C = P114.Ma d '' filling ψ n := by
  obtain ⟨j, a, b, hj, rfl⟩ := hpos
  obtain ⟨n, hn, hh⟩ := hg.tours j a s hj
  obtain ⟨hloop, hpast, hrim⟩ := parent_tour hd hg hdis hj hn hh
  obtain ⟨ho, hc, hin, hf⟩ := parent_loop_domain hd hl hn.1
  refine ⟨n, hn, born_at_loop_end hd hg.fine.1 B ho hc.isPreconnected hc.nonempty hin
    ?_ hloop hpast (hf.trans hrim.symm)⟩
  rw [ma_full_complement hd hg.full]
  exact image_mono (hfree n hn)

end CriticalFK.P468

#print axioms CriticalFK.P468.born_loop_positive
#print axioms CriticalFK.P468.positive_born_loop
