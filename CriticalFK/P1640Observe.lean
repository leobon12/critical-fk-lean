import CriticalFK.P1640Cauchy
import CriticalFK.P1513Pieces

/-! P1640: all primitive observations at one sample, in the new unit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open S08 I01 P1375 P1153 P1374

variable {Ω : Type} [MeasurableSpace Ω] {p q : PrimaryData Ω} {ω : Ω}

/-- What is used of the old data at one sample. -/
structure Ripe (p : PrimaryData Ω) (ω : Ω) : Prop where
  base : Base p ω
  conv : P964.Conv p ω
  mesh : SweepMesh p ω ∧ EndMesh p ω ∧ RingMesh p ω ∧ RingBalance p ω ∧ SliceBalance p ω
  req : RequestsAt p ω
  flags : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t u v, dist (p.placement ω j (ST1.flagInclusion _ t u))
    (p.placement ω j (ST1.flagInclusion _ t v)) < ε

/-- The cell of a caller as a function of the stage. -/
def stageCell (s : Stage) (a : S12.Address) : Set ST1.Sphere :=
  match finiteCaller s.1 a with
  | none => ∅
  | some c => s.2 '' c.disk.cell

theorem cell_stage (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell p ω j a = stageCell ⟨p.finite j ω, p.placement ω j⟩ a := by
  cases h : finiteCaller (p.finite j ω) a <;> (simp only [finitePrimaryCell, stageCell, h]; try rfl)

theorem Shift.cell_ev (S : Shift p q ω) (a : S12.Address) : ∀ᶠ j in atTop, finitePrimaryCell q ω j a = finitePrimaryCell p ω j a :=
  S.stage.mono fun j h => by rw [cell_stage, cell_stage, h]

variable (S : Shift p q ω) (R : Ripe p ω)
include S R

theorem Shift.flags : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t u v, dist (q.placement ω j (ST1.flagInclusion _ t u))
    (q.placement ω j (ST1.flagInclusion _ t v)) < ε := fun ε hε => by
  filter_upwards [R.flags ε hε, S.stage] with j h e
  exact stage_elim e h

theorem Shift.dense {a v} (hv : (q.limit ω).tree a = .inr v) (u τ : ℝ≥0) (hu : u < τ) (hτ : (τ : ℝ) ≤ (life v).toReal) :
    ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0 := by
  rw [S.tree] at hv
  exact (P1160.node_good R.conv.good hv).jumps hu hτ

theorem Shift.cells {m : MosaicMarks} (hc : CauchyAt p ω m) (a : S12.Address) : SetCauchy (fun j => finitePrimaryCell q ω j a) := by
  have h := cells_cauchy R.base.scale (P1160.present_all R.conv.good) R.req (fun a => (R.conv.caller a).mono fun j ⟨c, h, _⟩ => ⟨c, h⟩) hc a
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (S.cell_ev a)
  refine ⟨max N N₀, fun j hj k hk => ?_⟩
  have := hN j (le_of_max_le_left hj) k (le_of_max_le_left hk)
  dsimp only at this ⊢
  rwa [hN₀ j (le_of_max_le_right hj), hN₀ k (le_of_max_le_right hk)]

/-- **Sweeps.** -/
theorem Shift.sweeps {m : MosaicMarks} (hc : CauchyAt p ω m) (hq : P1160.Quiet (p.limit ω) m) {h i : ℕ}
    (hv : P1179.EventuallyValid (one q ω (q.limit ω).cell) h m) {n : S12.Address} {t u : MosaicTime}
    (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) : P1179.CellCauchy (one q ω (q.limit ω).cell) h m i := by
  have h1 := P1374.sweep_cauchy (base_one (S.base R.base R.req) _) (net (S.flags R) (S.cells R hc)) (S.sweepMesh R.mesh.1)
    (fun a v hv => S.dense R hv) (h := h) (m := m)
    (fun a v hv lo hi k _ hlt => (hq lo hi k hlt a v (S.tree ▸ hv)).1) hv hi
  exact h1

/-- **Terminals.** -/
theorem Shift.terminals {m : MosaicMarks} (hc : CauchyAt p ω m) (hq : P1160.Quiet (p.limit ω) m) {h i : ℕ}
    (hv : P1179.EventuallyValid (one q ω (q.limit ω).cell) h m) {n : S12.Address} {t : MosaicTime}
    (hi : (mosaicRequests h)[i]? = some (.terminal n t)) : P1179.CellCauchy (one q ω (q.limit ω).cell) h m i := by
  have g := base_one (S.base R.base R.req) (q.limit ω).cell
  have hF : P1483.Full (one q ω (q.limit ω).cell) () := fun A => by
    filter_upwards [R.conv.caller A, S.finite] with j h1 h2
    change ∃ c, finiteCaller (q.finite j ω) A = some c ∧ 0 < c.disk.filling.1
    rwa [h2]
  have hg : ∀ {a v}, (q.limit ω).tree a = .inr v → P1160.Good ((p.limit ω).perimeter [], P1160.part v) := fun {a v} hv =>
    P1160.node_good R.conv.good (S.tree ▸ hv)
  refine (cellCauchy_iff _ _ _ _).2 (cauchy_of_approximable (fun a => (congrArg SetCauchy (funext fun j => cell_one (q.limit ω).cell j a)).mpr (S.cells R hc a)) fun ε hε => ?_)
  obtain ⟨F, hF'⟩ := P1484.terminal_cover g (S.flags R) (S.sweepMesh R.mesh.1) (S.endMesh R.mesh.2.1) (fun a v hv => S.dense R hv)
    (fun a v hv => ⟨ENNReal.toReal_pos (hg hv).life_pos.ne' (hg hv).life_top, (hg hv).last⟩) (h := h) (m := m)
    (fun a v hv lo hi k _ hlt => hq lo hi k hlt a v (S.tree ▸ hv)) hv hi hε
  obtain ⟨F', hG⟩ := finite_selection_stable _ (P1483.stable_of g hF (h := h) (m := m)
    (fun a v hv lo hi k _ hlt => (hq lo hi k hlt a v (S.tree ▸ hv)).1) hv hi) F
  refine ⟨F', ?_⟩
  filter_upwards [hF', hG] with j hj hg
  simpa only [selectedCells, selectedPool, hg] using hj

/-- **All observations at one sample.** -/
theorem Shift.cauchy {m : MosaicMarks} (hc : ∀ l, CauchyAt p ω (m.1, l)) (hq : P1160.Quiet (p.limit ω) m) : CauchyAt q ω m := by
  intro h i hv hi
  obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests h)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
  have hu : Unclocked r → P1179.CellCauchy (one q ω (q.limit ω).cell) h m i := S.unclocked R.base (S.base R.base R.req) hc hv hr
  cases r with
  | fresh a => exact P1179.fresh_cauchy _ hr
  | sweep a t u => exact S.sweeps R (hc m.2) hq hv hr
  | terminal a t => exact S.terminals R (hc m.2) hq hv hr
  | _ => exact hu trivial

end CriticalFK.P1640
