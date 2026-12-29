import CriticalFK.P469PlanDefs
import CriticalFK.P469CellEnds
import CriticalFK.P468LoopRoot
import CriticalFK.P468CellMatch

/-! P469.Gap8, the deterministic part: at one good sample the start of every even bead is the first contact of a loop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical ENNReal NNReal
namespace CriticalFK.P771
open S44 P25 P468

/-- The trunk time `u` in the clock of `Curve.run`. -/
def runTime (u : ℝ≥0) : ℝ := (u : ℝ) / (1 + u)

theorem runTime_mem (u : ℝ≥0) : runTime u ∈ Icc (0 : ℝ) 1 := by
  have h : (0 : ℝ) < 1 + u := by positivity
  exact ⟨div_nonneg u.coe_nonneg h.le, (div_le_one h).2 (by linarith)⟩

theorem runTime_strictMono : StrictMono runTime := by
  intro u v huv
  have hu : (0 : ℝ) < 1 + u := by positivity
  have hv : (0 : ℝ) < 1 + v := by positivity
  have h : (u : ℝ) < v := huv
  unfold runTime
  rw [div_lt_div_iff₀ hu hv]
  nlinarith

/-- An occupied bead of positive level has its old-side disk. -/
theorem exists_cell {s : Side} {x : Duo} {σ : List ℕ} (hσ : σ ≠ []) {v : Node}
    (hv : bead s x σ = some v) (hg : GoodNode s σ.length v) : ∃ w, S44.cell s x σ = some w := by
  obtain ⟨k, hk, -⟩ := hg.one (fun he => hσ (List.length_eq_zero_iff.1 he))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hk
  exact ⟨w, cell_eq_piece hσ hv hg hw⟩

/-- The disk of an even bead is the filling of a loop which the trunk meets first at the mark 0 of the disk. -/
theorem even_cell_contact {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hm : LoopMatch ω x.2) (hG : TreeGeometry ω) (hp : TreePockets ω)
    (hl : TreeLines x.1 x.2 ω) {σ : List ℕ} {w : Node}
    (hw : S44.cell s x σ = some w) (he : Even σ.length) :
    ∃ n, Met x.2 n ∧ (line x.2).run (runTime (contact x.2 n)) = w.chart (pt 0) := by
  obtain ⟨τ, j, hc⟩ := cell_match_forward hg hm.1 hl hp hw
  obtain ⟨n, hn, hd, -⟩ := even_old_met hm hG hp hc.nonempty (hc.length ▸ he) hc.occupied
  obtain ⟨a, -, hh⟩ := hc.chart
  have hz : w.chart (pt 0) = cuttingTree.ch ((s, j) :: beadAddress s τ) ω (pt 0) := by
    simpa only [Function.comp_apply, MoT.S16RB.mul_zero'] using
      hh (show pt (0 : ℂ) ∈ closure half from S26B.ends_frontier.1 |> frontier_subset_closure)
  have hgood : N4_5I.Good (line x.2) := hm.1.symm ▸ (hp .left []).1
  refine ⟨n, hn, ?_⟩
  rw [hz, ← old_loop_contact hm hG hp hc.nonempty hc.occupied hd, trunkAt_pt hgood, runTime]

/-- **The deterministic part**, on the left side of the trunk. -/
theorem contactNest_of {x : Duo} {ω : Om}
    (hN : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : trunkLen .left x < ⊤) (hC : S42.Canonical (nestLens .left x))
    (hfill : S42.Fills (nestLens .left x)) (hshr : S42.Shrinks (nestLens .left x))
    (hm : LoopMatch ω x.2) (hG : TreeGeometry ω) (hp : TreePockets ω)
    (hl : TreeLines x.1 x.2 ω) : P469.ContactNest x.2 := by
  obtain ⟨-, hmono, h0, h1⟩ := (P469.initial_clocks (fun s => hN s [] _ rfl) hF).1 .left
  refine ⟨nestLens .left x, (S41.len 2 .left x.1).toReal, (trunkLen .left x).toReal,
    fun u => P469.seamClock (P469.initialList .left x) .left (runTime u), by simp [nestLens],
    hfill, hshr, fun u v huv => hmono (runTime_mem u) (runTime_mem v) (runTime_strictMono huv),
    ?_, fun t => ?_, ?_⟩
  · exact h0.symm.le.trans (hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ (runTime_mem 0) (runTime_mem 0).1)
  · exact (hmono.monotoneOn (runTime_mem t) ⟨zero_le_one, le_rfl⟩ (runTime_mem t).2).trans h1.le
  · intro σ p hσ hσp he
    rw [nestLens, ite_eq_right hσ] at hσp
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hσp
    obtain ⟨w, hw⟩ := exists_cell hσ hv (hN _ σ v hv)
    obtain ⟨n, hn, hr⟩ := even_cell_contact (hN .left) hm hG hp hl hw he
    obtain ⟨⟨t, ht, hrt, hst⟩, -⟩ := P469.cell_clock_ends hσ hv hw hN hC hF hF
    have hgood : N4_5I.Good (line x.2) := hm.1.symm ▸ (hp .left []).1
    have e : runTime (contact x.2 n) = t := hgood.1 (runTime_mem _) ht (hr.trans hrt.symm)
    refine ⟨n, hn, ?_⟩
    change P469.seamClock _ _ (runTime (contact x.2 n)) = _
    rw [e, hst, foundAt, ite_eq_left he]

end CriticalFK.P771
