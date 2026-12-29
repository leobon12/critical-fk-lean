import CriticalFK.P208Intervals
import CriticalFK.P208Arms

noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

def wallParam (W : Wall) (θ : ℝ) : Sph := sideChart W .left (cpt θ)

theorem wallParam_cont {W : Wall} (hW : W.Valid) : Continuous (wallParam W) := by
  change Continuous (fun u : ℝ => sideChart W .left (cpt u))
  simpa only [zero_add, mul_one] using
    circleArc_cont (P205.sideChart_spec hW .left).1.2 0 1

theorem wallParam_turn {W : Wall} (hW : W.Valid) (α : ℝ) :
    wallParam W '' Icc α (α + 2 * Real.pi) = W.loop.trace := by
  change (fun x => sideChart W .left (cpt x)) '' _ = _
  rw [← image_image (sideChart W .left) cpt, cpt_full_turn,
    sideChart_frontier hW .left]

theorem wallParam_mem {W : Wall} (hW : W.Valid) (θ : ℝ) :
    wallParam W θ ∈ W.loop.trace := by
  rw [← sideChart_frontier hW .left]
  exact mem_image_of_mem _ (cpt_frontier θ)

theorem wallParam_inj {W : Wall} (hW : W.Valid) {l r : ℝ}
    (h : r < l + 2 * Real.pi) : InjOn (wallParam W) (Icc l r) :=
  (P205.sideChart_spec hW .left).2.comp (cpt_inj_interval h)
    (fun _ _ => frontier_subset_closure (cpt_frontier _))

/-- A closed observation missing one loop point fits in a compact, injective
angular chart. The cut point is chosen outside the closed observation. -/
theorem compact_wall_chart {W : Wall} (hW : W.Valid) {B : Set Sph}
    (hne : (W.loop.trace ∩ B).Nonempty) (hmiss : ¬ W.loop.trace ⊆ closure B) :
    ∃ l r : ℝ, l < r ∧ r < l + 2 * Real.pi ∧
      W.loop.trace ∩ closure B ⊆ wallParam W '' Ioo l r ∧
      wallParam W l ∉ closure B ∧ wallParam W r ∉ closure B := by
  obtain ⟨z₀, hz₀, hz₀B⟩ := not_subset.mp hmiss
  rw [← wallParam_turn hW 0] at hz₀
  obtain ⟨α, -, hα⟩ := hz₀
  let H : Set ℝ := Icc α (α + 2 * Real.pi) ∩ wallParam W ⁻¹' closure B
  have hH : IsCompact H := isCompact_Icc.inter_right
    (isClosed_closure.preimage (wallParam_cont hW))
  have hHne : H.Nonempty := by
    obtain ⟨z, hz, hzB⟩ := hne
    rw [← wallParam_turn hW α] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    exact ⟨θ, hθ, subset_closure hzB⟩
  obtain ⟨a, ha, hamin⟩ := hH.exists_isLeast hHne
  obtain ⟨b, hb, hbmax⟩ := hH.exists_isGreatest hHne
  have hαB : wallParam W α ∉ closure B := hα ▸ hz₀B
  have haα : α < a := lt_of_le_of_ne ha.1.1 (by
    intro he; exact hαB (he ▸ ha.2))
  have hbα : b < α + 2 * Real.pi := lt_of_le_of_ne hb.1.2 (by
    intro he
    have h : wallParam W (α + 2 * Real.pi) ∈ closure B := he ▸ hb.2
    exact hαB (by simpa only [wallParam, cpt_one_turn] using h))
  have hab : a ≤ b := hamin hb
  let l := (α + a) / 2
  let r := (b + α + 2 * Real.pi) / 2
  have hl : α < l ∧ l < a := by dsimp [l]; constructor <;> linarith
  have hr : b < r ∧ r < α + 2 * Real.pi := by dsimp [r]; constructor <;> linarith
  refine ⟨l, r, by linarith, by linarith, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hzB⟩
    rw [← wallParam_turn hW α] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    have htH : θ ∈ H := ⟨hθ, hzB⟩
    exact ⟨θ, ⟨hl.2.trans_le (hamin htH), (hbmax htH).trans_lt hr.1⟩, rfl⟩
  · intro h
    have hmin := hamin (show l ∈ H from ⟨⟨hl.1.le, by linarith⟩, h⟩)
    linarith
  · intro h
    have hmax := hbmax (show r ∈ H from ⟨⟨by linarith, hr.2.le⟩, h⟩)
    linarith

end CriticalFK.P208
