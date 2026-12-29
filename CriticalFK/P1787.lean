import CriticalFK.P1695Plan
import CriticalFK.P1787Sweep
import CriticalFK.P1787Tail

/-! P1787: `P1695.Gap1`, the chain of one repaired run. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1787
open S08 I01 P1153 P1159 P1163 P560 P1695
open P1696 hiding reqs

/-- **The chain of one repaired run.** -/
theorem Gap1_of : CriticalFK.P1695.Gap1 := by
  rintro ⟨h1, -⟩ c e ⟨P₀, x₀, m₀, t₀, C₀, a₀, v₀, S₀⟩
  obtain ⟨i, s, hi⟩ := terminal_exists h1 S₀ (times S₀)
  obtain ⟨b, ι, hb, hread⟩ := spot_both (S₀.run.run.real 0) hi
  have hr := fun x P m => (hread x P m).1
  refine ⟨s, b, ι, fun P x m t C a v S => ?_⟩
  have T := times S
  have hs : Uses (P1695.reqs c) e s := .inr (.inr (List.mem_of_getElem? hi))
  obtain ⟨hle, hlife⟩ := tail_life S T hi hb hr
  refine ⟨lim c P x m e, T, ?_, fun n y z hn => (sweep_time S T hn).2, hlife, tail_signs S hb hr fun x P m => (hread x P m).2⟩
  exact {
    start := lim_start
    pos := fun y h2 h3 _ hy => time_pos S T hy h2 h3
    cut := lim_cut
    stop := ⟨stop_begins (S.run.run.real 0) hi, i, hi⟩
    sweep := fun n y z hn => by
      obtain ⟨b1, b2⟩ := sweep_begins (S.run.run.real 0) hn
      exact ⟨b1, b2, (sweep_time S T hn).1, sweep_stop S T hn hi, fun w hw => sweep_inside S T hn hw, sweep_end S T hn⟩
    tail := tail_path S T hi hb hr
    cover := fun ρ hρ => covered h1 S T hi hle hρ
    apart := fun n y z n' y' z' hn hn' h2 h3 => sweeps_apart S T hn hn' h2 h3
    mark := fun lo hi k hy => by
      obtain ⟨H, g, -⟩ := S.run.run.base
      have h2 := P1694.left_tendsto (path v) (lim c P x m e (.mark lo hi k))
      rwa [P1694.no_hidden g S.node (mark_quiet S T hy).1] at h2 }

end CriticalFK.P1787
#print axioms CriticalFK.P1787.Gap1_of
