import CriticalFK.P980Data

/-! The fork event for a fixed original boundary height, on signedInputLaw. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P980
open S07 P933

theorem redirect_ne_target {d : S05.MarkedD} {z : S05.Split}
    (P : P228.Parent d z) {a : S07.Side} {u : ℝ}
    (hu : 0 < u) (huz : u < coordinate a z) :
    d.2 ≠ (freshMarked d.1 (S44.sideLabel z a u)).2 := by
  have hτ : z.1 / (z.1 + z.2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos P.left P.total, (div_lt_one P.total).2 (lt_add_of_pos_right _ P.right)⟩
  have hσ := sideLabel_mem (show z ∈ F04.positiveQuadrant from ⟨P.left, P.right⟩) hu huz
  intro he
  change d.2 = S04.boundaryLabel d.1.1.2.2 d.1.2 (S44.sideLabel z a u) at he
  rw [P.target] at he
  have hq := congrArg (fun y => P91.cdf d.1.1.2.2 (z.1 + z.2) d.1.2
    (S04.turn d.1.2 y)) he
  rw [P91.turn_label P.total P.length P.source ⟨hτ.1.le, hτ.2⟩,
    P91.turn_label P.total P.length P.source ⟨hσ.1.le, hσ.2⟩] at hq
  cases a <;> simp only [S44.sideLabel] at hq
  all_goals
    have := (div_left_inj' P.total.ne').1 hq
    linarith

theorem ae_fork_setup (hf : S44.Q13_fork) (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : S05.Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) (u : ℝ) (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c, ForkSetup z c a u w := by
  have := P474.marked_prob hz
  have := P474.field_prob c
  let σ := S44.sideLabel z a u
  let Y : S05.MarkedD → ℂ := fun d => (freshMarked d.1 σ).2
  have hy : Measurable Y := ((P474.measurable_mark σ).comp measurable_fst).snd
  have hpar := P228.ae_parent P474.disk_limit hz
  have hm : ∀ᵐ d ∂S05.J 2 z,
      S44.GoodMarks d.1.2 d.2 ∧ S44.GoodMarks d.1.2 (Y d) := by
    filter_upwards [hpar] with d hd
    exact ⟨hd.marks, P474.fresh_marks hd.total hd.length hd.source (sideLabel_mem hz hu huz)⟩
  have hfork := P474.fork_on_random_marks hf (S05.J 2 z) c
    (marks := fun d => (d.1.2, d.2, Y d))
    (measurable_fst.snd.prodMk (measurable_snd.prodMk hy)) hm
  have hreg := P474.random_geo_regular ht (S05.J 2 z) c
    (X := fun d => d.1.2) (Y := Y) measurable_fst.snd hy (hm.mono fun _ hd => hd.2)
  filter_upwards [P474.signed_good ht h hz c,
    Measure.quasiMeasurePreserving_fst.ae hpar, hfork, hreg] with w hg hp hf hr
  refine ⟨hg.1, hg.2.1, ?_, hr.1, hg.2.2.2.2.2.2.1, ?_⟩
  · exact P474.fresh_marks hp.total hp.length hp.source (sideLabel_mem hz hu huz)
  · exact hf (redirect_ne_target hp hu huz)

end CriticalFK.P980
