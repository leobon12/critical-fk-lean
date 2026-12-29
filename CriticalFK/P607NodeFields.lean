import CriticalFK.P607Pieces
import CriticalFK.P468TreeQuantum

/-! Fields and the median scale in a chart of an occupied bead. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 P468 P467 MoT.S13C0

theorem bead_psi {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : bead s x σ = some v) :
    v.duo.2 = chg 0 hWin (localCoord v.chart) x.2 := by
  induction σ generalizing v with
  | nil =>
    simp only [bead, Option.some.injEq] at hv
    subst v
    exact (chg_id 0 x.2).symm
  | cons k σ ih =>
    obtain ⟨u,hu,hw⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨p,hp,hchart,_,hψ⟩ := piece_entry hw
    rw [hψ, S41.psiIn, ← chg_zero, ih hu,
      chg_comp 0 (bead_charted s x σ hu).conf (S13S1.conf_piece hp), hchart]
    exact chg_congr x.2 (localCoord_comp_piece hp u.chart).symm

theorem bead_median {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hn : σ ≠ []) (hv : bead s x σ = some v) : S41.medianRadius 2 v.duo.1 = 1 := by
  cases σ with
  | nil => exact (hn rfl).elim
  | cons k σ =>
    obtain ⟨u,hu,hw⟩ := Option.bind_eq_some_iff.1 hv
    unfold Node.piece at hw
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.1 hw
    have hk := (cutList_spec (by rw [hp]; rfl)).2 k (by rw [hp]; rfl)
    simpa only [fieldAt, hp, Option.map_some, Option.getD_some] using hk.1

theorem chg_chart_scale {f g : SphereMap} {a : ℝ} (ha : 0 < a)
    (hf : Conf (localCoord f) hWin hWin)
    (he : ∀ z ∈ H, g (pt z) = f (pt (a*z))) (γ : ℝ) (h : HField) :
    chg γ hWin (localCoord g) h = chg γ hWin (mulChart a) (chg γ hWin (localCoord f) h) := by
  rw [chg_comp γ hf (conf_mul_half ha)]
  exact chg_congr h fun z hz => congrArg value (he z hz)

theorem bead_fields {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : bead s x σ = some v) {f : SphereMap} (hf : Conf (localCoord f) hWin hWin)
    {a : ℝ} (ha : 0 < a) (he : ∀ z ∈ H, v.chart (pt z) = f (pt (a*z))) :
    v.duo.1 = dl a (chg 2 hWin (localCoord f) x.1) ∧
      v.duo.2 = dp a (pullAdd hWin (localCoord f) 0 x.2) := by
  constructor
  · rw [(bead_charted s x σ hv).field]
    exact chg_chart_scale ha hf he 2 x.1
  · rw [bead_psi hv, chg_chart_scale ha hf he 0 x.2, chg_zero, chg_zero]
    rfl

theorem median_of_bead_scale {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hn : σ ≠ []) (hv : bead s x σ = some v) (hg : v.duo.1 ∈ G0)
    {f : SphereMap} (hf : Conf (localCoord f) hWin hWin)
    {a : ℝ} (ha : 0 < a) (he : ∀ z ∈ H, v.chart (pt z) = f (pt (a*z))) :
    let h := chg 2 hWin (localCoord f) x.1
    h ∈ G0 ∧ md h = a := by
  have ef := (bead_fields hv hf ha he).1
  have hr := (dl_G0 ha).1 (ef ▸ hg)
  refine ⟨hr, ?_⟩
  have hm : a⁻¹ * md (chg 2 hWin (localCoord f) x.1) = 1 := by
    rw [← md_dl hr ha, ← ef]
    exact bead_median hn hv
  calc
    md (chg 2 hWin (localCoord f) x.1) = a * (a⁻¹ * md (chg 2 hWin (localCoord f) x.1)) := by
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ = a := by rw [hm, mul_one]

end CriticalFK.P607
#print axioms CriticalFK.P607.median_of_bead_scale
