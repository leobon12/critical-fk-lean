import CriticalFK.P469CellLengths
import CriticalFK.P283State

/-! The perimeter in the raw exploration and in a rooted nested cell. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

def boundaryMass (d : S05.D) : ℝ≥0∞ := (d.1.2.2 : Measure ℂ) univ

theorem boundaryMass_invariant (γ : ℝ) : S05.RootInvariant γ boundaryMass := by
  intro d d' f _ hd' _ hf _ _ he
  have ha : ∀ᵐ z ∂(d'.1.2.2 : Measure ℂ), z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have hb : ∀ᵐ z ∂(d'.1.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by
      rw [ae_iff]
      exact hd'.2
    filter_upwards [hb] with z hz
    change ‖z‖ = 1 at hz
    simpa only [Metric.mem_closedBall, dist_zero_right, hz] using le_refl (1 : ℝ)
  have hm : AEMeasurable f (d'.1.2.2 : Measure ℂ) := by
    have H := hf.aemeasurable (μ := (d'.1.2.2 : Measure ℂ)) Metric.isClosed_closedBall.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at H
  unfold boundaryMass
  rw [he, Measure.map_apply_of_aemeasurable hm MeasurableSet.univ]
  rfl

theorem rooted_boundaryMass {h : HField} (e : Bool)
    (hfin : ∀ s, len 2 s h < ⊤) :
    boundaryMass (rootedDisk h e) = len 2 .left h + len 2 .right h := by
  have hf : P283.disc 2 h univ < ⊤ := by
    rw [P283.disc_univ, P285.lenM_univ]
    exact ENNReal.add_lt_top.2 ⟨hfin _, hfin _⟩
  change (S04.finiteVersion ((S04.stripLength 2
    (chg 2 quantumStrip Complex.exp h)).map S04.compactify) : Measure ℂ) univ = _
  have he : chg 2 hWin Complex.log (chg 2 quantumStrip Complex.exp h) = h :=
    S06P9.ofStrip_toStrip 2 h
  rw [P283.strip_len, he, P283.coe_fv hf,
    P283.disc_univ, P285.lenM_univ]

theorem rawCut_perimeter {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {n : ℕ} {ch : S05.PinchDisk S05.D} (hc : S05.rawCut γ d g n = some ch) :
    ch.perimeter = (boundaryMass ch.disk).toReal := by
  unfold S05.rawCut at hc
  dsimp only at hc
  split_ifs at hc <;> cases hc <;> rfl

theorem run_perimeter {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {n : ℕ} {ch : S05.PinchDisk S05.D}
    (hc : (S05.run γ d g).offspring n = some ch) :
    ch.perimeter = (boundaryMass ch.disk).toReal := by
  change (S05.rawCut γ d g n).map _ = some ch at hc
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 hc
  subst ch
  exact rawCut_perimeter (ch := a) ha

theorem branch_perimeter {d : S05.MarkedD} {c : ℝ} {J : Fld dWin}
    {n : ℕ} {ch : S05.PinchDisk S05.D}
    (hc : (branchInField d c J).exploration.offspring n = some ch) :
    ch.perimeter = (boundaryMass ch.disk).toReal := by
  change (S05.rawCut 2 d _ n).map _ = some ch at hc
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 hc
  subst ch
  exact rawCut_perimeter (ch := a) ha

theorem rooted_perimeter {h : HField} {ch : S05.PinchDisk S05.D} {e : Bool}
    (hp : ch.perimeter = (boundaryMass ch.disk).toReal)
    (hr : boundaryMass ch.disk = boundaryMass (rootedDisk h e))
    (hfin : ∀ s, len 2 s h < ⊤) :
    ch.perimeter = (sideLens 2 h).1 + (sideLens 2 h).2 := by
  rw [hp, hr, rooted_boundaryMass e hfin, ENNReal.toReal_add (hfin _).ne (hfin _).ne]
  rfl

theorem child_perimeter_of_roots (hR : CriticalFK.S44.Q15_roots) :
    ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
      ∀ s σ j v ch,
        IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j →
        cell s (duoOf c w) σ = some v →
        (branchInField w.1 c w.2).exploration.offspring j = some ch →
        (∀ t, len 2 t v.duo.1 < ⊤) →
        ch.perimeter = (sideLens 2 v.duo.1).1 + (sideLens 2 v.duo.1).2 := by
  intro c r hr
  filter_upwards [hR.1 c r hr] with u hu
  filter_upwards [hu] with w hw
  intro s σ j v ch hc hv hj hf
  exact rooted_perimeter (branch_perimeter hj)
    (hw s σ j v ch hc hv hj boundaryMass (boundaryMass_invariant 2)) hf

theorem cell_lengths_finite {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : GoodNode s σ.length v) (hF : S42.Fills (nestLens s x))
    (hfin : ∀ k w, bead s x (k :: σ) = some w → len 2 s w.duo.1 < ⊤) :
    ∀ t, len 2 t w.duo.1 < ⊤ := by
  have ho : len 2 s w.duo.1 < ⊤ := by
    rw [cell_old_length hσ hb hc hG]
    exact (hG.lens s).2
  have hn : nestLens s x σ = some
      (v.label, ((len 2 s v.duo.1).toReal, (len 2 s.opp v.duo.1).toReal)) := by
    simp [nestLens, hσ, hb]
  have hi : len 2 s.opp w.duo.1 < ⊤ := by
    rw [cell_inner_length hσ hb hc hG, ← nest_row_outer hσ hb hfin]
    exact hF.outer σ _ hn
  cases s <;> rintro (_ | _) <;> assumption

theorem child_nested_perimeter {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    {ch : S05.PinchDisk S05.D} {e : Bool}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : GoodNode s σ.length v) (hF : S42.Fills (nestLens s x))
    (hfin : ∀ k w, bead s x (k :: σ) = some w → len 2 s w.duo.1 < ⊤)
    (hp : ch.perimeter = (boundaryMass ch.disk).toReal)
    (hr : boundaryMass ch.disk = boundaryMass (rootedDisk w.duo.1 e)) :
    ch.perimeter = (cellLens s (nestLens s x) σ).1 +
      (cellLens s (nestLens s x) σ).2 := by
  rw [cell_lens_eq hσ hb hc hG hfin]
  exact rooted_perimeter hp hr (cell_lengths_finite hσ hb hc hG hF hfin)

end CriticalFK.P469

#print axioms CriticalFK.P469.boundaryMass_invariant
#print axioms CriticalFK.P469.child_perimeter_of_roots
