import CriticalFK.P1195Pull
import CriticalFK.P1195Depth
import CriticalFK.P465StageLaw
import CriticalFK.P465SignStage
import CriticalFK.P38BoundaryChart
import CriticalFK.P38BoundaryHeight
import CriticalFK.P223Standard
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import IGBlueprint.Lib.N36_3Change

/-! P1195: null sets of layers, null sets at one stage, and charts of a cell
which are centred at a given point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1195
open S10 P201 MoT.S05M2 IGBlueprint.Lib.N36_3
open P465 (L2 bk Dom dom_disk)

/-- The outer measure of an image law: no set of layers is worse than its preimage. -/
theorem push_outer {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {P : Measure X} [IsFiniteMeasure P] {F : X → Y} (hF : Measurable F)
    (E : Set Y) : P.map F E ≤ P (F ⁻¹' E) := by
  set N := toMeasurable P (F ⁻¹' E) with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hS := InteractingSLE.nullMeasurableSet_image_of_measurable hF hNm.compl (P.map F)
  have h1 : E ⊆ (F '' Nᶜ)ᶜ := by
    rintro y hy ⟨x, hx, rfl⟩
    exact hx (subset_toMeasurable _ _ hy)
  calc P.map F E ≤ P.map F (F '' Nᶜ)ᶜ := measure_mono h1
    _ = P (F ⁻¹' (F '' Nᶜ)ᶜ) := Measure.map_apply₀ hF.aemeasurable hS.compl
    _ ≤ P N := measure_mono fun x hx => by_contra fun h => hx ⟨x, h, rfl⟩
    _ = P (F ⁻¹' E) := measure_toMeasurable _

theorem push_ae {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {P : Measure X} [IsFiniteMeasure P] {F : X → Y} (hF : Measurable F)
    {p : Y → Prop} (h : ∀ᵐ x ∂P, p (F x)) : ∀ᵐ y ∂P.map F, p y :=
  le_antisymm ((push_outer hF _).trans (le_of_eq h)) zero_le

/-- Borel maps into layers agree on a Borel set. -/
theorem meas_layer_eq {X : Type} [MeasurableSpace X] {F G : X → Layer} (hF : Measurable F)
    (hG : Measurable G) : MeasurableSet {x | F x = G x} := by
  have := P223.layer_standardBorel
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real Layer
  have e : {x | F x = G x} = {x | f (F x) = f (G x)} := by
    ext x; exact hf.injective.eq_iff.symm
  rw [e]
  exact measurableSet_eq_fun (hf.measurable.comp hF) (hf.measurable.comp hG)

/-- **Almost surely at one stage**: it is enough to look at every fixed layer. -/
theorem stage_ae {U : Window} (hU : Bornology.IsBounded (points U)) {P : Measure (Fld U)}
    [IsProbabilityMeasure P] {S : Set ℝ} {A : Fld U → Layer} (hA : IsRev U P S A) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B) {Q : Set (Layer × Fld U)} (hQ : MeasurableSet Q)
    (H : ∀ a, Reg U a → (∀ n, idx (off U a) n → a.label n ∈ S) →
      ∀ κ : Measure (Fld U), IsProbabilityMeasure κ →
        Chars κ (fun z => clip B (layerMean U a z)) (off U a) → ∀ᵐ T ∂κ, (a, T) ∈ Q) :
    ∀ᵐ J ∂P, (A J, J) ∈ Q := by
  have := P223.layer_standardBorel
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU (P := P) (h := fun J => J) (r := A) measurable_id
    hA.meas (presc_layer (B := B) hU hB) (hA.idt hB hS)
  have hPm : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.meas.aemeasurable).2 inferInstance
  have mj : Measurable fun J => (A J, J) := hA.meas.prodMk measurable_id
  have h1 : ∀ᵐ q ∂P.map fun J => (A J, J), q ∈ Q := by
    rw [hj]
    refine (Measure.ae_compProd_iff (p := fun q => q ∈ Q) hQ).2 ?_
    filter_upwards [hch, push_ae (p := fun a => Reg U a) hA.meas hA.reg, push_ae (p := fun a => ∀ n, idx (off U a) n → a.label n ∈ S) hA.meas hA.lab] with a e1 e2 e3
    exact H a e2 e3 (K a) inferInstance e1
  exact ae_of_ae_map mj.aemeasurable h1

/-! ### Charts which are centred at a point -/

theorem mob_conf {w : ℂ} (hw : ‖w‖ < 1) : IsConformalBijection (diskMob w) (points dWin) (points dWin) := by
  rw [P205.points_dWin]
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  refine ⟨diskMob_differentiableOn hw, fun z hz => ?_, fun z hz z' hz' h => ?_, fun z hz => ?_⟩
  · exact mem_ball_zero_iff.2 (diskMob_norm_lt hw (mem_ball_zero_iff.1 hz))
  · have h1 := diskMob_inv hw' (mem_ball_zero_iff.1 hz)
    have h2 := diskMob_inv hw' (mem_ball_zero_iff.1 hz')
    rw [neg_neg] at h1 h2
    rw [← h1, ← h2, h]
  · exact ⟨diskMob (-w) z, mem_ball_zero_iff.2 (diskMob_norm_lt hw' (mem_ball_zero_iff.1 hz)),
      diskMob_inv hw (mem_ball_zero_iff.1 hz)⟩

theorem mob_self (w : ℂ) : diskMob w w = 0 := by unfold diskMob; rw [sub_self, zero_div]

/-- The chart of `V` which fixes the point `w`. -/
def fixChart (w : ℂ) (V : Window) : ℂ → ℂ := rmap V w ∘ diskMob w

theorem fixChart_conf {w : ℂ} (hw : ‖w‖ < 1) {V : Window} (hV : S43.BoundedDisk V)
    (hwV : w ∈ points V) : IsConformalBijection (fixChart w V) (points dWin) (points V) := by
  have h1 := (rmap_isNorm (P38.boundedDisk_disky hV hwV)).1
  rw [P38.boundedDisk_component hV hwV] at h1
  have h2 := mob_conf hw
  rw [P205.points_dWin] at h2 ⊢
  exact ⟨h1.1.comp h2.1 h2.2.mapsTo, h1.2.comp h2.2⟩

theorem fixChart_self {w : ℂ} {V : Window} (hV : S43.BoundedDisk V) (hwV : w ∈ points V) :
    fixChart w V w = w := by
  show rmap V w (diskMob w w) = w
  rw [mob_self]
  exact (rmap_isNorm (P38.boundedDisk_disky hV hwV)).2.1

theorem fixChart_meas (w z : ℂ) : Measurable fun V : Window => fixChart w V z :=
  measurable_rmap.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))

theorem dom_conn {V : Window} (h : Dom V) : IsConnected (points V)ᶜ := (dirichlet_iff1.1 h).2.2

/-! ### Good cells -/

/-- The mean of the layer has the constant outer trace `c` at the cell `n`. -/
def CellOK (c : ℝ) (P : Layer) (n : ℕ) : Prop :=
  closure (points (cell dWin P n)) ⊆ points dWin ∧
    Flat (layerMean dWin P) (points (cell dWin P n)) c

def GoodL (c : ℝ) (P : Layer) : Prop := ∀ n, CellIndex dWin P n → CellOK c P n

/-- The cell around `w` is there and is not good. -/
def BadAt (c : ℝ) (w : ℂ) (P : Layer) : Prop :=
  ∃ n, CellIndex dWin P n ∧ w ∈ points (cell dWin P n) ∧ ¬ CellOK c P n

/-- Good cells are carried by the chart. -/
theorem push_ok {V : Window} {χ : ℂ → ℂ} (hχ : IsConformalBijection χ (points dWin) (points V))
    {B : Layer} {j : ℕ} {c : ℝ} (h : CellOK c (pl V χ B) j) {g : ℂ → ℝ}
    (hg : ∀ x ∈ points V, g x = layerMean V B x) :
    closure (χ '' points (cell dWin (pl V χ B) j)) ⊆ points V ∧
      Flat g (χ '' points (cell dWin (pl V χ B) j)) c := by
  refine ⟨?_, Flat.push hχ h.1 (fun z hz => ?_) h.2⟩
  · rw [push_closure hχ h.1]
    exact (hχ.2.mapsTo.mono_left h.1).image_subset
  · rw [hg _ (hχ.2.mapsTo hz), mean_pl hχ hz]

/-- The canonical reading of the two-valued layer of the disk. -/
def can (c : ℝ) (J : Fld dWin) : Layer := pl dWin id (L2 c dWin J)

theorem can_meas (h1 : TV) (c : ℝ) : Measurable (can c) :=
  meas_pl measurable_const (fun _ _ => measurable_const) (fun _ => continuousOn_id)
    (P465.two_rev h1 dom_disk c).meas

end CriticalFK.P1195
