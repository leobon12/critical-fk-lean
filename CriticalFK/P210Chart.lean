import CriticalFK.P210Turn
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N5_3FinMeanEx

/-! P210 (Lemma 6.5): charts of the half-plane onto Jordan pieces of the half-plane, their
composition, and pullback of fields along them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

structure Cht (F : SphereMap) : Prop where
  cont : ContinuousOn F (closure half)
  inj : InjOn F (closure half)
  maps : MapsTo F half half
  hol : DifferentiableOn ℂ (localCoord F) H

/-- The image of the open half-plane, in the plane. -/
def reg (F : SphereMap) : Set ℂ := localCoord F '' H

theorem pt_half {z : ℂ} : pt z ∈ half ↔ z ∈ H :=
  ⟨fun ⟨_, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

namespace Cht
variable {F G : SphereMap}

theorem maps_cl (h : Cht F) : MapsTo F (closure half) (closure half) := h.maps.closure_of_continuousOn h.cont

theorem at_pt (h : Cht F) {z : ℂ} (hz : z ∈ H) : pt (localCoord F z) = F (pt z) ∧ localCoord F z ∈ H := by
  obtain ⟨w, hw, e⟩ := h.maps (pt_half.2 hz)
  have : localCoord F z = w := by show value (F (pt z)) = w; rw [← e]; rfl
  rw [this]; exact ⟨e, hw⟩

theorem coord_inj (h : Cht F) : InjOn (localCoord F) H := fun a ha b hb e => by
  have h1 : F (pt a) = F (pt b) := by rw [← (h.at_pt ha).1, ← (h.at_pt hb).1, e]
  exact OnePoint.coe_injective (h.inj (subset_closure (pt_half.2 ha)) (subset_closure (pt_half.2 hb)) h1)

theorem coord_maps (_h : Cht F) : MapsTo (localCoord F) H H := fun _ hz => (_h.at_pt hz).2

theorem id : Cht id := ⟨continuousOn_id, injOn_id _, mapsTo_id _, differentiableOn_id.congr fun _ _ => rfl⟩

theorem comp_coord (hG : Cht G) {z : ℂ} (hz : z ∈ H) : localCoord (F ∘ G) z = localCoord F (localCoord G z) := by
  show value (F (G (pt z))) = value (F (pt (localCoord G z)))
  rw [(hG.at_pt hz).1]

theorem comp (hF : Cht F) (hG : Cht G) : Cht (F ∘ G) :=
  ⟨hF.cont.comp hG.cont hG.maps_cl, hF.inj.comp hG.inj hG.maps_cl, hF.maps.comp hG.maps,
    (hF.hol.comp hG.hol hG.coord_maps).congr fun _ hz => hG.comp_coord hz⟩

theorem exch : Cht exchange :=
  ⟨N17_2Rev.continuous_exchange.continuousOn, fun _ _ _ _ h => N7_1C.exchange_injective h,
    fun _ h => N17_2Raw.mapsTo_exchange_half h, xch_diff⟩

theorem pocket {p : Pocket} {c : Curve} (hp : p.ofChord c) : Cht p.chart :=
  ⟨hp.2.2.2.2.1.1.1.2, hp.2.2.2.2.1.2, fun _ hz => (N6_6Region.dom_in hp (N9_8.image_half hp ▸ mem_image_of_mem _ hz)).1,
    (N4_5J.pocket_facts hp).1⟩

theorem isOpen_reg (h : Cht F) : IsOpen (reg F) := SmallGammaGeodesics.CC.isOpen_image_conf hWin.isOpen h.hol h.coord_inj

theorem reg_sub (h : Cht F) : reg F ⊆ H := h.coord_maps.image_subset

theorem pt_reg (h : Cht F) : pt '' reg F = F '' half := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨pt w, pt_half.2 hw, (h.at_pt hw).1.symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, (h.at_pt hw).1⟩

theorem reg_comp (hG : Cht G) : reg (F ∘ G) = localCoord F '' reg G := by
  unfold reg
  rw [image_image]
  exact image_congr fun z hz => hG.comp_coord hz

theorem reg_exch : reg exchange = H := by
  refine Subset.antisymm exch.reg_sub fun z hz => ⟨xch z, xch_mem hz, xch_xch hz⟩

theorem reg_pocket {p : Pocket} {c : Curve} (hp : p.ofChord c) : reg (p.chart ∘ exchange) = points p.dom := by
  rw [reg_comp exch, reg_exch]
  exact (N4_5J.pocket_facts hp).2.2.2.1

/-- Everything extends to the closures. -/
theorem image_cl (h : Cht F) : F '' closure half = closure (F '' half) :=
  Subset.antisymm h.cont.image_closure
    (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn h.cont).isClosed)

/-- A point of the closed image which lies in the open image comes from an inner point. -/
theorem mem_of_cl (h : Cht F) {w : Sph} (hw : w ∈ closure half) {z : Sph} (hz : z ∈ half) (e : F w = F z) : w ∈ half :=
  h.inj hw (subset_closure hz) e ▸ hz

/-- Points of the closed half-plane on the rim go to the rim of the image. -/
theorem rim (h : Cht F) {w : Sph} (hw : w ∈ closure half) (hn : w ∉ half) : F w ∈ frontier (F '' half) := by
  have ho : IsOpen (F '' half) := by
    rw [← h.pt_reg]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h.isOpen_reg
  rw [ho.frontier_eq]
  refine ⟨h.image_cl ▸ mem_image_of_mem _ hw, ?_⟩
  rintro ⟨z, hz, e⟩
  exact hn (h.mem_of_cl hw hz e.symm)

end Cht

/-- The field read in a chart. -/
def pul (F : SphereMap) : HField → HField := pullAdd hWin (localCoord F) (fun _ => 0)

theorem pul_comp {F G : SphereMap} (hF : Cht F) (hG : Cht G) (h : HField) : pul G (pul F h) = pul (F ∘ G) h := by
  unfold pul
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) hF.hol hF.coord_inj hF.coord_maps continuousOn_const hG.hol hG.coord_inj
    hG.coord_maps continuousOn_const]
  exact N21_2Fin.pullAdd_congr_window h (fun z hz => (hG.comp_coord hz).symm) fun _ _ => add_zero _

theorem pul_id (h : HField) : pul id h = h := by
  obtain ⟨P, -, h1, -, h3⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := localCoord id) (b := fun _ => 0)
    Cht.id.hol Cht.id.coord_inj Cht.id.coord_maps continuousOn_const
  refine N25_2.fld_ext fun φ => ?_
  have h4 : P φ = φ := DFunLike.ext _ _ fun z => by
    by_cases hz : z ∈ H
    · have h5 := h3 φ z hz
      have h6 : deriv (localCoord id) z = 1 := deriv_id z
      rw [h6] at h5
      show P φ (localCoord id z) = _
      simpa using h5
    · have e : ∀ ψ : HTest, ψ z = 0 := fun ψ => image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
      rw [e, e]
  show pullAdd hWin (localCoord id) (fun _ => 0) h φ = h φ
  rw [h1, h4]; simp

theorem turn_eq : turn = pul exchange := rfl

theorem inPocket_pul (p : Pocket) (h : HField) : p.inPocket 4 h = pul p.chart h := by
  unfold Pocket.inPocket coordField pul
  congr 1
  funext z
  rw [Ty.chi_four]; ring

theorem turn_pocket {p : Pocket} {c : Curve} (hp : p.ofChord c) (h : HField) : turn (p.inPocket 4 h) = pul (p.chart ∘ exchange) h := by
  rw [inPocket_pul, turn_eq, pul_comp (.pocket hp) .exch]

/-- **Pairing in a chart.** -/
theorem pul_rule {F : SphereMap} (hF : Cht F) : ∃ P : HTest → HTest, (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ reg F) ∧
    (∀ (h : HField) (φ : HTest), pul F h φ = h (P φ)) ∧ (∀ (a : ℂ → ℝ) (φ : HTest), ∫ y, a y * P φ y = ∫ z, a (localCoord F z) * φ z) ∧
      ∀ (φ : HTest), ∀ z ∈ H, P φ (localCoord F z) * ‖deriv (localCoord F) z‖ ^ 2 = φ z := by
  obtain ⟨P, h0, h1, h2, h3⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := localCoord F) (b := fun _ => 0)
    hF.hol hF.coord_inj hF.coord_maps continuousOn_const
  refine ⟨P, h0, fun h φ => ?_, h2, h3⟩
  show pullAdd hWin (localCoord F) (fun _ => 0) h φ = _
  rw [h1]; simp

end CriticalFK.P210
