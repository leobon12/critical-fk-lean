import CriticalFK.P2242Sweep
import CriticalFK.P2133Plan
import CriticalFK.P2129Touch
import CriticalFK.P2044
import CriticalFK.P1630Defs

/-! P2242: **`P2133.Gap5`**: on the rims of a sweep, places which are near each other are drawn near each other, for almost every sample. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2242
open I01 P1856 P2051 P2129 P2133

/-- One rim: heights are read from positions; position 0 is the active slot, a neighbour of the highest label. -/
theorem labels_close {S : Scene} {z w : PeelState S.map} (hw : w.Valid) (hl : P659.Located w.disk) {s : F14.Side} {η κ R : ℝ} (hη : S.Fine η) (hκ : 0 ≤ κ)
    (hcl : ∀ (y y' v v' : ℕ), y ≤ y' → (y' : ℝ) - y ≤ R → (w.frame.sideList s)[y]? = some v → (w.frame.sideList s)[y']? = some v' → v ∉ z.disk.boundary →
      ∀ q ∈ S.real.placement '' Lab S.map v, ∀ q' ∈ S.real.placement '' Lab S.map v', dist q q' ≤ κ)
    {v v' p p' : ℕ} (h : (v,p) ∈ sideLabels w.frame s) (h' : (v',p') ∈ sideLabels w.frame s) (n' : v' ∉ z.disk.boundary) (hp : p ≤ p') (hd : (p' : ℝ) - p ≤ R) :
    ∀ q ∈ S.real.placement '' Lab S.map v, ∀ q' ∈ S.real.placement '' Lab S.map v', dist q q' ≤ κ + 2 * η := by
  intro q hq q' hq'
  have h2η : 0 ≤ 2 * η := dist_nonneg.trans (lab_small hη v q hq q hq)
  rcases P1647.mem_sideLabels.1 h' with ⟨rfl, rfl⟩ | ⟨y', e', g'⟩
  · obtain rfl : p = 0 := by omega
    rcases P1647.mem_sideLabels.1 h with ⟨-, rfl⟩ | ⟨y, e, g⟩
    · linarith [lab_small hη _ q hq q' hq']
    · have := (List.getElem?_eq_some_iff.1 g).1; omega
  · have l' := (List.getElem?_eq_some_iff.1 g').1
    rcases P1647.mem_sideLabels.1 h with ⟨rfl, rfl⟩ | ⟨y, e, g⟩
    · have gt := List.getElem?_eq_getElem (l := w.frame.sideList s) (show (w.frame.sideList s).length - 1 < _ by omega)
      obtain ⟨r, r1, r2⟩ := touch_lab (next_touch hw hl (s := s) (y := (w.frame.sideList s).length - 1) (v := w.frame.active)
        (by rw [List.getElem?_append_left (by omega)]; exact gt) (by rw [Nat.sub_add_cancel (by omega)]; simp))
      have a1 := hcl y' _ _ _ (by omega) (by
        have : (((w.frame.sideList s).length - 1 : ℕ) : ℝ) ≤ y' + p' := by exact_mod_cast (show (w.frame.sideList s).length - 1 ≤ y' + p' by omega)
        push_cast at hd; linarith) g' gt n' q' hq' r r1
      have a2 := lab_small hη _ r r2 q hq
      rw [dist_comm]
      linarith [dist_triangle q' r q]
    · have a1 := hcl y' y _ _ (by omega) (by
        have h1 : (y : ℝ) + p = y' + p' := by exact_mod_cast e.trans e'.symm
        linarith) g' g n' q' hq' q hq
      rw [dist_comm]; linarith

theorem rim_sweep {S : Scene} {k i b t u} (H : Num S k i (.sweep b t u)) (y : ℕ) : rim S k y = port S k true y := by
  rw [H.ports, rim_eq, H.piece]
  simp only [Option.map_some, Option.getD_some, rimOf, P865.request_eq, ite_true]

theorem spot_lab {S : Scene} {a : Spot} {T} (h : S.flag a = some T) : S.spot a ⊆ S.real.placement '' Lab S.map (label S T) := by
  unfold Scene.spot
  rw [h]
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, ⟨T, rfl, hp⟩, rfl⟩

theorem extr_of {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : P1630.Extr p := by
  cases κ with
  | free => exact .inl hp
  | unit n => exact .inr ⟨n, hp⟩

/-- **`P2133.Gap5`.** -/
theorem Gap5_of : CriticalFK.P2133.Gap5 := by
  intro hB C k b t u hq κ hκ
  obtain ⟨h1, h3, -⟩ := hB
  obtain ⟨i, hi1, hi2⟩ := Option.bind_eq_some_iff.1 hq
  have hMk := P599.marked_of_surface C.kind C.x C.blocks.1
  obtain ⟨hp, hm⟩ := P1469.extraction_of hMk
  have := P599.Cut.markLaw_sfinite
  refine (ae_allCharts _ _ _).2 fun bound => ?_
  have hS := P2046.case_stable C bound
  filter_upwards [ae_restrict_of_ae (P1644.set3_ae h1 h3 hp hm), ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (extr_of hMk).mesh),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (K14.mesh_ae hMk)), P2127.stage_bit C _, ae_restrict_mem₀ hS.null] with s S hM hf hb hs
  obtain ⟨δ, hδ, hun⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2044.view C s.1).continuous) κ hκ
  have hA : eventuallyAdmissible C.x.primary s.1 C.c.key.requests s.2 := hs.mono fun j hj => hj.2.1
  choose ρ hρ hcl using fun s' => side_close S hM.1 hM.2.2.1 hb C.c C.b hA hi2 s' (show 0 < δ / 4 by positivity)
  refine ⟨min (ρ .left) (ρ .right), lt_min (hρ _) (hρ _), ?_⟩
  have : Finite F14.Side := Finite.of_surjective (fun b : Bool => if b then F14.Side.left else .right) fun s' => by
    cases s'
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  filter_upwards [Filter.eventually_all.2 hcl, hs, hf (δ / 8) (by positivity), S.ready.base.scale.eventually_ge_atTop 0] with j hcl' hj hfj hP
  have hF : (C.scene j s).Fit := ⟨⟨C.sep, hb j⟩, hj.2⟩
  have H : Num (C.scene j s) k i (.sweep b t u) := ⟨hi1, hi2⟩
  obtain ⟨z, w, W⟩ := H.swept hF
  let R : Scene := ⟨C.c, C.b, ⟨C.x.primary.finite j s.1, C.x.primary.scale j, s.2, C.x.primary.placement s.1 j⟩⟩
  have hη : R.Fine (δ / 8) := by
    rintro T _ ⟨_, ⟨q, rfl⟩, rfl⟩ _ ⟨_, ⟨q', rfl⟩, rfl⟩
    exact (hfj T q q').le
  have key : ∀ y v v' p p', (v,p) ∈ port (C.scene j s) k true y → (v',p') ∈ port (C.scene j s) k true y → p ≤ p' → (p' : ℝ) - p ≤ min (ρ .left) (ρ .right) * C.x.primary.scale j →
      ∀ q ∈ R.real.placement '' Lab R.map v, ∀ q' ∈ R.real.placement '' Lab R.map v', dist q q' < δ := by
    intro y v v' p p' hv hv' hle hd q hq q' hq'
    rw [W.out] at hv hv'
    have := labels_close (S := R) (z := z) (w := w) (W.alive.valid W.after) (state_located hF W.after) hη (show 0 ≤ δ / 4 by positivity)
      (hcl' (P1793.sd y) z w W.before W.after) hv.2.1 hv'.2.1 hv'.2.2 hle (hd.trans (mul_le_mul_of_nonneg_right (by cases P1793.sd y <;> simp) hP)) q hq q' hq'
    linarith
  rintro a a' y p p' ha ha' ⟨T, hT, hr⟩ ⟨T', hT', hr'⟩ hd x hx x' hx'
  rw [ha, rim_sweep H] at hr
  rw [ha', rim_sweep H] at hr'
  obtain ⟨q, hq, rfl⟩ := spot_lab hT hx
  obtain ⟨q', hq', rfl⟩ := spot_lab hT' hx'
  refine (hun (a := C.x.primary.placement s.1 j q) (b := C.x.primary.placement s.1 j q') ?_).le
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  rcases le_total p p' with h | h
  · exact key y _ _ p p' hr hr' h (by change -(_ * C.x.primary.scale j) ≤ _ at d1; linarith) _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  · rw [dist_comm]
    exact key y _ _ p' p hr' hr h d2 _ ⟨q', hq', rfl⟩ _ ⟨q, hq, rfl⟩

end CriticalFK.P2242
#check (CriticalFK.P2242.Gap5_of : CriticalFK.P2133.Gap5)
#print axioms CriticalFK.P2242.Gap5_of
