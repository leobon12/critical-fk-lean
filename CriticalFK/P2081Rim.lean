import CriticalFK.P2081Circle
import CriticalFK.P1992Rim

/-! P2081, lengths. Two callers have the same closed disk (seen through the similarity) and their rims have an arc in U in common, where the real fields differ by the similarity and one constant. Then the lengths are proportional on this
arc (`length_on`, the local form of `P1992.rim_moved`), so parts between equal fractions are the same sets (`rim_parts`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2081
open S10 S11 K13 P231 P1832 P1853 P1864 P1855 P1551
open S04 (DiskAut autMap boundaryCircle boundaryLabel CircleLength)
open P1992 (Rimmed)
open P1480 (turnTo)

variable {r r' : Tour}

/-- **Lengths on a piece E of the rim which lies in U.** -/
theorem length_on (h : Rimmed r) (h' : Rimmed r') {z a : ℂ} (ha : a ≠ 0) {n n' : ℕ} (m : Met r.2.1 n) (m' : Met r'.2.1 n')
    (hR : region r' n' = P1917.aff z a ha ⁻¹' region r n) {U : Window} {τ : ℝ}
    (hL : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ))) {A : DiskAut}
    (hA : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, P1917.aff z a ha ((quantum r'.2.1 n').embed v) = (quantum r.2.1 n).embed (autMap A v))
    {E : Set ℂ} (mE : MeasurableSet E) (hE : E ⊆ boundaryCircle) (hU : ∀ v ∈ E, (quantum r.2.1 n).embed v ∈ P1917.aff z a ha '' onSphere U) :
    (rim r'.2.1 n').map (autMap A) E = ENNReal.ofReal (Real.exp τ) * rim r.2.1 n E := by
  have v := h.tour.charts.charts n m
  have v' := h'.tour.charts.charts n' m'
  have f := P231.fits_slot v
  have f' := P231.fits_slot v'
  have hD := P1992.region_domain h h' ha m m' hR
  have L : (((rim r'.2.1 n').map (quantum r'.2.1 n').embed).restrict (onSphere U)).map (P1917.aff z a ha) =
      ENNReal.ofReal (Real.exp τ) • ((rim r.2.1 n).map (quantum r.2.1 n).embed).restrict (P1917.aff z a ha '' onSphere U) := P1897.length_moved ha f f' hD τ v.2.2 v'.2.2 hL (h.disks n m) (h'.disks n' m')
  have o : rim r.2.1 n boundaryCircleᶜ = 0 := (h.tour.charts.disks n m).rim.1
  have o' : rim r'.2.1 n' boundaryCircleᶜ = 0 := (h'.tour.charts.disks n' m').rim.1
  have mq := (quantum r.2.1 n).continuous_embed.measurable
  have mq' := (quantum r'.2.1 n').continuous_embed.measurable
  have mf := (P1917.aff z a ha).continuous.measurable
  have hO : MeasurableSet (onSphere U) := (P223.open_on U).measurableSet
  have inj := P1863.embed_inj h.tour.charts m
  have inE : ∀ {w}, w ∈ E → w ∈ Metric.closedBall (0 : ℂ) 1 := fun hw => P1863.circle_closed (hE hw)
  have mT : MeasurableSet ((quantum r.2.1 n).embed '' E) := mE.image_of_continuousOn_injOn (quantum r.2.1 n).continuous_embed.continuousOn (inj.mono fun _ => inE)
  have e := congrArg (fun μ : Measure Sph => μ ((quantum r.2.1 n).embed '' E)) L
  simp only [Measure.smul_apply, smul_eq_mul] at e
  rw [Measure.map_apply mf mT, Measure.restrict_apply (mf mT), Measure.map_apply mq' ((mf mT).inter hO), Measure.restrict_apply mT,
    Measure.map_apply mq (mT.inter (by rw [Homeomorph.image_eq_preimage_symm]; exact (P1917.aff z a ha).symm.continuous.measurable hO))] at e
  rw [Measure.map_apply (P88.measurable_autMap A) mE]
  refine Eq.trans (measure_congr ?_) (e.trans (congrArg _ (measure_congr ?_)))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 o'] with x hx
    have hx : x ∈ boundaryCircle := not_not.1 hx
    have hb := hA x (P1863.circle_closed hx)
    refine propext ⟨fun k => ?_, fun k => ?_⟩
    · have k : autMap A x ∈ E := k
      refine ⟨?_, ?_⟩
      · show P1917.aff z a ha ((quantum r'.2.1 n').embed x) ∈ (quantum r.2.1 n).embed '' E
        rw [hb]; exact mem_image_of_mem _ k
      · obtain ⟨y, hy, ey⟩ := hU _ k
        rw [← hb] at ey
        exact (P1917.aff z a ha).injective ey ▸ hy
    · obtain ⟨⟨w, hw, ew⟩, -⟩ := k
      have ew : (quantum r.2.1 n).embed w = P1917.aff z a ha ((quantum r'.2.1 n').embed x) := ew
      rw [hb] at ew
      show autMap A x ∈ E
      exact inj (inE hw) (P1863.circle_closed (P88.autMap_circle A hx)) ew ▸ hw
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 o] with x hx
    have hx : x ∈ boundaryCircle := not_not.1 hx
    refine propext ⟨fun ⟨⟨w, hw, ew⟩, _⟩ => ?_, fun k => ⟨mem_image_of_mem _ k, hU x k⟩⟩
    exact inj (inE hw) (P1863.circle_closed hx) ew ▸ hw

/-- The rim of the caller n from the point x, by length, in the direction l. -/
def path (r : Tour) (n : ℕ) (x : ℂ) (l : Bool) (T : ℝ) : Sph := (quantum r.2.1 n).embed (boundaryLabel (rim r.2.1 n) x (turnTo l T))

/-- **Parts of a common arc.** -/
theorem rim_parts (h : Rimmed r) (h' : Rimmed r') {z a : ℂ} (ha : a ≠ 0) {n n' : ℕ} (m : Met r.2.1 n) (m' : Met r'.2.1 n')
    (hR : closure (region r' n') = P701.affineSphere z a ⁻¹' closure (region r n)) {O : Window} {τ : ℝ}
    (hL : restrictField O r'.2.1.1.2.1 = restrictField O (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    {x x' : ℂ} (hx : x ∈ boundaryCircle) (hx' : x' ∈ boundaryCircle) (l : Bool) {U W U' W' : ℝ} (h0 : 0 ≤ U) (h1 : U < W) (h2 : W ≤ 1) (hne : ¬(U = 0 ∧ W = 1))
    (h0' : 0 ≤ U') (h1' : U' < W') (h2' : W' ≤ 1) (hS : path r' n' x' l '' Icc U' W' = P701.affineSphere z a ⁻¹' (path r n x l '' Icc U W))
    (hO : path r' n' x' l '' Icc U' W' ⊆ onSphere O) (s t : ℚ) :
    (if P1867.cutAt U' W' s < P1867.cutAt U' W' (min t 1) ∧ P1867.cutAt U' W' s < 1 then path r' n' x' l '' Icc (P1867.cutAt U' W' s) (min (P1867.cutAt U' W' (min t 1)) 1) else ∅) =
      P701.affineSphere z a ⁻¹' if P1867.cutAt U W s < P1867.cutAt U W (min t 1) ∧ P1867.cutAt U W s < 1 then path r n x l '' Icc (P1867.cutAt U W s) (min (P1867.cutAt U W (min t 1)) 1) else ∅ := by
  have f := P231.fits_slot (h.tour.charts.charts n m)
  have f' := P231.fits_slot (h'.tour.charts.charts n' m')
  have eF : (P1917.aff z a ha : Sph → Sph) = P701.affineSphere z a := P1991.move_coe ha
  obtain ⟨A, hA⟩ := P2067.exists_change f f' ha hR
  rw [← eF] at hA hS hR ⊢
  set F := P1917.aff z a ha
  have back (T : Set Sph) : F ⁻¹' T = F.symm '' T := (F.symm.image_eq_preimage_symm T).symm
  have hreg : region r' n' = F ⁻¹' region r n := by
    have e1 : interior (closure (region r n)) = region r n := P2067.fits_regular f
    have e2 : interior (closure (region r' n')) = region r' n' := P2067.fits_regular f'
    rw [← e2, hR, ← F.preimage_interior, e1]
  obtain ⟨σ, hs, H⟩ := h.tour.length m
  obtain ⟨σ', hs', H'⟩ := h'.tour.length m'
  have hAx := P88.autMap_circle A hx'
  have H1 := P470.circle_map H' A
  have inj := P1863.embed_inj h.tour.charts m
  have circ (T : ℝ) : boundaryLabel (rim r.2.1 n) x T ∈ boundaryCircle := P91.label_mem _ hx T
  have circ' (T : ℝ) : boundaryLabel ((rim r'.2.1 n').map (autMap A)) (autMap A x') T ∈ boundaryCircle := P91.label_mem _ hAx T
  have go (T : ℝ) : F (path r' n' x' l T) = (quantum r.2.1 n).embed (boundaryLabel ((rim r'.2.1 n').map (autMap A)) (autMap A x') (turnTo l T)) := by
    rw [P2067.label_move hs' H' A hx']
    exact hA _ (P1863.circle_closed (P91.label_mem _ hx' _))
  -- the common arc on the circle
  have hJ : (fun T => boundaryLabel (rim r.2.1 n) x (turnTo l T)) '' Icc U W = (fun T => boundaryLabel ((rim r'.2.1 n').map (autMap A)) (autMap A x') (turnTo l T)) '' Icc U' W' := by
    have e : F '' (path r' n' x' l '' Icc U' W') = path r n x l '' Icc U W := by rw [hS]; exact image_preimage_eq _ F.surjective
    rw [image_image, image_congr fun T _ => go T] at e
    refine (inj.image_eq_image_iff ?_ ?_).1 (by rw [image_image, image_image]; exact e.symm)
    · rintro _ ⟨T, -, rfl⟩; exact P1863.circle_closed (circ _)
    · rintro _ ⟨T, -, rfl⟩; exact P1863.circle_closed (circ' _)
  have hc : ∀ E : Set ℂ, MeasurableSet E → E ⊆ (fun T => boundaryLabel (rim r.2.1 n) x (turnTo l T)) '' Icc U W →
      (rim r'.2.1 n').map (autMap A) E = ENNReal.ofReal (Real.exp τ) * rim r.2.1 n E := by
    intro E mE hE
    refine length_on h h' ha m m' hreg hL hA mE (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨T, -, rfl⟩ := hE hv; exact circ _
    · rw [hJ] at hE
      obtain ⟨T, hT, rfl⟩ := hE hv
      exact ⟨_, hO (mem_image_of_mem _ hT), go T⟩
  have aff := path_affine hs H hx hs' H1 hAx l h0 h1 h2 hne h0' h1' h2' hJ hc
  rw [part_same (f := F.symm ∘ path r n x l) h1 h2 h1' h2' (fun T hT => ?_) s t]
  · rw [back]
    split_ifs
    · rw [image_comp]
    · rw [image_empty]
  · show _ = F.symm _
    rw [F.eq_symm_apply, go, aff T hT]; rfl

end CriticalFK.P2081
#print axioms CriticalFK.P2081.rim_parts
