import CriticalFK.P2085Pair
import CriticalFK.P1990Plan
import CriticalFK.P1992
import CriticalFK.P1964Walls

/-! P2085: **`P1990.Gap3`, lengths on the rims of mates.** `ok_ae`: almost every base of a surface of any kind is `Ok`. `rims_of`: for two such bases with moved fields everything holds, for all callers at once. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2085
open S10 S11 P1990 P701 P1622 P1998 K13 P1018 I01
open P598 (Inside)
open P1897 (bk af)

variable {z a : ℂ} {ha : a ≠ 0} {e e' : Stand}

/-- **Almost every base.** -/
theorem ok_ae (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) (ha : a ≠ 0) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) : ∀ᵐ e ∂standLaw x q, Ok z a ha e := by
  have hF := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.cle H.six.1)
  have := hq.markov
  have := K13.surface_finite hx
  have := joint_prob (q := q) H.cle H.six hx
  refine P192.ae_map_push stand_measurable ?_
  have h1 := K13.surface_onSphere hx
  have h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Realizes r.1 r.2 ∧ (∀ n, Met r.2.1 n → P223.GoodDisk (quantum r.2.1 n).disk) ∧ P209.Nice r.2.1.1.1 ∧
      SameSystem (mapSystem (P1917.aff z a ha).symm (walls false r.2.1.1.1)) (walls false (P1915.pull z a r.2.1.1.1)) :=
    hq.shown.and ((P1860.disks_ae hq).and ((P1853.field_nice H.cle H.six h1 hq).and
      (P1853.field_ae (R := fun J => SameSystem (mapSystem (P1917.aff z a ha).symm (walls false J)) (walls false (P1915.pull z a J))) H.cle H.six (P1915.pull_walls H M z ha) h1 hq)))
  filter_upwards [P1992.lower hF hx hq (p := fun r => Realizes r.1 r.2 ∧ (∀ n, Met r.2.1 n → P223.GoodDisk (quantum r.2.1 n).disk) ∧ P209.Nice r.2.1.1.1 ∧
      SameSystem (mapSystem (P1917.aff z a ha).symm (walls false r.2.1.1.1)) (walls false (P1915.pull z a r.2.1.1.1))) h] with r ⟨b, c, d, f⟩
  obtain ⟨R, c1, c2, -⟩ := b.central
  obtain ⟨V, hV, -⟩ := b.tour
  exact ⟨b.real, b.charts, c, ⟨R, c1, c2⟩, hV.roots true, d, f⟩

/-- One pair of callers with one domain. -/
theorem rim_of (h : Ok z a ha e) (h' : Ok z a ha e') {t : ℝ} (ht : 0 < t) {U : Window} {S : Finset ℂ} {ρ : ℝ} (hS : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ))
    (hF : MovedFields t z a U S ρ (e.1,e'.1)) {k k' : ℕ} (m : Met (withBase e.2) k) (m' : Met (withBase e'.2) k')
    (hD : (K13.caller (withBase e'.2) k').node.domain = bk z a (K13.caller (withBase e.2) k).node.domain) :
    TwinRim t z a U S ρ (lengthOn e.2 k) (lengthOn e'.2 k') := by
  obtain ⟨-, f, hf, hL⟩ := hF
  have p : (quantum (withBase e.2) k).Pulls 2 e.2.2.1 (S05.unitField 2 (quantum (withBase e.2) k).disk) := (h.charts k m).2.2
  have p' : (quantum (withBase e'.2) k').Pulls 2 e'.2.2.1 (S05.unitField 2 (quantum (withBase e'.2) k').disk) := (h'.charts k' m').2.2
  rw [h.real] at p
  rw [h'.real] at p'
  exact twin_rim ht ha hS (h.fits m) (hD ▸ h'.fits m') p p' hf hL (h.disks k m) (h'.disks k' m')

/-- A caller inside O has its rim in U. -/
theorem inner_of (h : Ok z a ha e) (h' : Ok z a ha e') {U O : Window} (hO : Inside O U) {k k' : ℕ} (m : Met (withBase e.2) k) (m' : Met (withBase e'.2) k')
    (hD : (K13.caller (withBase e'.2) k').node.domain = bk z a (K13.caller (withBase e.2) k).node.domain) (hi : InternalCaller (P598.caller (withBase e.2) k) (points (seen z a O))) :
    lengthOn e.2 k (onSphere (seen z a U))ᶜ = 0 ∧ lengthOn e'.2 k' (affineSphere z a ⁻¹' onSphere (seen z a U))ᶜ = 0 := by
  have i := inside_seen (z := z) ha hO
  have cl : ∀ {V : Window}, IsCompact (closure (points V)) → IsClosed (pt '' closure (points V)) := fun hV => (hV.image OnePoint.continuous_coe).isClosed
  have d : onSphere (K13.caller (withBase e.2) k).node.domain ⊆ onSphere (seen z a O) := image_mono (subset_closure.trans hi)
  have eU : affineSphere z a ⁻¹' onSphere (seen z a U) = onSphere U := Set.ext fun w => aff_mem ha U w
  constructor
  · exact lng_closure (h.fits m) (h.disks k m) (cl i.1) (d.trans (image_mono subset_closure)) (meas_onSphere _) (image_mono i.2)
  · rw [eU]
    refine lng_closure (h'.fits m') (h'.disks k' m') (cl hO.1) ?_ (meas_onSphere _) (image_mono hO.2)
    rw [hD]
    rintro _ ⟨w, hw, rfl⟩
    exact image_mono subset_closure ((aff_mem ha O (pt w)).1 (d ⟨af z a w, hw, rfl⟩))

/-- **`P1990.Gap3`** from named earlier steps: signs of the walls, CLE4 on the sphere, the local field, and the critical map (invariance of the walls under similarities). -/
theorem Gap3_of (h1 : CriticalFK.S43.U6_1a_signs) (h2 : CriticalFK.S02.CLE4SphereLaw) (h3 : CriticalFK.S10.P6_1) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh)
    (m3 : CriticalFK.S44.Q13_transport) (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) (m6 : CriticalFK.S44.Q13_loops)
    (m7 : CriticalFK.S44.Q13_dense) : CriticalFK.P1990.Gap3 := by
  have H := P1964.inputs h1 h2 h3
  have M : P1758.MapInputs := ⟨m1, m2, m3, m4, m5, m6, m7⟩
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ ht _ q q' hq hq' z a S ha U ρ _ hS Θ hΘ hF hP
  filter_upwards [hF, hP, hΘ.fst_ae (ok_ae H M z ha hx.1 hq), hΘ.snd_ae (ok_ae H M z ha hy.1 hq')] with u f p o o'
  refine ⟨rim_of o o' ht hS f o.root.1 o'.root.1 (dom_roots o o' p), fun k k' hm => ?_⟩
  obtain ⟨m', hD⟩ := dom_mates o o' p hm
  exact ⟨rim_of o o' ht hS f hm.1 m' hD, fun O hO hi => inner_of o o' hO hm.1 m' hD hi⟩

end CriticalFK.P2085
#print axioms CriticalFK.P2085.Gap3_of
