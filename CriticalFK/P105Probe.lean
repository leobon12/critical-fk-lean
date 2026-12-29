import CriticalFK.P105Map
import CriticalFK.P105Side
import CriticalFK.P112Parent

/-! P105: the features of a cut do not depend on the probe in the cut region. -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding H cayley
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open P106 (Gen drv dom)
open S04 (DiskAut autMap cayley uncayley)

/-- The probe `q` lies in a region which is cut off. -/
structure IsCut (h : S04.StripField) (g : Geometry) (q : ℂ) : Prop where
  disk : q ∈ IGBlueprint.D
  fin : birthTime (fieldParent h) g q < ⊤
  mem : q ∈ bornRegion (fieldParent h) g q
  ne : bornRegion (fieldParent h) g q ≠ targetComponent (fieldParent h) g (birthTime (fieldParent h) g q).toNNReal

/-- The time of the cut. -/
def bt (h : S04.StripField) (g : Geometry) (q : ℂ) : ℝ≥0 := (birthTime (fieldParent h) g q).toNNReal

variable {h : S04.StripField} {g : Geometry} {q r : ℂ}

theorem uncayley_cayley' {w : ℂ} (hw : 0 ≤ w.im) : uncayley (cayley w) = w := P101.uncayley_cayley hw

theorem uncayley_H (hq : q ∈ IGBlueprint.D) : uncayley q ∈ H ∧ cayley (uncayley q) = q := by
  obtain ⟨w, hw, rfl⟩ := mem_ball_im hq
  rw [uncayley_cayley' (show 0 < w.im from hw).le]
  exact ⟨hw, rfl⟩

theorem target_comp (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) :
    IsComp (complementAt (fieldParent h) g s) (targetComponent (fieldParent h) g s) := by
  rw [P106.target_eq h hg]; exact P106.dom_image_comp h hg s

theorem mem_target_iff (h : S04.StripField) (hg : Gen g) (hq : q ∈ IGBlueprint.D) (s : ℝ≥0) :
    q ∈ targetComponent (fieldParent h) g s ↔ uncayley q ∉ fwdHull (drv g) s := by
  rw [P106.target_eq h hg]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [uncayley_cayley' (show 0 < w.im from hw.1).le]
    exact hw.2
  · intro k
    exact ⟨_, ⟨(uncayley_H hq).1, k⟩, (uncayley_H hq).2⟩

namespace IsCut
variable (k : IsCut h g q)
include k

theorem coe_bt : ((bt h g q : ℝ≥0) : ℝ≥0∞) = birthTime (fieldParent h) g q := ENNReal.coe_toNNReal k.fin.ne

theorem comp : IsComp (complementAt (fieldParent h) g (bt h g q)) (bornRegion (fieldParent h) g q) :=
  ⟨q, connectedComponentIn_subset _ _ k.mem, rfl⟩

theorem late (hg : Gen g) (hr : r ∈ bornRegion (fieldParent h) g q) : r ∉ targetComponent (fieldParent h) g (bt h g q) :=
  fun hr' => k.ne (P112.comp_eq k.comp (target_comp h hg _) hr hr')

theorem early (hg : Gen g) {t : ℝ≥0} (ht : t < bt h g q) : bornRegion (fieldParent h) g q ⊆ targetComponent (fieldParent h) g t := by
  have h1 : q ∈ targetComponent (fieldParent h) g t := by
    by_contra hq
    have : birthTime (fieldParent h) g q ≤ t := iInf_le_of_le ⟨t, hq⟩ le_rfl
    rw [← k.coe_bt] at this
    exact not_lt.2 (ENNReal.coe_le_coe.1 this) ht
  refine P112.comp_max (target_comp h hg t) (P112.comp_conn k.comp) ((P112.comp_sub k.comp).trans ?_) k.mem h1
  exact sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right ht.le))

theorem birth_eq (hg : Gen g) (hr : r ∈ bornRegion (fieldParent h) g q) :
    birthTime (fieldParent h) g r = birthTime (fieldParent h) g q := by
  rw [← k.coe_bt]
  refine le_antisymm (iInf_le_of_le ⟨_, k.late hg hr⟩ le_rfl) (le_iInf fun t => ?_)
  refine ENNReal.coe_le_coe.2 (not_lt.1 fun ht => t.2 (k.early hg ht hr))

theorem bt_eq (hg : Gen g) (hr : r ∈ bornRegion (fieldParent h) g q) : bt h g r = bt h g q :=
  congrArg ENNReal.toNNReal (k.birth_eq hg hr)

theorem born_eq (hg : Gen g) (hr : r ∈ bornRegion (fieldParent h) g q) :
    bornRegion (fieldParent h) g r = bornRegion (fieldParent h) g q := by
  show connectedComponentIn (complementAt (fieldParent h) g (bt h g r)) r = _
  rw [k.bt_eq hg hr]
  exact (connectedComponentIn_eq hr).symm

theorem sub_disk : bornRegion (fieldParent h) g q ⊆ IGBlueprint.D := (P112.comp_sub k.comp).trans sdiff_subset

/-- Every point of the region is a probe of the same cut. -/
theorem other (hg : Gen g) (hr : r ∈ bornRegion (fieldParent h) g q) : IsCut h g r where
  disk := k.sub_disk hr
  fin := by rw [k.birth_eq hg hr]; exact k.fin
  mem := by rw [k.born_eq hg hr]; exact hr
  ne := by rw [k.born_eq hg hr, k.birth_eq hg hr]; exact k.ne

theorem pos (hg : Gen g) : 0 < bt h g q := by
  refine pos_iff_ne_zero.2 fun h0 => k.late hg k.mem ?_
  rw [h0, mem_target_iff h hg k.disk, NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty hg.drv_cont]
  exact notMem_empty _

/-- The cut region in the half-plane. -/
theorem cutOff (hg : Gen g) : CutOff (drv g) (fun t => g.full t.toNNReal) (bt h g q) (uncayley '' bornRegion (fieldParent h) g q) := by
  set U := bornRegion (fieldParent h) g q with hU
  have hUD := k.sub_disk
  have himg : (fun t : ℝ => g.full t.toNNReal) '' Icc 0 (bt h g q : ℝ) = g.full '' Icc 0 (bt h g q) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2, ht.2⟩, by simp⟩
  have hmem : ∀ z ∈ H, (z ∈ uncayley '' U ↔ cayley z ∈ U) := fun z hz => by
    constructor
    · rintro ⟨w, hw, rfl⟩; rwa [(uncayley_H (hUD hw)).2]
    · exact fun hw => ⟨_, hw, uncayley_cayley' (show 0 < z.im from hz).le⟩
  have hH : uncayley '' U ⊆ H := by rintro _ ⟨w, hw, rfl⟩; exact (uncayley_H (hUD hw)).1
  have hset : uncayley '' U = H ∩ cayley ⁻¹' U := by
    ext z
    exact ⟨fun hz => ⟨hH hz, (hmem z (hH hz)).1 hz⟩, fun hz => (hmem z hz.1).2 hz.2⟩
  have hcp : complementAt (fieldParent h) g (bt h g q) = cayley '' (H \ g.full '' Icc 0 (bt h g q)) := P106.compl_image h hg.tame _
  have hUo : IsOpen U := by
    refine P112.comp_open (IsCompact.isClosed ?_) k.comp
    exact isCompact_Icc.image (P103.parentTrace_continuous _ hg.tame)
  refine ⟨(P112.comp_conn k.comp).image _ (P106.uncayley_cont.mono hUD), ?_, hH, fun z hz hzH hzn => ?_, ?_, ?_, ?_⟩
  · rw [hset]
    exact P106.cayley_cont.isOpen_inter_preimage QuantumZipper.isOpen_H hUo
  · rw [himg] at hzn
    have h1 : cayley z ∈ complementAt (fieldParent h) g (bt h g q) := by rw [hcp]; exact mem_image_of_mem _ ⟨hzH, hzn⟩
    have h2 : cayley z ∈ closure U := by
      have hc := (P106.cayley_cont z hzH).mono hH
      refine closure_mono ?_ (hc.mem_closure_image hz)
      rintro _ ⟨x, hx, rfl⟩
      exact (hmem x (hH hx)).1 hx
    have h3 : IsPreconnected (insert (cayley z) U) := (P112.comp_conn k.comp).subset_closure (subset_insert _ _)
      (insert_subset h2 subset_closure)
    refine (hmem z hzH).2 (P112.comp_max k.comp h3 (insert_subset h1 (P112.comp_sub k.comp)) (mem_insert_of_mem _ k.mem) k.mem (mem_insert _ _))
  · rintro _ ⟨w, hw, rfl⟩ hn
    rw [himg] at hn
    have h1 := P112.comp_sub k.comp hw
    rw [show IGBlueprint.D \ _ = complementAt (fieldParent h) g (bt h g q) from rfl, hcp] at h1
    obtain ⟨v, hv, rfl⟩ := h1
    rw [uncayley_cayley' (show 0 < v.im from hv.1).le] at hn
    exact hv.2 hn
  · rintro _ ⟨w, hw, rfl⟩
    by_contra hn
    exact k.late hg hw ((mem_target_iff h hg (hUD hw) _).2 hn)
  · intro u hu hus
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hn
    have h1 := (mem_target_iff h hg (hUD hw) ⟨u, hu⟩).1 (k.early hg (show (⟨u, hu⟩ : ℝ≥0) < bt h g q from hus) hw)
    exact h1 hn

end IsCut

theorem inverse_probe (h : S04.StripField) (hq : q ∈ IGBlueprint.D) :
    value (IGBlueprint.InverseOn (parentChart (fieldParent h)) half (pt q)) = uncayley q := by
  obtain ⟨w, hw, rfl⟩ := mem_ball_im hq
  rw [uncayley_cayley' (show 0 < w.im from hw).le]
  have hE : Extended (parentChart (fieldParent h)) half disc := by
    have hm : P101.mid (fieldParent h).1.2 (fieldParent h).2 = Complex.I := P106.mid_strip
    have hg := P110.moS_chart (x := (-1 : ℂ)) (by simp) (m := Complex.I) (by simp) (by simp)
    have H : ∃ f : SphereMap, ChordChart f disc (pt (fieldParent h).1.2) (pt (fieldParent h).2) ∧
        f (realPt 1) = pt (S04.circleFrom (fieldParent h).1.2 (S04.turn (fieldParent h).1.2 (fieldParent h).2 / 2)) := by
      by_contra hno
      have e : parentChart (fieldParent h) = id := dite_eq_right hno
      have h1 := P106.chart_half h (z := 2 * Complex.I) (by simp)
      have h2 := P106.chart_half h (z := 0) (by simp)
      rw [e] at h2
      have h3 : (0 : ℂ) = cayley 0 := h2
      unfold cayley at h3
      simp at h3
    have hp : parentChart (fieldParent h) = H.choose := dite_eq_left H
    rw [hp]; exact H.choose_spec.1.1
  have hv := P106.chart_half h (show 0 ≤ w.im from (show 0 < w.im from hw).le)
  have hwh : pt w ∈ half := mem_image_of_mem _ hw
  obtain ⟨v, hv1, hv2⟩ := hE.1.2.2.1.mapsTo hwh
  have e : parentChart (fieldParent h) (pt w) = pt (cayley w) := by
    rw [← hv2] at hv ⊢
    exact congrArg pt hv
  have hx : ∃ x, x ∈ half ∧ parentChart (fieldParent h) x = pt (cayley w) := ⟨pt w, hwh, e⟩
  have h1 := Classical.epsilon_spec hx
  have h2 : IGBlueprint.InverseOn (parentChart (fieldParent h)) half (pt (cayley w)) = pt w :=
    hE.1.2.2.1.injOn h1.1 hwh (h1.2.trans e.symm)
  rw [h2]
  rfl

open Classical in
theorem side_eq (h : S04.StripField) (g : Geometry) (hq : q ∈ IGBlueprint.D) : birthSide (fieldParent h) g q =
    if k : ∃ n a, g.excursion n = some (a, bt h g q) then
      decide (g.driver ((S05.startOf g k + bt h g q) / 2) - g.force ((S05.startOf g k + bt h g q) / 2) < 0)
    else decide (∀ᶠ u : ℝ in 𝓝[<] (bt h g q : ℝ), (fwdMap (drv g) u (uncayley q)).re < 0) := by
  unfold birthSide
  simp only [inverse_probe h hq]
  by_cases k : ∃ n a, g.excursion n = some (a, bt h g q)
  · rw [dite_eq_left k]
    exact dite_eq_left k
  · rw [dite_eq_right k]
    refine (dite_eq_right k).trans ?_
    rfl

/-- The side of a cut is the same for all probes of the region. -/
theorem IsCut.side_eq (k : IsCut h g q) (hg : Gen g) (hr : r ∈ bornRegion (fieldParent h) g q) :
    birthSide (fieldParent h) g r = birthSide (fieldParent h) g q := by
  have k' := k.other hg hr
  have e := k.bt_eq hg hr
  rw [P105.side_eq h g k'.disk, P105.side_eq h g k.disk, e]
  have hs := CutOff.side (InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hg.gen) hg.drv_cont hg.drv_zero (k.pos hg) (k.cutOff hg)
    (mem_image_of_mem uncayley hr) (mem_image_of_mem uncayley k.mem)
  split_ifs with h1
  · rfl
  · exact decide_eq_decide.2 hs

end CriticalFK.P105
