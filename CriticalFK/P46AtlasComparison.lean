import CriticalFK.P46MetricAtlas
import CriticalFK.P46DiskNeighborhood

/-! Rational chart comparisons determine every internal metric, including across cylinder ends. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 ST2

def DiskDominates {k : ℕ} (M : MetricRule) (H K : HMinusOne)
    (a b : Fin 3 → Fin k) (p : Fin k → ℂ) : Prop :=
  ∀ r s : P02.RationalDisk, GoodChartPair a b (P02.diskWindow r) (P02.diskWindow s) p →
    ∀ x y : P02.diskWindow s,
    ∀ hx : planeMap (finiteTransition a b p) x ∈ points (P02.diskWindow r),
    ∀ hy : planeMap (finiteTransition a b p) y ∈ points (P02.diskWindow r),
      metricRead M H (P02.diskWindow r)
        (⟨planeMap (finiteTransition a b p) x, hx⟩,
         ⟨planeMap (finiteTransition a b p) y, hy⟩) ≤
      metricRead M K (P02.diskWindow s) (x, y)

theorem atlas_chart_locally_le {k : ℕ} {M : MetricRule} {H K : HMinusOne}
    {Oa Ob U V : Window} (hA : InternalAtlas M H Oa) (hB : InternalAtlas M K Ob)
    (hUO : U ≤ Oa) (hVO : V ≤ Ob) (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    (hp : Function.Injective p) (hp0 : ∀ i, p i ≠ 0)
    (ψ : ℂ → ℂ) (hψ : MoT.Conf ψ V U)
    (he : ∀ z ∈ points V, finiteChart a p (pt (ψ z)) = finiteChart b p (pt z))
    (hmarks : ∀ z ∈ points U, ∀ i, finiteChart a p (pt z) ≠ pt (p i))
    (hdom : DiskDominates M H K a b p)
    (x : V) (hxinf : finiteChart b p (pt x) ≠ pole) (hx0 : finiteChart b p (pt x) ≠ pt 0) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      metricRead M H U (⟨ψ y, hψ.maps y.2⟩, ⟨ψ z, hψ.maps z.2⟩) ≤
        restrictDistance hVO (metricRead M K Ob) (y, z) := by
  obtain ⟨r, s, _, _, hxs, hRU, hSV, hg⟩ :=
    rational_chart_neighborhood a b p hp hp0 U V ψ hψ.maps he hmarks x.2 hxinf hx0
  have hrU : P02.diskWindow r ≤ U := fun z hz => hRU (Metric.ball_subset_closedBall hz)
  have hsV : P02.diskWindow s ≤ V := fun z hz => hSV (Metric.ball_subset_closedBall hz)
  have hsO : P02.diskWindow s ≤ Ob := hsV.trans hVO
  have hψr (z : ℂ) (hz : z ∈ points (P02.diskWindow s)) : ψ z ∈ points (P02.diskWindow r) := by
    obtain ⟨w, hw, hw'⟩ := hg.2.2.2 (subset_closure hz)
    change pt w = finiteTransition a b p (pt z) at hw'
    rw [transition_pt_of_relation a b p (he z (hsV hz))] at hw'
    exact OnePoint.coe_injective hw' ▸ hw
  obtain ⟨N, hn, _, hnE⟩ := internalDistance_locally_eq _ hB.1
    {z | z.1 ∈ points (P02.diskWindow s)}
    ((P02.diskWindow s).isOpen.preimage continuous_subtype_val)
    (windowInclusion hVO x) hxs
  refine ⟨{y : V | y.1 ∈ points (P02.diskWindow s)} ∩ windowInclusion hVO ⁻¹' N,
    inter_mem (((P02.diskWindow s).isOpen.preimage continuous_subtype_val).mem_nhds hxs)
      ((windowInclusion hVO).continuous.continuousAt.preimage_mem_nhds hn), ?_⟩
  intro y hy z hz
  let y' : P02.diskWindow s := ⟨y.1, hy.1⟩
  let z' : P02.diskWindow s := ⟨z.1, hz.1⟩
  have hty := planeTransition_of_relation a b p (he y y.2)
  have htz := planeTransition_of_relation a b p (he z z.2)
  have hcomp : metricRead M H (P02.diskWindow r)
      (⟨ψ y, hψr y hy.1⟩, ⟨ψ z, hψr z hz.1⟩) ≤
        metricRead M K (P02.diskWindow s) (y', z') := by
    have H := hdom r s hg y' z' (by simpa only [y', hty] using hψr y hy.1)
      (by simpa only [z', htz] using hψr z hz.1)
    simpa only [y', z', hty, htz] using H
  calc
    _ ≤ metricRead M H (P02.diskWindow r)
        (⟨ψ y, hψr y hy.1⟩, ⟨ψ z, hψr z hz.1⟩) :=
      atlas_mono hA hUO hrU _ _
    _ ≤ metricRead M K (P02.diskWindow s) (y', z') := hcomp
    _ = _ := (hB.2 (P02.diskWindow s) hsO y' z').trans (hnE _ hy.2 _ hz.2)

theorem atlas_chart_le {k : ℕ} {M : MetricRule} {H K : HMinusOne}
    {Oa Ob U V : Window} (hA : InternalAtlas M H Oa) (hB : InternalAtlas M K Ob)
    (hUO : U ≤ Oa) (hVO : V ≤ Ob) (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    (hp : Function.Injective p) (hp0 : ∀ i, p i ≠ 0)
    (ψ : ℂ → ℂ) (hψ : MoT.Conf ψ V U)
    (he : ∀ z ∈ points V, finiteChart a p (pt (ψ z)) = finiteChart b p (pt z))
    (hmarks : ∀ z ∈ points U, ∀ i, finiteChart a p (pt z) ≠ pt (p i))
    (hdom : DiskDominates M H K a b p) (x y : V) :
      metricRead M H U (⟨ψ x, hψ.maps x.2⟩, ⟨ψ y, hψ.maps y.2⟩) ≤
        metricRead M K V (x, y) := by
  let f : C(V, U) := ⟨fun z => ⟨ψ z, hψ.maps z.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp hψ.diff.continuousOn).subtype_mk _⟩
  let d : Distance V := (metricRead M H U).comp (f.prodMap f)
  let bad : Set V := (fun z : V => finiteChart b p (pt z)) ⁻¹' {pole, pt 0}
  have hbad : bad.Finite := (toFinite ({pole, pt 0} : Set Sphere)).preimage
    ((((finiteChart b p).injective.comp OnePoint.coe_injective).comp Subtype.val_injective).injOn)
  apply atlas_le_of_local_off_finite hB hVO d (fun z => atlas_self hA hUO _)
    (fun x y z => atlas_triangle hA hUO _ _ _) hbad.toFinset ?_ x y
  intro z hz
  have hz' : z ∉ bad := by simpa only [hbad.mem_toFinset] using hz
  have hzi : finiteChart b p (pt z) ≠ pole := fun he => hz' (Or.inl he)
  have hzz : finiteChart b p (pt z) ≠ pt 0 := fun he => hz' (Or.inr he)
  exact atlas_chart_locally_le hA hB hUO hVO a b p hp hp0 ψ hψ he hmarks hdom z hzi hzz


theorem atlas_chart_eq {k : ℕ} {M : MetricRule} {H K : HMinusOne}
    {Oa Ob U V : Window} (hA : InternalAtlas M H Oa) (hB : InternalAtlas M K Ob)
    (hUO : U ≤ Oa) (hVO : V ≤ Ob) (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    (hp : Function.Injective p) (hp0 : ∀ i, p i ≠ 0)
    (ψ : ℂ → ℂ) (hψ : MoT.ConfOnto ψ V U)
    (he : ∀ z ∈ points V, finiteChart a p (pt (ψ z)) = finiteChart b p (pt z))
    (hmarksA : ∀ z ∈ points U, ∀ i, finiteChart a p (pt z) ≠ pt (p i))
    (hmarksB : ∀ z ∈ points V, ∀ i, finiteChart b p (pt z) ≠ pt (p i))
    (hdom : DiskDominates M H K a b p) (hrev : DiskDominates M K H b a p)
    (x y : V) : metricRead M K V (x, y) =
      metricRead M H U (⟨ψ x, hψ.conf.maps x.2⟩, ⟨ψ y, hψ.conf.maps y.2⟩) := by
  apply le_antisymm ?_ (atlas_chart_le hA hB hUO hVO a b p hp hp0 ψ hψ.conf he hmarksA hdom x y)
  let φ := Function.invFunOn ψ (points V)
  have hφ : MoT.ConfOnto φ U V := MoT.S03S1.confOnto_inv hψ
  have hφψ (z : V) : φ (ψ z) = z := hψ.2.injOn.leftInvOn_invFunOn z.2
  have hψφ (z : U) : ψ (φ z) = z := hψ.2.surjOn.rightInvOn_invFunOn z.2
  have he' (z : ℂ) (hz : z ∈ points U) :
      finiteChart b p (pt (φ z)) = finiteChart a p (pt z) := by
    rw [← he (φ z) (hφ.conf.maps hz), hψφ ⟨z, hz⟩]
  have hh := atlas_chart_le hB hA hVO hUO b a p hp hp0 φ hφ.conf he' hmarksB hrev
    ⟨ψ x, hψ.conf.maps x.2⟩ ⟨ψ y, hψ.conf.maps y.2⟩
  simpa only [hφψ x, hφψ y] using hh

end CriticalFK.P46
