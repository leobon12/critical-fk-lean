import CriticalFK.P1915Colour
import CriticalFK.P1833Law

/-! P1915: two of the three marks are drawn again. `exchange`: new marks and old marks can be exchanged. `coords`: the new marks in
the chart of the old marks; the chart of the new marks is the affine chart of these two points. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01

abbrev Mk := Fin 3 → ST1.Sphere
abbrev Duo := ST1.Sphere × ST1.Sphere

/-- Two area points of a state. -/
def two : Kernel ST2.State Duo :=
  (⟨fun s => (s.2 : Measure ST1.Sphere), P49.state_area_measurable⟩ : Kernel ST2.State ST1.Sphere) ×ₖ
    (⟨fun s => (s.2 : Measure ST1.Sphere), P49.state_area_measurable⟩ : Kernel ST2.State ST1.Sphere)

instance two_aux : IsMarkovKernel (⟨fun s => (s.2 : Measure ST1.Sphere), P49.state_area_measurable⟩ : Kernel ST2.State ST1.Sphere) :=
  ⟨fun s => s.2.2⟩

instance : IsMarkovKernel two := by unfold two; infer_instance

theorem two_apply (s : ST2.State) : two s = (s.2 : Measure ST1.Sphere).prod (s.2 : Measure ST1.Sphere) := Kernel.prod_apply _ _ _

/-- The new triple: two new points and the old third mark. -/
def newTriple (m : Mk) (p : Duo) : Mk := ![p.1,p.2,m 2]

theorem newTriple_measurable : Measurable fun q : Mk × Duo => newTriple q.1 q.2 := by
  have h2 : Measurable fun q : Mk × Duo => q.1 2 := (measurable_pi_apply 2).comp measurable_fst
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact measurable_snd.fst
  · exact measurable_snd.snd
  · exact h2

/-- Five independent points: the first two can be exchanged with the last two. -/
theorem five_swap (μ : Measure ST1.Sphere) [IsProbabilityMeasure μ] {F : Mk × Duo → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ m, ∫⁻ p, F (newTriple m p,(m 0,m 1)) ∂μ.prod μ ∂(μ.prod (μ.prod μ)).map (fun p => (![p.1,p.2.1,p.2.2] : Mk)) =
      ∫⁻ m, ∫⁻ p, F (m,p) ∂μ.prod μ ∂(μ.prod (μ.prod μ)).map (fun p => (![p.1,p.2.1,p.2.2] : Mk)) := by
  have ht : Measurable fun p : ST1.Sphere × Duo => (![p.1,p.2.1,p.2.2] : Mk) := P11.measurable_triple
  have hl : Measurable fun q : Mk × Duo => F (newTriple q.1 q.2,(q.1 0,q.1 1)) :=
    hF.comp (newTriple_measurable.prodMk (((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_pi_apply 1).comp measurable_fst)))
  let G : (Duo × ST1.Sphere) × Duo → ℝ≥0∞ := fun q => F (![q.1.1.1,q.1.1.2,q.1.2],q.2)
  have hG : Measurable G := hF.comp ((ht.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_fst.snd))).prodMk measurable_snd)
  have re {f : ST1.Sphere × Duo → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f x ∂μ.prod (μ.prod μ) = ∫⁻ x : Duo × ST1.Sphere, f (x.1.1,(x.1.2,x.2)) ∂(μ.prod μ).prod μ :=
    ((measurePreserving_prodAssoc μ μ μ).lintegral_comp hf).symm
  have hl' : Measurable fun m => ∫⁻ p, F (newTriple m p,(m 0,m 1)) ∂μ.prod μ := hl.lintegral_prod_right'
  have hF' : Measurable fun m => ∫⁻ p, F (m,p) ∂μ.prod μ := hF.lintegral_prod_right'
  rw [lintegral_map hl' ht, lintegral_map hF' ht]
  refine (re (hl'.comp ht)).trans (Eq.trans ?_ (re (hF'.comp ht)).symm)
  change ∫⁻ x : Duo × ST1.Sphere, ∫⁻ p, G ((p,x.2),x.1) ∂μ.prod μ ∂(μ.prod μ).prod μ =
    ∫⁻ x : Duo × ST1.Sphere, ∫⁻ p, G (x,p) ∂μ.prod μ ∂(μ.prod μ).prod μ
  have h1 : Measurable fun q : (Duo × ST1.Sphere) × Duo => G ((q.2,q.1.2),q.1.1) := hG.comp (by fun_prop)
  rw [lintegral_prod_symm _ h1.lintegral_prod_right'.aemeasurable, lintegral_prod_symm _ hG.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun c => ?_
  exact lintegral_lintegral_swap (f := fun x p : Duo => G ((p,c),x)) (hG.comp (by fun_prop) : Measurable _).aemeasurable

/-- **Old and new marks can be exchanged**, when the old marks are free area points. -/
theorem exchange {V : Type} [MeasurableSpace V] {Λ : Measure V} [IsProbabilityMeasure Λ] {st : V → ST2.State} (hst : Measurable st)
    {mk : V → Mk} (hmk : Measurable mk) {wm : V × Mk → V} (hwm : Measurable wm) (h1 : ∀ v m, st (wm (v,m)) = st v)
    (h2 : ∀ v m, mk (wm (v,m)) = m) (h3 : ∀ v m m', wm (wm (v,m),m') = wm (v,m'))
    (hf : (Λ.bind fun v => (ST2.threeAreaMarks ((st v).2 : Measure ST1.Sphere)).map fun m => wm (v,m)) = Λ) :
    (Λ ⊗ₘ two.comap st hst).map (fun q => (wm (q.1,newTriple (mk q.1) q.2),(mk q.1 0,mk q.1 1))) = Λ ⊗ₘ two.comap st hst := by
  have hE : Measurable fun q : V × Duo => (wm (q.1,newTriple (mk q.1) q.2),(mk q.1 0,mk q.1 1)) :=
    (hwm.comp (measurable_fst.prodMk (newTriple_measurable.comp ((hmk.comp measurable_fst).prodMk measurable_snd)))).prodMk
      (((measurable_pi_apply 0).comp (hmk.comp measurable_fst)).prodMk ((measurable_pi_apply 1).comp (hmk.comp measurable_fst)))
  have hd : ∀ v, P1833.draw st hst wm v = (ST2.threeAreaMarks ((st v).2 : Measure ST1.Sphere)).map fun m => wm (v,m) :=
    fun v => P1833.draw_eq hst hwm v
  have hf' : Λ.bind (P1833.draw st hst wm) = Λ := by
    rw [show (P1833.draw st hst wm : V → Measure V) = _ from funext hd]; exact hf
  have key : ∀ F : V × Duo → ℝ≥0∞, Measurable F → ∫⁻ q, F q ∂(Λ ⊗ₘ two.comap st hst) =
      ∫⁻ v, ∫⁻ m, ∫⁻ p, F (wm (v,m),p) ∂((st v).2 : Measure ST1.Sphere).prod ((st v).2 : Measure ST1.Sphere)
        ∂ST2.threeAreaMarks ((st v).2 : Measure ST1.Sphere) ∂Λ := fun F hF => by
    have hI : Measurable fun v => ∫⁻ p, F (v,p) ∂two.comap st hst v := hF.lintegral_kernel_prod_right'
    rw [Measure.lintegral_compProd hF]
    conv_lhs => rw [← hf']
    rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable hI.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hj : Measurable fun m => wm (v,m) := hwm.comp measurable_prodMk_left
    rw [hd, lintegral_map hI hj]
    refine lintegral_congr fun m => ?_
    rw [Kernel.comap_apply, h1, two_apply]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hE]
  refine (key _ (hF.comp hE)).trans (Eq.trans ?_ (key _ hF).symm)
  refine lintegral_congr fun v => ?_
  have hp : IsProbabilityMeasure ((st v).2 : Measure ST1.Sphere) := (st v).2.2
  have hG : Measurable fun q : Mk × Duo => F (wm (v,q.1),q.2) := hF.comp ((hwm.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have := five_swap ((st v).2 : Measure ST1.Sphere) hG
  simp only [Function.comp, h2, h3]
  exact this

/-! ### Coordinates -/

def toC (z : ST1.Sphere) : ℂ := z.elim 0 id

theorem toC_pt (z : ℂ) : toC (pt z) = z := rfl

theorem pt_toC {z : ST1.Sphere} (h : z ≠ (OnePoint.infty : ST1.Sphere)) : pt (toC z) = z := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem toC_measurable : Measurable toC := by
  have he : MeasurableEmbedding (pt : ℂ → ST1.Sphere) := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  obtain ⟨g, hg, h⟩ := he.exists_measurable_extend (g := id) measurable_id fun _ => inferInstance
  have hs : MeasurableSet {z : ST1.Sphere | z = (OnePoint.infty : ST1.Sphere)} := isClosed_singleton.measurableSet
  have : toC = fun z => if z = (OnePoint.infty : ST1.Sphere) then 0 else g z := by
    funext z
    induction z using OnePoint.rec with
    | infty => simp [toC]
    | coe z =>
      have h1 : g (pt z) = z := congrFun h z
      rw [ite_eq_right (OnePoint.coe_ne_infty z)]; exact h1.symm
  rw [this]
  exact Measurable.ite hs measurable_const hg

/-- Two points in the chart of the marks m. -/
def coords (m : Mk) (p : Duo) : ℂ × ℂ := (toC (S16.prescribedNormalization m p.1),toC (S16.prescribedNormalization m p.2))

theorem coords_measurable : Measurable fun q : Mk × Duo => coords q.1 q.2 := by
  have h {f : Mk × Duo → ST1.Sphere} (hf : Measurable f) : Measurable fun q : Mk × Duo => toC (S16.prescribedNormalization q.1 (f q)) :=
    toC_measurable.comp (P49.measurable_normalizingMap_inverse.comp (measurable_fst.prodMk hf))
  exact (h measurable_snd.fst).prodMk (h measurable_snd.snd)

section Geometry
variable {m : Mk} {p : Duo} (hm : ST2.DistinctMarks m) (hn : ST2.DistinctMarks (newTriple m p))
include hm

theorem normal_mark (i : Fin 3) : S16.prescribedNormalization m (m i) = ST2.standardMarks i := by
  rw [S16.prescribedNormalization, Homeomorph.symm_apply_eq]
  exact ((ST2.normalizingMap_spec hm).2 i).symm

theorem normal_infty (i : ST1.Sphere) (h : i ≠ m 2) : S16.prescribedNormalization m i ≠ (OnePoint.infty : ST1.Sphere) := fun e => by
  have h2 : S16.prescribedNormalization m (m 2) = (OnePoint.infty : ST1.Sphere) := normal_mark hm 2
  exact h ((S16.prescribedNormalization m).injective (e.trans h2.symm))

include hn

omit hm in
theorem ne02 : p.1 ≠ m 2 := fun h => absurd (@hn 0 2 h) (by decide)
omit hm in
theorem ne12 : p.2 ≠ m 2 := fun h => absurd (@hn 1 2 h) (by decide)
omit hm in
theorem ne01 : p.1 ≠ p.2 := fun h => absurd (@hn 0 1 h) (by decide)

theorem pt_coords_fst : pt (coords m p).1 = S16.prescribedNormalization m p.1 := pt_toC (normal_infty hm _ (ne02 hn))
theorem pt_coords_snd : pt (coords m p).2 = S16.prescribedNormalization m p.2 := pt_toC (normal_infty hm _ (ne12 hn))

theorem coords_ne : (coords m p).1 ≠ (coords m p).2 := fun h => by
  have := congrArg pt h
  rw [pt_coords_fst hm hn, pt_coords_snd hm hn] at this
  exact ne01 hn ((S16.prescribedNormalization m).injective this)

theorem nm_coords : nm (coords m p) = fun i => (ST2.normalizingMap m).symm (newTriple m p i) := by
  funext i
  fin_cases i
  · exact pt_coords_fst hm hn
  · exact pt_coords_snd hm hn
  · exact (normal_mark hm 2).symm

/-- **The chart of the new marks.** -/
theorem chart_new : S16.prescribedNormalization (newTriple m p) =
    (S16.prescribedNormalization m).trans (S16.prescribedNormalization (nm (coords m p))) := by
  have h := P49.normalizingMap_trans hm hn
  rw [← nm_coords hm hn] at h
  unfold S16.prescribedNormalization
  rw [← h]; rfl

theorem loops_new (Γ : ST3.LoopCollection) : ST3.mapCollection (S16.prescribedNormalization (newTriple m p)) Γ =
    mvT (coords m p) (ST3.mapCollection (S16.prescribedNormalization m) Γ) := by
  rw [chart_new hm hn, P38.mapCollection_trans]; rfl

theorem loop_new (L : ST3.Loop) : L.map (S16.prescribedNormalization (newTriple m p)) =
    mvL (coords m p) (L.map (S16.prescribedNormalization m)) := by
  rw [chart_new hm hn, P38.loop_map_trans]; rfl

theorem state_new (s : ST2.State) : ST2.resampledState s (newTriple m p) =
    ST2.resampledState (ST2.resampledState s m) (nm (coords m p)) := by
  rw [nm_coords hm hn, P49.resampledState_comp s hm hn]

/-- The old marks in the chart of the new ones. -/
theorem old_new : coords (newTriple m p) (m 0,m 1) = P1874.oldMarks (coords m p) := by
  have hc := coords_ne hm hn
  have ha := sub_ne_zero.2 hc.symm
  have key : ∀ w : ℂ, toC (S16.prescribedNormalization (nm (coords m p)) (pt w)) =
      (w - (coords m p).1) / ((coords m p).2 - (coords m p).1) := fun w => by
    rw [nm_chart hc]
    have : (P1917.aff (coords m p).1 ((coords m p).2 - (coords m p).1) ha).symm (pt w) =
        pt ((w - (coords m p).1) / ((coords m p).2 - (coords m p).1)) := by
      rw [Homeomorph.symm_apply_eq, P1917.aff_pt, mul_div_cancel₀ _ ha]; simp
    rw [this, toC_pt]
  have e0 : S16.prescribedNormalization m (m 0) = pt 0 := normal_mark hm 0
  have e1 : S16.prescribedNormalization m (m 1) = pt 1 := normal_mark hm 1
  unfold coords P1874.oldMarks
  rw [chart_new hm hn, Homeomorph.trans_apply, Homeomorph.trans_apply, e0, e1, key, key, zero_sub]
  rfl

end Geometry
end CriticalFK.P1915
#print axioms CriticalFK.P1915.exchange
#print axioms CriticalFK.P1915.old_new
