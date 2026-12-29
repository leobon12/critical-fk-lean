import CriticalFK.P1853Node
import CriticalFK.P1853Over
import CriticalFK.P1853Ends
import CriticalFK.P1853Tour
import CriticalFK.P1864Chart
import CriticalFK.K13OneLaw

/-! P1853. **Two good explorations over one signed field and one seen sphere, with the same ends on the sphere, show the same tree**
(`tree_same`); and so do two bases with fresh ends (`fresh_same`): the law of the shown tree is the same for both. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P1832
open P231 (GoodNode)

/-- What holds for almost every exploration. -/
structure Fit (r : Tour) : Prop where
  shows : Realizes r.1 r.2
  nice : P209.Nice r.2.1.1.1
  charts : P1863.GoodCharts r
  rims : ∀ n, Met r.2.1 n → GoodRim (rim r.2.1 n)
  reads : ∀ n, Met r.2.1 n → (quantum r.2.1 n).Pulls 0 (caller r.2.1 n).node.field (S11.unitScalar depth (baseOf r.2) 0 n)
  nodes : ∀ n k, Met r.2.1 n → target r.2.1 n k ∈ S04.boundaryCircle →
    GoodNode ((caller r.2.1 n).node.mean * S10.heightGap) (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k)
      (S11.unitScalar depth (baseOf r.2) 0 n)

variable {r r' : Tour}

/-- **The branch of one caller in two charts.** -/
theorem branch_same (f : Fit r) (f' : Fit r') (hR : realField r.1 = realField r'.1) (o : Over r r') {n : ℕ} (hn : Met r.2.1 n)
    (he : SameEnds r r' n n) (k : ℕ) : SameBranch r r' n n k := by
  have hn' := (met_over o n).1 hn
  have v := f.shows.charts n hn
  have v' := f'.shows.charts n hn'
  have hr : r.2.1.1.2.1 = r'.2.1.1.2.1 := by rw [f.shows.real, f'.shows.real, hR]
  obtain ⟨A,hA,hu⟩ := P1864.exists_change v v' (region_over f.shows f'.shows o hn) hr
  have g := f.nodes n k hn (he.2 k).1
  have g' := f'.nodes n k hn' (he.2 k).2.1
  have p := f.reads n hn
  have p' := f'.reads n hn'
  have f1 := P1864.fits_of v
  have f2 := P1864.fits_of v'
  rw [← caller_over o] at p' g' f2
  have e := P231.reading_eq f1 f2 hA 0 le_rfl le_rfl (c := 0) (by rw [P231.Q_nil]; exact p) (by rw [P231.Q_nil]; exact p')
    (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero])
  have hs : S11.unitScalar depth (baseOf r'.2) 0 n = P231.mv A (S11.unitScalar depth (baseOf r.2) 0 n) := by
    rw [e, IGBlueprint.Lib.N25_2Pin.shift_zero]
    unfold MoT.chg; rw [P231.corr_zero]
  have m : P231.Match A (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k) (((quantum r'.2.1 n).disk, source r'.2.1 n), target r'.2.1 n k)
      (S11.unitScalar depth (baseOf r.2) 0 n) (S11.unitScalar depth (baseOf r'.2) 0 n) :=
    ⟨hu,hs,P1864.mark_change v hA he.1.1 he.1.2.1 he.1.2.2,P1864.mark_change v hA (he.2 k).1 (he.2 k).2.1 (he.2 k).2.2⟩
  have key := P1864.branch_scalar g g' m (f := (quantum r.2.1 n).embed) (f' := (quantum r'.2.1 n).embed) hA.2.2
  have b' : branchOf r'.2.1 n k = S44.branchInField (((quantum r'.2.1 n).disk, source r'.2.1 n), target r'.2.1 n k)
      ((caller r.2.1 n).node.mean * S10.heightGap) (S11.unitScalar depth (baseOf r'.2) 0 n) := by rw [caller_over o]; rfl
  unfold SameBranch
  rw [b']
  exact key

/-- **The same tree.** -/
theorem tree_same (f : Fit r) (f' : Fit r') (hs : seen r.1 = seen r'.1) (hJ : r.2.1.1.1 = r'.2.1.1.1)
    (he : ∀ n, Met r.2.1 n → SameEnds r r' n n) (hρ : r.2.2 = r'.2.2) : treePart r.1 = treePart r'.1 := by
  have o := over_of f.shows f'.shows f.nice hJ hs
  have hz : ∀ n, Met r.2.1 n → SameSize r r' n n := fun n hn =>
    P1863.same_size f.charts f'.charts (seen_real hs) (same_over f.shows f'.shows o hn)
  exact tour_twin ⟨f.shows,f'.shows,o,fun n hn => region_over f.shows f'.shows o hn,hz,
    fun n hn => (rims_of f.shows f'.shows o hn (f.rims n hn) (f'.rims n ((met_over o n).1 hn)) (hz n hn)).mass,he,
    fun n hn => branch_same f f' (seen_real hs) o hn (he n hn),hρ⟩

/-- A sphere with a base is good for F: with fresh ends and root point it is almost surely a good exploration, and F reads its tree. -/
def GoodBase (F : Data → S12.PrimaryInput × (S12.Address → ℕ → Bool)) (e : Sphered × Base) : Prop :=
  ∀ᵐ s ∂freshLaw e.2, ∃ v : Input, v.2.1 = e.1 ∧ Fit (v,((e.2,s.1),s.2)) ∧ treePart v = F ((e.2,s.1),s.2)

/-- **Fresh ends show the same tree in law.** -/
theorem fresh_same {F : Data → S12.PrimaryInput × (S12.Address → ℕ → Bool)} (hF : Measurable F) {e e' : Sphered × Base}
    (g : GoodBase F e) (g' : GoodBase F e') (hs : seenOf e.1 = seenOf e'.1) (hJ : e.2.1 = e'.2.1) :
    (freshLaw e.2).map (fun s => F ((e.2,s.1),s.2)) = (freshLaw e'.2).map fun s => F ((e'.2,s.1),s.2) := by
  have i1 : IsProbabilityMeasure (freshLaw e.2) := by rw [fresh_eq]; exact freshAt_prob _
  have i2 : IsProbabilityMeasure (freshLaw e'.2) := by rw [fresh_eq]; exact freshAt_prob _
  obtain ⟨s,v,hv,f,-⟩ := g.exists
  obtain ⟨s',v',hv',f',-⟩ := g'.exists
  have hsv : ∀ {v v' : Input}, v.2.1 = e.1 → v'.2.1 = e'.1 → seen v = seen v' := fun {v v'} h h' => by
    have a : seen v = seenOf e.1 := by rw [← h]; rfl
    have a' : seen v' = seenOf e'.1 := by rw [← h']; rfl
    rw [a, a', hs]
  have o : Over (v,((e.2,s.1),s.2)) (v',((e'.2,s'.1),s'.2)) := over_of f.shows f'.shows f.nice hJ (hsv hv hv')
  have hR : ∀ n, Met (withBase e.2) n → Rims (rim (withBase e.2) n) (rim (withBase e'.2) n) (quantum (withBase e.2) n).embed
      (quantum (withBase e'.2) n).embed := fun n hn =>
    rims_of f.shows f'.shows o hn (f.rims n hn) (f'.rims n ((met_over o n).1 hn))
      (P1863.same_size f.charts f'.charts (seen_real (hsv hv hv')) (same_over f.shows f'.shows o hn))
  obtain ⟨P,hP,p1,p2,p3⟩ := ends_coupled hR
  -- the root point
  have hroot : rootCaller (withBase e.2) true = rootCaller (withBase e'.2) true := root_over o true
  have hm : Met (withBase e.2) (rootCaller (withBase e.2) true) := by
    obtain ⟨V,hV,-⟩ := f.shows.tour
    exact (hV.roots true).1
  have hpt : pointLaw e.2 (rootCaller (withBase e.2) true) = pointLaw e'.2 (rootCaller (withBase e'.2) true) := by
    rw [← hroot]
    exact (hR _ hm).root (embed_measurable _) (embed_measurable _)
  set ρl := pointLaw e.2 (rootCaller (withBase e.2) true) with hρl
  have i3 : IsProbabilityMeasure ρl := point_prob _ _
  have m1 : Measurable fun x : ℕ → S11.CallerEndpoints × S11.CallerEndpoints => fun n => (x n).1 := by fun_prop
  have m2 : Measurable fun x : ℕ → S11.CallerEndpoints × S11.CallerEndpoints => fun n => (x n).2 := by fun_prop
  have l1 : freshLaw e.2 = (P.prod ρl).map (Prod.map (fun x n => (x n).1) id) := by
    rw [fresh_eq, ← Measure.map_prod_map _ _ m1 measurable_id, p1, Measure.map_id]; rfl
  have l2 : freshLaw e'.2 = (P.prod ρl).map (Prod.map (fun x n => (x n).2) id) := by
    rw [fresh_eq, ← Measure.map_prod_map _ _ m2 measurable_id, p2, Measure.map_id, hpt]; rfl
  have w1 : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => F ((e.2,s.1),s.2) := hF.comp (by fun_prop)
  have w2 : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => F ((e'.2,s.1),s.2) := hF.comp (by fun_prop)
  unfold GoodBase at g g'
  rw [l1] at g
  rw [l2] at g'
  have c1 := ae_of_ae_map (m1.prodMap measurable_id).aemeasurable g
  have c2 := ae_of_ae_map (m2.prodMap measurable_id).aemeasurable g'
  have c3 : ∀ᵐ y ∂P.prod ρl, ∀ n, Met (withBase e.2) n →
      Meets (quantum (withBase e.2) n).embed (quantum (withBase e'.2) n).embed ((y.1 n).1.1,(y.1 n).2.1) ∧
      ∀ i, Meets (quantum (withBase e.2) n).embed (quantum (withBase e'.2) n).embed ((y.1 n).1.2 i,(y.1 n).2.2 i) :=
    Measure.quasiMeasurePreserving_fst.ae p3
  rw [l1, l2, Measure.map_map w1 (m1.prodMap measurable_id), Measure.map_map w2 (m2.prodMap measurable_id)]
  refine Measure.map_congr ?_
  filter_upwards [c1,c2,c3] with y ⟨v,hv,f,t⟩ ⟨v',hv',f',t'⟩ hy
  show F _ = F _
  refine t.symm.trans (Eq.trans ?_ t')
  exact tree_same f f' (hsv hv hv') hJ (fun n hn => hy n hn) rfl

end CriticalFK.P1853
#print axioms CriticalFK.P1853.fresh_same
