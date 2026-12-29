import CriticalFK.P2056Det
import CriticalFK.P2056Goal
import CriticalFK.P2056Sets
import CriticalFK.P1993Plan
import CriticalFK.P460LoopsMain
import CriticalFK.P460Trunk
import CriticalFK.P463Chart
import CriticalFK.P463Transport
import CriticalFK.P474Nondegenerate

/-! P2056: **`P1993.Gap3`, the number n.** B n: the callers of r which meet W and have a point further than half the distance of W from the outside of V, and the goals of such cells, are below n
(`P2056Sets`, `P2056Goal`). Then `MovedEnds n` gives `Alike` (`P2056Det`). The balls and the real field are used only for the clause `real`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2056
open S10 S11
open CriticalFK.I01
open K13 (Met Data Input IsExploration)
open P1552 (Full)
open P1998 (seen)
open P1991 (Known Sweeps goalAt)
open P1864 (signs)

section Sample
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

theorem known_ae (hF : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂K13.jointInput x q, Known (r.1.1,r.2) ∧ ∀ n, Met r.2.1 n → ∀ k, K13.target r.2.1 n k ∈ S04.boundaryCircle := by
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  refine P1992.lower hF hx hq (p := fun r => Known r ∧ ∀ n, Met r.2.1 n → ∀ k, K13.target r.2.1 n k ∈ S04.boundaryCircle) ?_
  filter_upwards [P1864.seen_ae hC h6 ox hq,hq.shown,P1901.facts_ae hC h6 ox hq,P1860.ends_ae hq] with r a1 a2 a3 a4
  exact ⟨⟨a1,a2,a3⟩,fun n hn k => ((a4 n hn).2.2 k).1⟩

theorem own_ae (hF : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂K13.jointInput x q, Own r.2.1.1.1 := by
  have := K13.surface_finite hx
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily h6.1 h6.2.1 (P1628.U6_1f_measurability_of h6.1)
  exact (P1992.lower hF hx hq (P1853.field_ae hC h6 ((P223.ae_goodJ P201.U6_1a_new h6.1 h6.2.1).and hLg) (K13.surface_onSphere hx) hq)).mono fun r h => ⟨L,h.1,h.2⟩

/-- **All that is used of the second exploration.** -/
theorem second_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h5 : S44.P5_3) (hd : S44.Q13_dense) (m2 : S44.Q13_fresh)
    (hF : FieldInputMeasurable) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    ∀ᵐ r ∂K13.jointInput x q, Second z a (r.1.1,r.2) := by
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  have W : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have hw := P1992.lower hF hx hq (P1853.field_ae hC h6 (P1915.pull_walls W ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,P474.critMap_exists_of h5,P460.Q13_trunk_of,
    P460.Q13_loops_of P201.U6_1a_new,hd⟩ (-z / a) (inv_ne_zero ha)) ox hq)
  filter_upwards [known_ae hF hC h6 hx hq,P1992.lower hF hx hq (P1991.sweeps_ae hC h6 ox hq (-z / a) (inv_ne_zero ha)),hw] with r a1 a2 a3
  exact ⟨a1.1,a2,fun _ => a3,a1.2⟩

theorem fst_ae (hF : FieldInputMeasurable) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) {p : Input → Prop} (h : ∀ᵐ v ∂inputLaw x, p v) : ∀ᵐ r ∂K13.jointInput x q, p r.1.1 := by
  have := K13.surface_finite hx
  have := hq.markov
  refine P1992.lower hF hx hq (p := fun r => p r.1) (ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_)
  rwa [← Measure.fst, Measure.fst_compProd]

end Sample

/-- **Cells of w in words of r.** -/
theorem cell_seen {z a : ℂ} (ha : a ≠ 0) {t : ℝ} {r w : Full} {A : P1552.Visits} (h : Known (r.1.1,r.2)) (hd : Function.Injective r.1.1.2.1.1.1.2) (M : P1993.Moved t z a r w) (T : P1552.Tour w A)
    (b : S12.Address) : P1993.cell w.2 A b = P701.affineSphere z a ⁻¹' (K13.frame r.1.1.2.1.1.1 '' K13.placed r.1.1 b) := by
  obtain ⟨V,-,hV⟩ := h.shown.tour
  have e1 : P1993.cell w.2 A b = P598.core .marks w.1.1 b := (T.2 b).2.1.symm
  have e2 : P598.core .marks r.1.1 b = K13.frame r.1.1.2.1.1.1 '' K13.placed r.1.1 b := (hV b).2.1.trans (hV b).2.2.symm
  rw [e1, M.input, P1996.core_seen ha hd, e2]

/-- Callers and goals near Y are below n. -/
def Below (Y : Window) (δ : ℝ) (n : ℕ) (r : Full) : Prop := (∀ k, CallerTest Y δ k r → k < n) ∧ ∀ b, CellTest Y δ b r.1.1 → goalAt b (r.1.1,r.2) < n

theorem below_null {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data} (hF : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1)
    (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (Y : Window) (δ : ℝ) (n : ℕ) : NullMeasurableSet {r : Full | Below Y δ n r} (K13.jointInput x q) := by
  have e : {r : Full | Below Y δ n r} = (⋂ k, ({r : Full | CallerTest Y δ k r}ᶜ ∪ {_r : Full | k < n})) ∩ ⋂ b, ({r : Full | CellTest Y δ b r.1.1}ᶜ ∪ {r : Full | goalAt b (P1991.bare r) < n}) := by
    ext r
    simp only [Below, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or, P1991.bare]
  rw [e]
  refine (NullMeasurableSet.iInter fun k => ?_).inter (NullMeasurableSet.iInter fun b => ?_)
  · exact (callerTest_null hF hC h6 hx hq Y δ k).compl.union (MeasurableSet.const _).nullMeasurableSet
  · exact ((cellTest_measurable Y δ b).compl.union (measurableSet_lt ((P1991.goalAt_measurable b).comp P1991.bare_measurable) measurable_const)).nullMeasurableSet

theorem below_some {Y : Window} (hY : IsCompact (closure (points Y))) {δ : ℝ} (hδ : 0 < δ) {r : Full} (h : Known (r.1.1,r.2)) (hG : P1896.Good r.2.1.1.1) (hT : P2036.TreeFacts r.1.1) :
    ∃ n, Below Y δ n r := by
  obtain ⟨n1,h1⟩ := (callers_finite hY hδ h hG).bddAbove
  obtain ⟨n2,h2⟩ := ((cells_finite Y hδ hT).image fun b => goalAt b (r.1.1,r.2)).bddAbove
  exact ⟨max n1 n2 + 1,fun k hk => Nat.lt_succ_of_le ((h1 hk).trans (le_max_left _ _)),fun b hb => Nat.lt_succ_of_le ((h2 ⟨b,hb,rfl⟩).trans (le_max_right _ _))⟩

/-- **`P1993.Gap3`: the number n**, from named steps only. -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h8 : CriticalFK.S10.L6_8) (hs : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hd : CriticalFK.S44.Q13_dense) (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P1993.Gap3 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ ht _ q q' hq hq' z a S ha U O V W hO hV hW
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have hW' := P1990.inside_seen (z := z) ha hW
  obtain ⟨δ,hδ,hgap⟩ := gap_of hW'
  have h2 : (0 : ℝ) < δ / 2 := by linarith
  have h2' : δ / 2 < δ := by linarith
  have := K13.surface_finite hx.1
  have g1 := known_ae hF hC h6 hx.1 hq
  have g2 := P1992.lower hF hx.1 hq (P1853.field_ae hC h6 (P1896.good_ae hC h6 h8) (K13.surface_onSphere hx.1) hq)
  have g3 := fst_ae hF hx.1 hq (P2036.facts_ae h1 h3 hx.1)
  have g4 := fst_ae hF hx.1 hq (P1853.sphere_distinct (K13.surface_onSphere hx.1))
  have g5 := (second_ae hC h6 hs h5 hd m2 hF hy.1 hq' z ha).and (own_ae hF hC h6 hy.1 hq')
  obtain ⟨H,mH,H1,H2⟩ := K13.borel_inside (μ := fun _ => K13.jointInput x q) (P := fun r : Full =>
    (Known (r.1.1,r.2) ∧ ∀ n, Met r.2.1 n → ∀ k, K13.target r.2.1 n k ∈ S04.boundaryCircle) ∧ P1896.Good r.2.1.1.1 ∧ P2036.TreeFacts r.1.1 ∧ Function.Injective r.1.1.2.1.1.1.2)
    fun _ => g1.and (g2.and (g3.and g4))
  choose C C1 C2 C3 using fun n => (below_null hF hC h6 hx.1 hq (seen z a W) (δ / 2) n).exists_measurable_subset_ae_eq
  refine ⟨fun n => H ∩ C n,{r' | Second z a (r'.1.1,r'.2) ∧ Own r'.2.1.1.1},fun n => mH.inter (C2 n),?_,g5,?_⟩
  · filter_upwards [H2 0,ae_all_iff.2 fun n => (C3 n).mem_iff] with r hr hc
    obtain ⟨b1,b2,b3,-⟩ := H1 r hr
    obtain ⟨n,hn⟩ := below_some hW'.1 h2 b1.1 b2 b3
    exact ⟨n,hr,(hc n).2 hn⟩
  · rintro ρ - hS n r ⟨hr,hc⟩ r' ⟨k1,k2⟩ hf E w M A A' gA fA - -
    obtain ⟨⟨b1,b1'⟩,-,b3,b4⟩ := H1 r hr
    obtain ⟨c1,c2⟩ := C1 n hc
    refine alike_of ha hV hW b1 k1 b1' k2 hS hf E M gA.tour (fun k hk n1 n2 => ?_) fun b n1 n2 => ?_
    · obtain ⟨p,hp,hp'⟩ := not_subset.1 n2
      exact c1 k (caller_test h2' hk n1 hp fun u hu => hgap u hu p hp')
    · rw [← goal_moved ht M gA fA b3.labels b]
      rw [cell_seen ha b1 b4 M gA.tour] at n1 n2
      obtain ⟨p,hp,hp'⟩ := n1
      obtain ⟨u,hu,hu'⟩ := not_subset.1 n2
      have p1 := (P1990.aff_mem (z := z) ha W p).2 hp'
      exact c2 b (cell_test h2' hp p1 hu (hgap _ p1 _ fun h => hu' ((P1990.aff_mem ha V u).1 h)))

end CriticalFK.P2056
#check @CriticalFK.P2056.Gap3_of
#print axioms CriticalFK.P2056.Gap3_of
