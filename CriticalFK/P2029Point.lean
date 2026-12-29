import CriticalFK.P2056
import CriticalFK.P214Point

/-! P2029, part 3: **a fixed point of the plane is on the rim of no caller** (`rim_free`). It lies on no loop of the signed field; and it lies on no layer of two values, so if it is not on the frontier of a node of a
sweep it is not on the frontier of a child of this node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open S10 S11 CriticalFK.I01
open P1018 P1064
open P214 (from' from_snoc)
open K13 (Met caller Input Data IsExploration)
open P1552 (Full)

/-- Loops. -/
theorem loops_off (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → pt z ∉ W.loop.trace := by
  have i1 : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  have i2 := P206.auxiliary_standardBorel
  have n1 : Nonempty WallSystem := ⟨fun _ => none⟩
  have n2 : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
  obtain ⟨Q, hg, hl, hQ⟩ := P1758.exists_coupling H M
  have hF := H.signs
  have hj := P1012.Gap1_of hF
  have hb := P1019.Gap3_of H.two hF hj P802.Extremal_of
  obtain ⟨-, hpoint⟩ := P1196.Gap3_of hF hb (P1194.Gap1_of hF)
    (P1195.Gap2_of M.transport M.map M.trunk M.loops M.dense hF M.chart M.fresh) false
  have hz : ∀ᵐ x ∂(Q : Measure WallSample), Avoids (pt z) x.2 := ae_avoids hF hg hl z (hpoint z)
  rw [← hg.field]
  refine P202.ae_map_of measurable_fst ?_
  filter_upwards [hz, P1827.coupled_good H hQ] with x a b W hW
  obtain ⟨V, hV, e⟩ := b.same.2 W hW
  rw [← e.1]; exact a V hV

/-- The point p, if it lies in the window, lies in a cell of the layer. -/
def Miss (p : ℂ) : P227.NP := fun D m T => p ∈ points D → ∃ i, p ∈ points (cell D (halfLayer D m T) i)

theorem miss_null (h1 : U6_1a) (p : ℂ) : (Miss p).Null := by
  intro D hD m
  have h0 := P202.heightGap_pos'
  by_cases hp : p ∈ points D
  · have hF := (h1.2.1 D hD (m * heightGap) heightGap heightGap h0 h0 (by linarith)).1
    have h := P214.trace_null (P202.admissible_of_dirichlet hD) (P202.ne_univ_of_dirichlet hD) hF.2 hp
    have hr : Measurable fun T : Fld D => (T, halfLayer D m T) := measurable_id.prodMk hF.1
    have h2 : ∀ᵐ x ∂((gffLaw D fun _ => m * heightGap).map fun T => (T, halfLayer D m T)), p ∉ x.2.trace := measure_eq_zero_iff_ae_notMem.1 h
    exact (ae_of_ae_map hr.aemeasurable h2).mono fun T hT hq => P202.exists_cell ⟨hq, hT⟩
  · exact ae_of_all _ fun T hq => absurd hq hp

theorem miss_meas (h1 : U6_1a) (p : ℂ) : (Miss p).Meas := by
  intro U
  have hs := P214.famMeas_of h1
  have mle : MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  let V : Window × ℝ × Fld U → Window := fun y => if y.1 ≤ U then y.1 else ⊥
  have mV : Measurable V := Measurable.ite mle measurable_fst measurable_const
  have hVU : ∀ y, V y ≤ U := fun y => by
    by_cases h : y.1 ≤ U
    · show (if _ then _ else _) ≤ U; rw [ite_eq_left h]; exact h
    · show (if _ then _ else _) ≤ U; rw [ite_eq_right h]; exact bot_le
  have m0 := P214.meas_layer hs mV (d := fun y : Window × ℝ × Fld U => y.2.1) (h := fun y => y.2.2)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hVU
  have ma : MeasurableSet {y : Window × ℝ × Fld U | p ∈ points (V y)} := (mV.prodMk measurable_const) MoT.S05M2.meas_mem
  have mb : MeasurableSet {y : Window × ℝ × Fld U | ∃ i, p ∈ points (cell (V y) (halfLayer (V y) y.2.1 (restrictField (V y) y.2.2)) i)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i => ((mV.prodMk m0).prodMk (measurable_const (a := p))) (P202.measurableSet_mem_cell i)
  convert mle.inter (P212.meas_imp ma mb) using 1
  ext y
  by_cases h : y.1 ≤ U
  · have hV : V y = y.1 := ite_eq_left h
    show _ ∧ Miss p y.1 y.2.1 (restrictField y.1 y.2.2) ↔ y.1 ≤ U ∧ (p ∈ points (V y) → _)
    unfold Miss
    rw [hV]
  · exact ⟨fun hh => absurd hh.1 h, fun hh => absurd hh.1 h⟩

/-- **Nodes of a sweep.** -/
theorem nodes_off {p : ℂ} {c m : ℝ} {D : Window} {T : Fld D} (h0 : p ∉ frontier (points D))
    (h : ∀ x, (from' c D m T x).present = true → P227.atNode (Miss p) (from' c D m T x)) :
    ∀ x, (from' c D m T x).present = true → p ∉ frontier (points (from' c D m T x).domain) := by
  intro x
  induction x using List.reverseRecOn with
  | nil => exact fun _ => h0
  | append_singleton x i ih =>
    intro hp
    rw [from_snoc] at hp ⊢
    have hx := (P214.nextHalf_present_parent c _ i hp).1
    have h2 := ih hx
    have h3 := h x hx
    set N := from' c D m T x
    show p ∉ frontier (points (cell N.domain (halfLayer N.domain N.mean N.field) i))
    intro hf
    have hc := frontier_subset_closure hf
    by_cases hN : p ∈ points N.domain
    · obtain ⟨j, hj⟩ := h3 hN
      obtain ⟨w, hw, hwi⟩ := mem_closure_iff.1 hc _ (cell N.domain (halfLayer N.domain N.mean N.field) j).isOpen hj
      obtain rfl := P202.cell_unique hw hwi
      exact hf.2 ((cell N.domain (halfLayer N.domain N.mean N.field) j).isOpen.interior_eq.symm ▸ hj)
    · exact h2 ⟨closure_mono (P202.cell_le' _ _ _) hc, fun hi => hN (interior_subset hi)⟩

/-- The side of a wall. -/
theorem side_off {p : ℂ} {W : S10.Wall} (hW : W.Valid) (h : pt p ∉ W.loop.trace) (s : Side) : p ∉ frontier (points (sideWindow W s)) := by
  rw [P209.points_sideWindow hW s]
  have ho : IsOpenMap (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap
  rw [← ho.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe]
  intro hf
  refine h ?_
  have k := P209.sides hW s
  have h1 : pt p ∈ W.side s ∪ W.side s.opp := by rw [k.union]; exact h
  have hc : pt p ∈ closure (W.side s) := frontier_subset_closure hf
  rcases h1 with h1 | h1
  · exact absurd (k.openA.interior_eq.symm ▸ h1) hf.2
  · exact absurd h1 (disjoint_left.1 (k.disj.closure_left k.openB) hc)

/-- **No rim through p.** -/
theorem rim_free (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h5 : S44.P5_3) (hd : S44.Q13_dense) (m2 : S44.Q13_fresh) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {x : RawSurfaceData Ω} {q : Kernel Input Data} (hF : FieldInputMeasurable) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (p : ℂ) :
    ∀ᵐ r ∂K13.jointInput x q, ∀ k, Met r.2.1 k → p ∉ frontier (points (caller r.2.1 k).node.domain) := by
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  have W : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have hl := loops_off W ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,P474.critMap_exists_of h5,P460.Q13_trunk_of,P460.Q13_loops_of P201.U6_1a_new,hd⟩ p
  have hm := P227.walls_ae P201.U6_1a_new h6.1 h6.2.1 (miss_meas P201.U6_1a_new p) (miss_null P201.U6_1a_new p)
  filter_upwards [P2056.known_ae hF hC h6 hx hq,P1992.lower hF hx hq (P1853.field_ae hC h6 (hl.and hm) ox hq)] with r ⟨a,_⟩ ⟨b1,b2⟩ k hk
  obtain ⟨s,y,V,cV,eV⟩ := a.facts.own k hk
  have oV := P231.occurs_of a.facts.fair cV.wall cV.parity
  have en : (caller r.2.1 k).node = P231.swp r.2.1.1.1 V s y := by rw [show caller r.2.1 k = _ from eV]; exact P231.caller_node cV.wall
  have hp : (P231.swp r.2.1.1.1 V s y).present = true := by rw [← en]; exact hk.1.1.elim fun _ _ => by rw [show caller r.2.1 k = _ from eV]; exact cV.present
  rw [en]
  exact nodes_off (side_off (P202.valid_of (a.seen.nice.valid false) oV) (b1 V oV) s) (b2 V oV s) y hp

end CriticalFK.P2029
#print axioms CriticalFK.P2029.rim_free
