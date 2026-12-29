import CriticalFK.P1864Layer
import CriticalFK.P38ConformalWindows
import CriticalFK.P38RecursiveLaw
import CriticalFK.P201Dir

/-! P1964: **the nesting tree under an inversion.** At every vertex of the tree of a field on a bounded window F the layer of the image field is the
image of the layer (`ae_loc`); the vertices correspond (`up`, `down`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal Classical
namespace CriticalFK.P1964
open S10 P223
open P38 (rootLayer nodeState ActiveNode)

/-- The origin is inside or away. -/
def Org (V : Window) : Prop := (0 : ℂ) ∈ points V ∨ (0 : ℂ) ∉ closure (points V)

/-- The layer B of the image and the layer A agree. -/
structure Agr (w : ℂ) (V : Window) (A B : Layer) : Prop where
  org : (0 : ℂ) ∉ A.trace
  off : dn w (P201.off ⊤ A) = P201.off (dn w ⊤) B
  lab : ∀ i, rationalPoint i ∈ dn w V → layerMean (dn w V) B (rationalPoint i) = layerMean V A (inv w (rationalPoint i))

/-- The property of one vertex. -/
def Loc (w : ℂ) (V : Window) (c : ℝ) (k : Fld V) : Prop :=
  Org V → Agr w V (rootLayer V c k) (rootLayer (dn w V) c (Ph w V k))

variable {w : ℂ}

theorem Agr.trace {V : Window} {A B : Layer} (h : Agr w V A B) {z : ℂ} (hz : z ≠ w) : z ∈ B.trace ↔ inv w z ∈ A.trace := by
  have e : z ∈ dn w (P201.off ⊤ A) ↔ z ∈ P201.off (dn w ⊤) B := by rw [h.off]
  have h1 : z ∈ dn w (P201.off ⊤ A) ↔ inv w z ∉ A.trace :=
    ⟨fun h => h.2.2, fun h => ⟨hz, trivial, h⟩⟩
  have h2 : z ∈ P201.off (dn w ⊤) B ↔ z ∉ B.trace := ⟨fun h => h.2, fun h => ⟨⟨hz, trivial⟩, h⟩⟩
  rw [h1, h2] at e
  exact (not_iff_not.1 e).symm

/-- One bounded disk. -/
theorem loc_fresh (h1 : U6_1a) (V : Window) (hV : S43.BoundedDisk V) (c : ℝ) : ∀ᵐ k ∂gffLaw V (fun _ => c), Loc w V c k := by
  by_cases h0 : Org V
  swap
  · exact ae_of_all _ fun k h => absurd h h0
  have hg := heightGap_pos
  have hg2 : 0 < 2 * heightGap := by linarith
  filter_upwards [two_push (w := w) h1 (Or.inl hV) hV.2 h0 (m := c) hg2 hg2 (by linarith)] with T hT _
  obtain ⟨t1, t2, t3⟩ := hT
  refine ⟨t1, ?_, fun i hi => P1864.two_mean t2 t3 hi⟩
  ext z
  show (z ≠ w ∧ True ∧ inv w z ∉ _) ↔ (z ≠ w ∧ True) ∧ z ∉ _
  have := t2 z
  unfold rootLayer
  tauto

theorem dn_pull (V : Window) : dn w V = P38.conformalPullWindow (conf (w := w) ⊤) V := by
  ext z
  show (z ≠ w ∧ inv w z ∈ V) ↔ (z ≠ w ∧ True) ∧ inv w z ∈ V
  tauto

theorem measurable_dn : Measurable (dn w) := by
  rw [show dn w = P38.conformalPullWindow (conf (w := w) ⊤) from funext dn_pull]
  exact P38.measurable_conformalPullWindow _

theorem measurableSet_org : MeasurableSet {V : Window | Org V} := by
  have e : {V : Window | Org V} = {V : Window | (0 : ℂ) ∈ points V} ∪
      ⋃ n : {n : ℕ // (0 : ℂ) ∈ P201.bl n}, {V : Window | ((P201.bl n : Set ℂ) ∩ points V).Nonempty}ᶜ := by
    ext V
    simp only [Org, mem_ofPred_eq, mem_union, mem_iUnion, mem_compl_iff]
    refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨n, hn⟩ h => hn ?_⟩
    · obtain ⟨n, h1, h2⟩ := P201.exists_bl isClosed_closure.isOpen_compl h
      exact ⟨⟨n, h1⟩, fun ⟨x, hx, hx'⟩ => h2 hx (subset_closure hx')⟩
    · exact mem_closure_iff.1 h _ (P201.bl n).isOpen n.2
  rw [e]
  exact (P201.meas_mem 0).union (.iUnion fun n => (P202.meas_hit_window (P201.bl n).isOpen).compl)

theorem measurableSet_win_eq {Ω : Type} [MeasurableSpace Ω] {f g : Ω → Window} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  have e : {x | f x = g x} = ⋂ n, {x | (P201.bl n : Set ℂ) ⊆ points (f x) ↔ (P201.bl n : Set ℂ) ⊆ points (g x)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => by rw [h], fun h => TopologicalSpace.Opens.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)⟩
    · obtain ⟨n, h1, h2⟩ := P201.exists_bl (f x).isOpen hz
      exact (h n).1 h2 h1
    · obtain ⟨n, h1, h2⟩ := P201.exists_bl (g x).isOpen hz
      exact (h n).2 h2 h1
  rw [e]
  exact .iInter fun n => (hf (P201.meas_sub (P201.bl n).isOpen)).iff (hg (P201.meas_sub (P201.bl n).isOpen))

theorem loc_measurable (h1 : U6_1a) : P38.MeasurableLocalProperty (Loc w) := by
  intro U
  let A : Window × ℝ × Fld U → Layer := P202.firstLayer U
  let B : Window × ℝ × Fld U → Layer := fun p => P202.firstLayer (dn w U) (dn w p.1, p.2.1, Ph w U p.2.2)
  have mA : Measurable A := P202.measurable_firstLayer h1.1 U
  have mB : Measurable B := (P202.measurable_firstLayer h1.1 (dn w U)).comp
    ((measurable_dn.comp measurable_fst).prodMk (measurable_snd.fst.prodMk ((measurable_Ph U).comp measurable_snd.snd)))
  have mV : Measurable fun p : Window × ℝ × Fld U => p.1 := measurable_fst
  have mD : Measurable fun p : Window × ℝ × Fld U => dn w p.1 := measurable_dn.comp mV
  have hle : MeasurableSet {p : Window × ℝ × Fld U | p.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  have m1 : MeasurableSet {p : Window × ℝ × Fld U | (0 : ℂ) ∉ (A p).trace} := by
    convert (P201.meas_off.comp ((measurable_const (a := (⊤ : Window))).prodMk mA)) (P201.meas_mem 0) using 1
    ext p
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have m2 : MeasurableSet {p : Window × ℝ × Fld U | dn w (P201.off ⊤ (A p)) = P201.off (dn w ⊤) (B p)} :=
    measurableSet_win_eq (measurable_dn.comp (P201.meas_off.comp (measurable_const.prodMk mA)))
      (P201.meas_off.comp (measurable_const.prodMk mB))
  have m3 : MeasurableSet {p : Window × ℝ × Fld U | ∀ i, rationalPoint i ∈ dn w p.1 →
      layerMean (dn w p.1) (B p) (rationalPoint i) = layerMean p.1 (A p) (inv w (rationalPoint i))} := by
    simp only [ofPred_forall]
    exact .iInter fun i => P212.meas_imp (mD (P201.meas_mem _))
      (measurableSet_eq_fun (P201.meas_lm mD mB measurable_const) (P201.meas_lm mV mA measurable_const))
  convert hle.inter (P212.meas_imp (mV measurableSet_org) (m1.inter (m2.inter m3))) using 1
  ext p
  refine and_congr_right fun hp => imp_congr_right fun _ => ?_
  have eA : A p = rootLayer p.1 p.2.1 (restrictField p.1 p.2.2) := P202.firstLayer_of_le hp
  have eB : B p = rootLayer (dn w p.1) p.2.1 (Ph w p.1 (restrictField p.1 p.2.2)) := by
    rw [← Ph_restrict hp]; exact P202.firstLayer_of_le (dn_mono hp)
  rw [← eA, ← eB]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **All vertices.** -/
theorem ae_loc (h1 : U6_1a) (h2 : S43.U6_1a) {F : Window} (hF : S43.BoundedDisk F) (c : ℝ) :
    ∀ᵐ T ∂gffLaw F (fun _ => c), ∀ s, ActiveNode F c T s →
      Loc w (nodeState F c T s).1 (nodeState F c T s).2 (restrictField (nodeState F c T s).1 T) :=
  P38.ae_all_node_properties h2.1 (loc_measurable h1) (fun V hV c => loc_fresh h1 V hV c) hF c

/-! ### The vertices -/

section
variable {V : Window} {A B : Layer} (h : Agr w V A B)
include h

theorem cell_org {j : ℕ} (hV : Org V) : Org (cell V A j) := by
  rcases hV with h0 | h0
  · obtain ⟨i, hi⟩ := P202.exists_cell (V := V) (A := A) ⟨h0, h.org⟩
    by_cases e : i = j
    · exact Or.inl (e ▸ hi)
    · refine Or.inr fun hc => ?_
      obtain ⟨x, x1, x2⟩ := mem_closure_iff.1 hc _ (cell V A i).isOpen hi
      exact e (P202.cell_unique x1 x2)
  · exact Or.inr fun hc => h0 (closure_mono (fun x hx => (show x ∈ points V \ A.trace from (P202.points_offL V A) ▸ (P202.cell_le V A j hx)).1) hc)

theorem off_eq : points (dn w V) \ B.trace = points (dn w (offW V A)) := by
  ext z
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun h4 => h3 ((h.trace h1).2 h4)⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h4 => h3 ((h.trace h1).1 h4)⟩

theorem cell_dn {n j : ℕ} {z : ℂ} (hn : z ∈ points (cell (dn w V) B n)) (hj : inv w z ∈ points (cell V A j)) :
    cell (dn w V) B n = dn w (cell V A j) ∧ B.label n = A.label j := by
  have hn' := P202.index_of_mem hn
  have hi := P202.index_of_mem hj
  have hc : cell (dn w V) B n = dn w (cell V A j) := by
    refine TopologicalSpace.Opens.ext ?_
    show points (cell (dn w V) B n) = points (dn w (cell V A j))
    have hz : z ∈ points (dn w (offW V A)) := by
      rw [← off_eq h, ← P202.points_offL]; exact P202.cell_le _ _ _ hn
    rw [P202.points_cell hn'] at hn ⊢
    rw [connectedComponentIn_eq hn, off_eq h, dn_comp _ hz]
    rw [P202.points_cell hi] at hj
    ext x
    show _ ↔ x ≠ w ∧ inv w x ∈ points (cell V A j)
    rw [P202.points_cell hi, connectedComponentIn_eq hj]; rfl
  refine ⟨hc, ?_⟩
  have hq : rationalPoint n ∈ points (cell (dn w V) B n) := by
    rw [P202.points_cell hn']; exact mem_connectedComponentIn hn'.1
  have hq' := hq
  rw [hc] at hq'
  have := h.lab n hn'.1.1
  rwa [P202.layerMean_of_mem hq, P202.layerMean_of_mem hq'.2] at this

theorem cell_up {n : ℕ} (hn : CellIndex (dn w V) B n) : ∃ j, CellIndex V A j ∧ cell (dn w V) B n = dn w (cell V A j) ∧ B.label n = A.label j := by
  have hq : rationalPoint n ∈ points (cell (dn w V) B n) := by
    rw [P202.points_cell hn]; exact mem_connectedComponentIn hn.1
  have h1 := hn.1
  rw [off_eq h] at h1
  obtain ⟨j, hj⟩ := P202.exists_cell (V := V) (A := A) h1.2
  exact ⟨j, P202.index_of_mem hj, cell_dn h hq hj⟩

theorem cell_down {j : ℕ} (hj : CellIndex V A j) : ∃ n, CellIndex (dn w V) B n ∧ cell (dn w V) B n = dn w (cell V A j) ∧ B.label n = A.label j := by
  have hq : rationalPoint j ∈ points (cell V A j) := by
    rw [P202.points_cell hj]; exact mem_connectedComponentIn hj.1
  obtain ⟨u, hu, h0⟩ : ∃ u ∈ points (cell V A j), u ≠ 0 := by
    by_contra hh
    push Not at hh
    have : points (cell V A j) = {0} := subset_antisymm (fun x hx => hh x hx) fun x hx => by
      rw [mem_singleton_iff.1 hx, ← hh _ hq]; exact hq
    exact not_isOpen_singleton (0 : ℂ) (this ▸ (cell V A j).isOpen)
  have hr := ret_mem (w := w) hu h0
  have h2 : ret w u ∈ points (dn w V) \ B.trace := by
    rw [off_eq h]
    exact ⟨hr.1, show inv w (ret w u) ∈ points V \ A.trace from (P202.points_offL V A) ▸ (P202.cell_le V A j hr.2)⟩
  obtain ⟨n, hn⟩ := P202.exists_cell h2
  exact ⟨n, P202.index_of_mem hn, cell_dn h hn hr.2⟩

end

section
variable {F : Window} {c : ℝ} {T : Fld F}
  (H : ∀ s, ActiveNode F c T s → Loc w (nodeState F c T s).1 (nodeState F c T s).2 (restrictField (nodeState F c T s).1 T))
include H

/-- At a vertex the invariant holds. -/
theorem node_org (h0 : Org F) (s : List ℕ) (hs : ActiveNode F c T s) : Org (nodeState F c T s).1 := by
  induction s with
  | nil => exact h0
  | cons i s ih => exact cell_org (H s hs.1 (ih hs.1)) (ih hs.1)

theorem layer_at {s : List ℕ} (h0 : Org F) (hs : ActiveNode F c T s) {t : List ℕ}
    (e : nodeState (dn w F) c (Ph w F T) t = (dn w (nodeState F c T s).1, (nodeState F c T s).2)) :
    Agr w (nodeState F c T s).1 (P38.nodeLayer F c T s) (P38.nodeLayer (dn w F) c (Ph w F T) t) := by
  have := H s hs (node_org H h0 s hs)
  unfold P38.nodeLayer
  dsimp only
  rw [e]
  dsimp only
  rw [Ph_restrict (P38.node_domain_subset_root F c T s)]
  exact this

/-- **Every vertex has an image.** -/
theorem down (h0 : Org F) (s : List ℕ) (hs : ActiveNode F c T s) : ∃ t, ActiveNode (dn w F) c (Ph w F T) t ∧ t.length = s.length ∧
    nodeState (dn w F) c (Ph w F T) t = (dn w (nodeState F c T s).1, (nodeState F c T s).2) := by
  induction s with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons i s ih =>
    obtain ⟨t, h1, h2, h3⟩ := ih hs.1
    obtain ⟨n, n1, n2, n3⟩ := cell_down (layer_at H h0 hs.1 h3) hs.2
    refine ⟨n :: t, ⟨h1, ?_⟩, by simp [h2], ?_⟩
    · rw [h3]; exact n1
    · show (cell (nodeState (dn w F) c (Ph w F T) t).1 (P38.nodeLayer (dn w F) c (Ph w F T) t) n, (P38.nodeLayer (dn w F) c (Ph w F T) t).label n) =
        (dn w (cell (nodeState F c T s).1 (P38.nodeLayer F c T s) i), (P38.nodeLayer F c T s).label i)
      rw [n3, h3]; exact Prod.ext n2 rfl

/-- **Every vertex of the image is an image.** -/
theorem up (h0 : Org F) (t : List ℕ) (ht : ActiveNode (dn w F) c (Ph w F T) t) : ∃ s, ActiveNode F c T s ∧ s.length = t.length ∧
    nodeState (dn w F) c (Ph w F T) t = (dn w (nodeState F c T s).1, (nodeState F c T s).2) := by
  induction t with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons n t ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih ht.1
    have hn := ht.2
    rw [h3] at hn
    obtain ⟨i, n1, n2, n3⟩ := cell_up (layer_at H h0 h1 h3) hn
    refine ⟨i :: s, ⟨h1, n1⟩, by simp [h2], ?_⟩
    show (cell (nodeState (dn w F) c (Ph w F T) t).1 (P38.nodeLayer (dn w F) c (Ph w F T) t) n, (P38.nodeLayer (dn w F) c (Ph w F T) t).label n) =
        (dn w (cell (nodeState F c T s).1 (P38.nodeLayer F c T s) i), (P38.nodeLayer F c T s).label i)
    rw [n3, h3]; exact Prod.ext n2 rfl

end

end CriticalFK.P1964
