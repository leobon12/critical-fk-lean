import CriticalFK.P209Read
import CriticalFK.P209Pole
import CriticalFK.P201Conn

/-! P209: what holds for the first layer on each side of almost every wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The first layer of a field in a window. -/
def fl (U : Window) (c : ℝ) (k : PlaneField) : Layer := tv U c (restrictField U k)

/-- The first layer on a side of a wall of the field. -/
def lyr (J : AuxiliaryField) (W : Wall) (s : Side) : Layer := fl (sideWindow W s) (W.datum s) (liftAtWall J W)

theorem lyr_eq (J : AuxiliaryField) (S : WallSystem) (W : Wall) (s : Side) : sideLayer ((J, S), W) s = lyr J W s := rfl

theorem lyr_same (J : AuxiliaryField) {W V : Wall} (h : SameWall W V) (s : Side) : lyr J W s = lyr J V s := by
  unfold lyr sideWindow
  rw [P208.sameWall_side h, P208.sameWall_datum h, P208.sameWall_liftAtWall h]

/-- The windows with connected complement, one of the two sides being bounded. -/
def Ring : Set Window := {O | Bornology.IsBounded (O : Set ℂ) ∧ IsConnected (O : Set ℂ)ᶜ} ∪
  {O | Bornology.IsBounded (O : Set ℂ)ᶜ ∧ IsConnected (O : Set ℂ)ᶜ}

/-- The good event. -/
def Rs (s : Side) : Set (Wall × PlaneField) :=
  {x | (∀ i, CellIndex (sw s x.1) (lay s x) i →
    ((lay s x).label i = x.1.datum s - 2 * heightGap ∨ (lay s x).label i = x.1.datum s + 2 * heightGap) ∧
    (Tame (cell (sw s x.1) (lay s x) i) → Reads (cell (sw s x.1) (lay s x) i) x.2 ((lay s x).label i))) ∧
    offL (sw s x.1) (lay s x) ∈ Ring}

/-- Cells of a random window and a random layer. -/
theorem meas_cell {α : Type} [MeasurableSpace α] {U : α → Window} {A : α → Layer} (hU : Measurable U)
    (hA : Measurable A) (i : ℕ) : Measurable fun x => cell (U x) (A x) i := by
  have h := measurable_cell i
  generalize hg : (fun p : Window × Layer => cell p.1 p.2 i) = g at h
  have e : (fun x => cell (U x) (A x) i) = fun x => g (U x, A x) := by rw [← hg]
  rw [e]
  exact h.comp (hU.prodMk hA)

theorem ms_win (s : Side) : Measurable fun x : Wall × PlaneField => sw s x.1 := (measurable_sw s).comp measurable_fst

theorem ms_pair (ha : U6_1a) (s : Side) : Measurable fun x : Wall × PlaneField => (sw s x.1, lay s x) :=
  (ms_win s).prodMk (measurable_lay ha s)

theorem ms_lab (ha : U6_1a) (s : Side) (i : ℕ) : Measurable fun x : Wall × PlaneField => (lay s x).label i :=
  (measurable_label_apply i).comp (measurable_lay ha s)

theorem ms_cell (ha : U6_1a) (s : Side) (i : ℕ) :
    Measurable fun x : Wall × PlaneField => cell (sw s x.1) (lay s x) i :=
  meas_cell (U := fun x : Wall × PlaneField => sw s x.1) (A := lay s) (ms_win s) (measurable_lay ha s) i

theorem ms_read (ha : U6_1a) (s : Side) (i : ℕ) :
    MeasurableSet {x : Wall × PlaneField | Reads (cell (sw s x.1) (lay s x) i) x.2 ((lay s x).label i)} := by
  have h := (((ms_cell ha s i).prodMk measurable_snd).prodMk (ms_lab ha s i))
  exact h (measurableSet_reads ⊤)

theorem ms_ring (ha : U6_1a) (s : Side) : MeasurableSet {x : Wall × PlaneField | offL (sw s x.1) (lay s x) ∈ Ring} := by
  have h := measurable_offL.comp (ms_pair ha s)
  exact h (P201.meas_ring1.union P201.meas_ring2)

theorem ms_val (ha : U6_1a) (s : Side) (i : ℕ) : MeasurableSet {x : Wall × PlaneField |
    (lay s x).label i = x.1.datum s - 2 * heightGap ∨ (lay s x).label i = x.1.datum s + 2 * heightGap} := by
  have hd : Measurable fun x : Wall × PlaneField => x.1.datum s := (measurable_datum s).comp measurable_fst
  exact (measurableSet_eq_fun (ms_lab ha s i) (hd.sub_const _)).union
    (measurableSet_eq_fun (ms_lab ha s i) (hd.add_const _))

theorem measurableSet_rs (ha : U6_1a) (s : Side) : MeasurableSet (Rs s) := by
  have e : Rs s = (⋂ i, ({x : Wall × PlaneField | CellIndex (sw s x.1) (lay s x) i}ᶜ ∪
      ({x | (lay s x).label i = x.1.datum s - 2 * heightGap ∨ (lay s x).label i = x.1.datum s + 2 * heightGap} ∩
      ({x | Tame (cell (sw s x.1) (lay s x) i)}ᶜ ∪
        {x | Reads (cell (sw s x.1) (lay s x) i) x.2 ((lay s x).label i)})))) ∩
      {x | offL (sw s x.1) (lay s x) ∈ Ring} := by
    ext x
    simp only [Rs, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.union ?_ (MeasurableSet.inter (ms_val ha s i) ?_)).inter (ms_ring ha s)
  · exact ((ms_pair ha s) (measurableSet_cellIndex i)).compl
  · exact ((ms_cell ha s i) measurableSet_tame).compl.union (ms_read ha s i)

/-- The fibre statement for the reading. -/
theorem fibre_reads (ha : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    ∀ᵐ h ∂gffLaw V fun _ => c, ∀ i, CellIndex V (tv V c h) i → Tame (cell V (tv V c h) i) →
      Reads (cell V (tv V c h) i) h ((tv V c h).label i) := by
  have := prob_pair ha hV c
  let E : Set (Layer × Fld V) := {q | ¬ ∀ i, CellIndex V q.1 i → Tame (cell V q.1 i) → Reads (cell V q.1 i) q.2 (q.1.label i)}
  have hc : ∀ i, Measurable fun q : Layer × Fld V => cell V q.1 i := fun i =>
    (measurable_cell i).comp ((measurable_const (a := V)).prodMk measurable_fst)
  have hE : MeasurableSet E := by
    have e : E = ⋃ i, {q : Layer × Fld V | CellIndex V q.1 i} ∩ ({q | Tame (cell V q.1 i)} ∩
        {q | Reads (cell V q.1 i) q.2 (q.1.label i)}ᶜ) := by
      ext q; simp only [E, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff]; push Not; rfl
    rw [e]
    exact MeasurableSet.iUnion fun i => (meas_index V i).inter (((hc i) measurableSet_tame).inter
      ((((hc i).prodMk measurable_snd).prodMk ((measurable_label_apply i).comp measurable_fst))
        (measurableSet_reads V)).compl)
  have h1 := joint_apply ha hV c hE
  rw [ae_iff]
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  rw [lintegral_eq_zero_iff' ?_]
  · filter_upwards [ae_good ha hV c] with x hx
    show fibre V (pairLaw V c) x.2 (Prod.mk x.2 ⁻¹' E) = 0
    have h2 : ∀ᵐ h ∂fibre V (pairLaw V c) x.2, ∀ i, CellIndex V x.2 i → Tame (cell V x.2 i) →
        Reads (cell V x.2 i) h (x.2.label i) := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : CellIndex V x.2 i
      · by_cases ht : Tame (cell V x.2 i)
        · exact (reads_ae (cell_le' V x.2 i) (admissible_of_dirichlet (hx.2.1 i hi)) ht (hx.2.2 i hi)).mono
            fun _ h _ _ => h
        · exact ae_of_all _ fun _ _ h => absurd h ht
      · exact ae_of_all _ fun _ h => absurd h hi
    exact ae_iff.1 h2
  · exact ((Kernel.measurable_kernel_prodMk_left hE).comp measurable_snd).aemeasurable

theorem ae_rs (ha : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂cam p, (x.2, liftAtWall x.1.1 x.2) ∈ Rs s := by
  have key := side_transfer hb p s (measurableSet_rs ha s) fun W hW hp Q hQ hQs => by
    set V := sideWindow W s with hVdef
    have hD : IsDirichletDomain V := side_dirichlet hW hp s
    have hP := pair_coupling ha hD (W.datum s)
    have hm := (measurable_pair ha hD (W.datum s)).aemeasurable (μ := gffLaw V fun _ => W.datum s)
    have h1 := hP.2.2.1
    have h2 := ae_bounded_trace hD hP
    unfold pairLaw at h1 h2
    have h3 := (ae_of_ae_map hm h1).and ((ae_of_ae_map hm h2).and (fibre_reads ha hD (W.datum s)))
    rw [← hQs] at h3
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3] with k ⟨⟨_, _, a, b⟩, c, d⟩
    show (∀ i, _) ∧ _
    simp only [lay_eq hW, sw_eq hW]
    refine ⟨fun i hi => ⟨b i hi, fun ht => (restrict_read (cell_le' _ _ i) ht k _).1 (d i hi ht)⟩, ?_⟩
    have e : ((offL V (tv V (W.datum s) (restrictField V k)) : Window) : Set ℂ)ᶜ =
        (tv V (W.datum s) (restrictField V k)).trace ∪ (points V)ᶜ := by
      show (points (offL _ _))ᶜ = _
      rw [points_offL]
      ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_union, not_and_or, not_not]; exact or_comm
    by_cases hB : Bornology.IsBounded (points V)
    · exact Or.inl ⟨hB.subset fun z hz => offL_le V _ hz, e ▸ a⟩
    · have h4 : ∃ f, IsUniformization f disc (onSphere V ∪ {pole}) := by
        rcases hD with h | h
        · exact absurd h.2 hB
        · exact h
      refine Or.inr ⟨?_, e ▸ a⟩
      show Bornology.IsBounded ((offL V _ : Window) : Set ℂ)ᶜ
      rw [e]
      exact c.union (bounded_compl h4)
  filter_upwards [key, ae_no_pole ha hb p] with x h1 h2 using h1 h2

/-- The two sides of a wall of the field. -/
structure SideOk (J : AuxiliaryField) (W : Wall) (s : Side) : Prop where
  label : ∀ i, CellIndex (sideWindow W s) (lyr J W s) i →
    (lyr J W s).label i = W.datum s - 2 * heightGap ∨ (lyr J W s).label i = W.datum s + 2 * heightGap
  read : ∀ i, CellIndex (sideWindow W s) (lyr J W s) i → Tame (cell (sideWindow W s) (lyr J W s) i) →
    Reads (cell (sideWindow W s) (lyr J W s) i) (liftAtWall J W) ((lyr J W s).label i)
  conn : IsConnected (points (offL (sideWindow W s) (lyr J W s)))ᶜ
  tame : Tame (sideWindow W s)
  self : Reads (sideWindow W s) (liftAtWall J W) (W.datum s)

theorem ae_self (ha : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂cam p, Reads (sideWindow x.2 s) (liftAtWall x.1.1 x.2) (x.2.datum s) := by
  have hR : MeasurableSet {x : Wall × PlaneField | Tame (sw s x.1) → Reads (sw s x.1) x.2 (x.1.datum s)} := by
    have hw : Measurable fun x : Wall × PlaneField => sw s x.1 := (measurable_sw s).comp measurable_fst
    have hd : Measurable fun x : Wall × PlaneField => x.1.datum s := (measurable_datum s).comp measurable_fst
    have e : {x : Wall × PlaneField | Tame (sw s x.1) → Reads (sw s x.1) x.2 (x.1.datum s)} =
        {x | Tame (sw s x.1)}ᶜ ∪ {x | Reads (sw s x.1) x.2 (x.1.datum s)} := by
      ext x; exact imp_iff_not_or
    rw [e]
    exact (hw measurableSet_tame).compl.union (((hw.prodMk measurable_snd).prodMk hd) (measurableSet_reads ⊤))
  have h1 := side_transfer hb p s hR fun W hW hp Q hQ hQs => by
    by_cases ht : Tame (sideWindow W s)
    · filter_upwards [reads_ae le_top (sideWindow_adm hW s) ht hQs] with k hk
      show _ → _
      simp only [sw_eq hW]; exact fun _ => hk
    · refine ae_of_all _ fun k => ?_
      show _ → _
      simp only [sw_eq hW]; exact fun h => absurd h ht
  filter_upwards [h1, ae_no_pole ha hb p, ae_tame ha hb p, ae_valid hb p] with x a b c d
  have h2 := a b
  simp only [sw_eq d.1] at h2
  exact h2 (c s)

theorem ae_sideOk (ha : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) : ∀ᵐ x ∂cam p, SideOk x.1.1 x.2 s := by
  filter_upwards [ae_rs ha hb p s, ae_self ha hb p s, ae_tame ha hb p, ae_valid hb p] with x a b c d
  have e : lay s (x.2, liftAtWall x.1.1 x.2) = lyr x.1.1 x.2 s := lay_eq d.1 _
  obtain ⟨a1, a2⟩ := a
  simp only [e, sw_eq d.1] at a1 a2
  exact ⟨fun i hi => (a1 i hi).1, fun i hi => (a1 i hi).2, a2.elim (fun h => h.2) fun h => h.2, c s, b⟩

end CriticalFK.P209
