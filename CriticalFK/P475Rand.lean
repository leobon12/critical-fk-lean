import CriticalFK.P475Disk
import CriticalFK.P475Geom

/-! P475: **the regions of one exploration and the cells of the layer, for random marks**: the statement of `P475Disk` in terms of Borel functions of
the exploration and the field, hence for almost all inputs near the critical disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S07 (geometricMarks freshMarked)
open S05 (rawCut MarkedD Geometry PinchDisk)

/-! ## Borel -/

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {W : Ω → Window} {L B : Ω → Layer} {J : Ω → Fld dWin}

theorem meas_tv (h1 : P201.TV) (b : ℝ) (mW : Measurable W) (hW : ∀ ω, W ω ≤ dWin) (mJ : Measurable J) :
    Measurable fun ω => tv (W ω) b (restrictField (W ω) (J ω)) := by
  have h := (P202.measurable_firstLayer h1.1 dWin).comp (mW.prodMk ((measurable_const (a := b)).prodMk mJ))
  convert h using 2 with ω
  exact (P202.firstLayer_of_le (U := dWin) (p := (W ω, b, J ω)) (hW ω)).symm

theorem meas_tv0 (h1 : P201.TV) (b : ℝ) (mJ : Measurable J) : Measurable fun ω => tv dWin b (J ω) := by
  have h := meas_tv h1 b (measurable_const (a := dWin)) (fun _ => le_rfl) mJ
  convert h using 2 with ω
  rw [IGBlueprint.Lib.N21_2.restrictField_self]

theorem win_inf {V V' : Window} : V ⊓ V' = V ↔ V ≤ V' := inf_eq_left

theorem inside_iff {W : Window} {A B : Layer} : Inside dWin W A B ↔
    P201.off dWin A ⊓ W = P201.off W B ∧ ∀ m, rationalPoint m ∈ P201.off W B →
      layerMean dWin A (rationalPoint m) = layerMean W B (rationalPoint m) ∧
      ∀ k, rationalPoint m ∈ P201.cel (P201.off dWin A) k → P201.cel (P201.off dWin A) k ⊓ W = P201.cel (P201.off dWin A) k := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨TopologicalSpace.Opens.ext (Set.ext fun z => ?_), fun m hm => ⟨h2 _ hm, fun k hk => win_inf.2 ?_⟩⟩
    · exact ⟨fun h => (h1 z h.2).1 h.1, fun h => ⟨(h1 z (P201.off_le _ _ h)).2 h, P201.off_le _ _ h⟩⟩
    · obtain ⟨k1, k2, -⟩ := P201.mem_cel.1 hk
      intro z hz
      refine h3 _ hm ?_
      rw [← cel_comp k1, k2]; exact hz
  · rintro ⟨h1, h2⟩
    have h1' : ∀ z ∈ W, z ∈ P201.off dWin A ↔ z ∈ P201.off W B := fun z hz => by
      rw [← h1]; exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
    have key : ∀ z ∈ P201.off W B, ∃ m, rationalPoint m ∈ P201.off W B ∧ rationalPoint m ∈ connectedComponentIn (P201.off W B : Set ℂ) z ∧
        rationalPoint m ∈ connectedComponentIn (P201.off dWin A : Set ℂ) z := fun z hz => by
      obtain ⟨m, hm⟩ := P112.exists_probe (P201.off W B).isOpen.connectedComponentIn ⟨z, mem_connectedComponentIn hz⟩
      refine ⟨m, connectedComponentIn_subset _ _ hm, hm, connectedComponentIn_mono _ (fun w hw => ?_) hm⟩
      exact (h1' w (P201.off_le _ _ hw)).2 hw
    refine ⟨h1', fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨m, k1, k2, k3⟩ := key z hz
      rw [← comp_mean hz k2, ← comp_mean ((h1' z (P201.off_le _ _ hz)).2 hz) k3]
      exact (h2 m k1).1
    · obtain ⟨m, k1, k2, k3⟩ := key z hz
      have hm := connectedComponentIn_subset _ _ k3
      rw [connectedComponentIn_eq k3, ← cel_comp hm]
      exact win_inf.1 ((h2 m k1).2 _ (P201.mem_cel_ix hm))

theorem meas_inside (mW : Measurable W) (mL : Measurable L) (mB : Measurable B) :
    MeasurableSet {ω | Inside dWin (W ω) (L ω) (B ω)} := by
  have m1 : Measurable fun ω => P201.off dWin (L ω) := P201.meas_offU.comp mL
  have m2 : Measurable fun ω => P201.off (W ω) (B ω) := P201.meas_off.comp (mW.prodMk mB)
  have m3 : ∀ k, Measurable fun ω => P201.cel (P201.off dWin (L ω)) k := fun k => (P201.meas_cel k).comp m1
  let Q : ℕ → ℕ → Ω → Prop := fun m k ω => rationalPoint m ∈ P201.cel (P201.off dWin (L ω)) k →
    P201.cel (P201.off dWin (L ω)) k ⊓ W ω = P201.cel (P201.off dWin (L ω)) k
  let R : ℕ → Ω → Prop := fun m ω => rationalPoint m ∈ P201.off (W ω) (B ω) →
    layerMean dWin (L ω) (rationalPoint m) = layerMean (W ω) (B ω) (rationalPoint m) ∧ ∀ k, Q m k ω
  have hQ : ∀ m k, MeasurableSet {ω | Q m k ω} := fun m k => by
    have e : {ω | Q m k ω} = {ω | rationalPoint m ∈ P201.cel (P201.off dWin (L ω)) k}ᶜ ∪
        {ω | P201.cel (P201.off dWin (L ω)) k ⊓ W ω = P201.cel (P201.off dWin (L ω)) k} := by ext ω; exact imp_iff_not_or
    rw [e]
    exact (P201.meas_mem3 (m3 k) measurable_const).compl.union (P106.measurableSet_eq_win (P106.measurable_inter (m3 k) mW) (m3 k))
  have hR : ∀ m, MeasurableSet {ω | R m ω} := fun m => by
    have e : {ω | R m ω} = {ω | rationalPoint m ∈ P201.off (W ω) (B ω)}ᶜ ∪
        ({ω | layerMean dWin (L ω) (rationalPoint m) = layerMean (W ω) (B ω) (rationalPoint m)} ∩ ⋂ k, {ω | Q m k ω}) := by
      ext ω
      rw [mem_union, mem_inter_iff, mem_iInter]
      exact imp_iff_not_or
    rw [e]
    exact (P201.meas_mem3 m2 measurable_const).compl.union ((measurableSet_eq_fun (P201.meas_lm measurable_const mL measurable_const)
      (P201.meas_lm mW mB measurable_const)).inter (MeasurableSet.iInter (hQ m)))
  have e : {ω | Inside dWin (W ω) (L ω) (B ω)} = {ω | P201.off dWin (L ω) ⊓ W ω = P201.off (W ω) (B ω)} ∩ ⋂ m, {ω | R m ω} := by
    ext ω
    rw [mem_inter_iff, mem_iInter]
    exact inside_iff
  rw [e]
  exact (P106.measurableSet_eq_win (P106.measurable_inter m1 mW) m2).inter (MeasurableSet.iInter hR)

end Meas

/-! ## The statement for the exploration of a marked disk -/

/-- As `Kids`, for a marked disk. -/
structure RawK (b : ℝ) (p : Cs) (J : Fld dWin) : Prop where
  pos : ∀ n x, rawCut 2 p.1 p.2 n = some x → x.positive = true → (x.chart '' points dWin, cutConst b x) ∈ Cells dWin (tv dWin b J)
  neg : ∀ n x, rawCut 2 p.1 p.2 n = some x → x.positive = false →
    Inside dWin (wimg x.chart) (tv dWin b J) (tv (wimg x.chart) b (restrictField (wimg x.chart) J))
  all : ∀ q ∈ Cells dWin (tv dWin b J), ∃ n x, rawCut 2 p.1 p.2 n = some x ∧ q.1 ⊆ x.chart '' points dWin

theorem marks_raw (d : MarkedD) {g : Geometry} {i : ℕ} {ch : PinchDisk S05.D} (e : rawCut 2 (geometricMarks d.1.2 d.2) g i = some ch) :
    ∃ ch', rawCut 2 d g i = some ch' ∧ ch'.chart = ch.chart := by
  unfold rawCut at e ⊢
  simp only at e ⊢
  split at e
  · rename_i hh
    obtain rfl := Option.some.inj e
    exact ⟨_, ite_eq_left hh, rfl⟩
  · cases e

theorem Kids.raw {b : ℝ} {d : MarkedD} {J : Fld dWin} (h : Kids b d.1.2 d.2 J) : RawK b (signedSample b (d, J)) J := by
  have hc : ∀ {x x' : PinchDisk S05.D}, x'.side = x.side → x'.positive = x.positive → cutConst b x' = cutConst b x := fun e1 e2 => by
    unfold cutConst; rw [e1, e2]
  refine ⟨fun n x hx hp => ?_, fun n x hx hp => ?_, fun q hq => ?_⟩
  · obtain ⟨x', e, -, e2, e3, e4⟩ := raw_marks _ hx
    rw [← e2, ← hc e3 e4]; exact h.pos n x' e (e4.trans hp)
  · obtain ⟨x', e, -, e2, e3, e4⟩ := raw_marks _ hx
    rw [← e2]; exact h.neg n x' e (e4.trans hp)
  · obtain ⟨n, x, e, h1⟩ := h.all q hq
    obtain ⟨x', e', e2⟩ := marks_raw d e
    exact ⟨n, x', e', by rw [e2]; exact h1⟩

section Set
variable {M : Measure Cs} (D : ∀ n, Data n M) (b : ℝ)

/-- The clause of a region. -/
def Cl (n : ℕ) (q : Cs × Fld dWin) : Prop := q.1 ∈ (D n).V →
  (((D n).k q.1 ≠ 0 → ∃ m, CellIndex dWin (tv dWin b q.2) m ∧ P201.cel (P201.off dWin (tv dWin b q.2)) m = wimg ((D n).C q.1) ∧
      (tv dWin b q.2).label m = b + (D n).k q.1) ∧
    ((D n).k q.1 = 0 → Inside dWin (wimg ((D n).C q.1)) (tv dWin b q.2) (tv (wimg ((D n).C q.1)) b (restrictField (wimg ((D n).C q.1)) q.2))))

/-- The clause of a cell. -/
def Cl' (m : ℕ) (q : Cs × Fld dWin) : Prop := CellIndex dWin (tv dWin b q.2) m →
  ∃ n, q.1 ∈ (D n).V ∧ P201.cel (P201.off dWin (tv dWin b q.2)) m ⊓ wimg ((D n).C q.1) = P201.cel (P201.off dWin (tv dWin b q.2)) m

theorem meas_cl (h1 : P201.TV) (n : ℕ) : MeasurableSet {q | Cl D b n q} := by
  have mL := meas_tv0 h1 b (measurable_snd (α := Cs) (β := Fld dWin))
  have mW : Measurable fun q : Cs × Fld dWin => wimg ((D n).C q.1) := (meas_wimg (D n).conf (D n).mch).comp measurable_fst
  have mB := meas_tv h1 b mW (fun q => wimg_le ((D n).conf q.1)) measurable_snd
  have mO : Measurable fun q : Cs × Fld dWin => P201.off dWin (tv dWin b q.2) := P201.meas_offU.comp mL
  have mk : Measurable fun q : Cs × Fld dWin => (D n).k q.1 := (D n).mc.comp measurable_fst
  have m1 : MeasurableSet {q : Cs × Fld dWin | (D n).k q.1 = 0} := mk (measurableSet_singleton 0)
  have m2 : ∀ m, MeasurableSet {q : Cs × Fld dWin | CellIndex dWin (tv dWin b q.2) m ∧
      P201.cel (P201.off dWin (tv dWin b q.2)) m = wimg ((D n).C q.1) ∧ (tv dWin b q.2).label m = b + (D n).k q.1} := fun m =>
    MeasurableSet.inter (mO (P201.meas_idx m)) (MeasurableSet.inter (P106.measurableSet_eq_win ((P201.meas_cel m).comp mO) mW)
      (measurableSet_eq_fun ((P201.meas_lab m).comp mL) (measurable_const.add mk)))
  have e : {q | Cl D b n q} = {q : Cs × Fld dWin | q.1 ∈ (D n).V}ᶜ ∪ (({q : Cs × Fld dWin | (D n).k q.1 = 0} ∪
      ⋃ m, {q : Cs × Fld dWin | CellIndex dWin (tv dWin b q.2) m ∧
      P201.cel (P201.off dWin (tv dWin b q.2)) m = wimg ((D n).C q.1) ∧ (tv dWin b q.2).label m = b + (D n).k q.1}) ∩
      ({q : Cs × Fld dWin | (D n).k q.1 = 0}ᶜ ∪ {q : Cs × Fld dWin | Inside dWin (wimg ((D n).C q.1)) (tv dWin b q.2)
        (tv (wimg ((D n).C q.1)) b (restrictField (wimg ((D n).C q.1)) q.2))})) := by
    ext q
    rw [mem_union, mem_inter_iff, mem_union, mem_union, mem_iUnion]
    refine imp_iff_not_or.trans (or_congr Iff.rfl (and_congr ?_ imp_iff_not_or))
    exact (imp_iff_not_or).trans (or_congr not_not Iff.rfl)
  rw [e]
  exact (measurable_fst (D n).mV).compl.union ((m1.union (MeasurableSet.iUnion m2)).inter
    (m1.compl.union (meas_inside mW mL mB)))

theorem meas_cl' (h1 : P201.TV) (m : ℕ) : MeasurableSet {q | Cl' D b m q} := by
  have mL := meas_tv0 h1 b (measurable_snd (α := Cs) (β := Fld dWin))
  have mO : Measurable fun q : Cs × Fld dWin => P201.off dWin (tv dWin b q.2) := P201.meas_offU.comp mL
  have mc := (P201.meas_cel m).comp mO
  have m2 : ∀ n, MeasurableSet {q : Cs × Fld dWin | q.1 ∈ (D n).V ∧ P201.cel (P201.off dWin (tv dWin b q.2)) m ⊓ wimg ((D n).C q.1) =
      P201.cel (P201.off dWin (tv dWin b q.2)) m} := fun n =>
    (measurable_fst (D n).mV).inter (P106.measurableSet_eq_win (P106.measurable_inter mc ((meas_wimg (D n).conf (D n).mch).comp measurable_fst)) mc)
  have e : {q | Cl' D b m q} = {q : Cs × Fld dWin | CellIndex dWin (tv dWin b q.2) m}ᶜ ∪ ⋃ n, {q : Cs × Fld dWin | q.1 ∈ (D n).V ∧
      P201.cel (P201.off dWin (tv dWin b q.2)) m ⊓ wimg ((D n).C q.1) = P201.cel (P201.off dWin (tv dWin b q.2)) m} := by
    ext q
    rw [mem_union, mem_iUnion]
    exact imp_iff_not_or
  rw [e]
  exact (mO (P201.meas_idx m)).compl.union (MeasurableSet.iUnion m2)

variable {D b}

/-- The point is typical for the data of the child `n`. -/
def Typ (D : ∀ n, Data n M) (p : Cs) : Prop := ∀ n, (Has n p ↔ p ∈ (D n).V) ∧ ∀ x, rawCut 2 p.1 p.2 n = some x →
  (∀ b, S44.cutConst b x = b + (D n).k p) ∧ x.chart = (D n).C p

theorem ae_typ (D : ∀ n, Data n M) : ∀ᵐ p ∂M, Typ D p := by
  refine ae_all_iff.2 fun n => ?_
  filter_upwards [(D n).spec, (D n).chart] with p h1 h2
  exact ⟨h1.1, fun x hx => ⟨(h1.2 x hx).1, h2 x hx⟩⟩

theorem pos_iff {p : Cs} (h : Typ D p) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 p.1 p.2 n = some x) :
    x.positive = true ↔ (D n).k p ≠ 0 := by
  have h1 := ((h n).2 x hx).1 0
  rw [zero_add] at h1
  have hg := P201.gap_pos
  rw [← h1]; unfold cutConst
  by_cases hp : x.positive = true
  · rw [ite_eq_left hp]; refine iff_of_true hp ?_; split_ifs <;> intro k <;> linarith
  · rw [ite_eq_right hp]; exact iff_of_false hp fun k => k rfl

theorem rawK_iff {p : Cs} {J : Fld dWin} (h : Typ D p) : RawK b p J ↔ (∀ n, Cl D b n (p, J)) ∧ ∀ m, Cl' D b m (p, J) := by
  have ex : ∀ n, p ∈ (D n).V → ∃ x, rawCut 2 p.1 p.2 n = some x := fun n hn => Option.isSome_iff_exists.1 ((h n).1.2 hn)
  constructor
  · intro K
    refine ⟨fun n hn => ?_, fun m hm => ?_⟩
    · obtain ⟨x, hx⟩ := ex n hn
      obtain ⟨e1, e2⟩ := (h n).2 x hx
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · obtain ⟨m, hm, e⟩ := K.pos n x hx ((pos_iff h hx).2 hk)
        refine ⟨m, hm, TopologicalSpace.Opens.ext ?_, ?_⟩
        · refine Eq.trans ?_ (wimg_pts ((D n).conf p)).symm
          have := congrArg Prod.fst e
          rw [P201.cell_eq] at this
          rw [← e2]; exact this.symm
        · exact (congrArg Prod.snd e).symm.trans (e1 b)
      · have := K.neg n x hx (by
          by_contra k; exact (pos_iff h hx).1 (by simpa using k) hk)
        rw [e2] at this; exact this
    · obtain ⟨n, x, hx, hs⟩ := K.all _ ⟨m, hm, rfl⟩
      obtain ⟨e1, e2⟩ := (h n).2 x hx
      refine ⟨n, (h n).1.1 (Option.isSome_iff_exists.2 ⟨x, hx⟩), win_inf.2 fun z hz => ?_⟩
      have h3 : z ∈ x.chart '' points dWin := hs (P201.mem_cell.2 hz)
      rw [e2, ← wimg_pts ((D n).conf p)] at h3; exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨fun n x hx hp => ?_, fun n x hx hp => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := (h n).2 x hx
      obtain ⟨m, hm, k1, k2⟩ := (h1 n ((h n).1.1 (Option.isSome_iff_exists.2 ⟨x, hx⟩))).1 ((pos_iff h hx).1 hp)
      refine ⟨m, hm, Prod.ext ?_ ((e1 b).trans k2.symm)⟩
      show _ = points (cell dWin _ m)
      rw [P201.cell_eq, k1, wimg_pts ((D n).conf p), e2]
    · obtain ⟨e1, e2⟩ := (h n).2 x hx
      have := (h1 n ((h n).1.1 (Option.isSome_iff_exists.2 ⟨x, hx⟩))).2 (by
        by_contra k; rw [(pos_iff h hx).2 k] at hp; cases hp)
      rw [e2]; exact this
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨n, hn, k⟩ := h2 m hm
      obtain ⟨x, hx⟩ := ex n hn
      refine ⟨n, x, hx, fun z hz => ?_⟩
      have h3 := win_inf.1 k (P201.mem_cell.1 hz)
      rw [((h n).2 x hx).2, ← wimg_pts ((D n).conf p)]; exact h3

end Set

/-- **The regions of the exploration and the cells of the layer, for almost all inputs near the critical disks.** -/
theorem always_raw (I : Inp) (hG : Q13_grid) : Always fun b d u J => RawK b (signedSample b (freshMarked d u, J)) J := by
  intro ρ _ hρ μ _ hn b
  have hTV : P201.TV := ⟨I.tv.1, I.tv.2.1⟩
  have hP := level_prob b
  have hm := mkd_marks (hn.ok hρ)
  let D : ∀ n, Data n ((mkd μ).prod critLaw) := fun n => (exists_data I.map hm n).some
  have a1 : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), Typ D (signedSample b w) :=
    ae_pull (sample_meas I.transport b) (sample_law I.transport b _ hm) (ae_typ D)
  let E : Set (Cs × Fld dWin) := {q | (∀ n, Cl D b n q) ∧ ∀ m, Cl' D b m q}
  have mE : MeasurableSet E := by
    have e : E = (⋂ n, {q | Cl D b n q}) ∩ ⋂ m, {q | Cl' D b m q} := by
      ext q; rw [mem_inter_iff, mem_iInter, mem_iInter]; exact Iff.rfl
    rw [e]
    exact (MeasurableSet.iInter (meas_cl D b hTV)).inter (MeasurableSet.iInter (meas_cl' D b hTV))
  have mφ : Measurable fun w : MarkedD × Fld dWin => (signedSample b w, w.2) := (sample_meas I.transport b).prodMk measurable_snd
  have a2 : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), (signedSample b w, w.2) ∈ E := by
    refine (Measure.ae_prod_iff_ae_ae (mφ mE)).2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod a1, hm] with d hd hd'
    filter_upwards [hd, ae_kids hTV I.transport I.map I.trunk I.loops hG b (x := d.1.2) (y := d.2) hd'] with J k1 k2
    exact (rawK_iff k1).1 k2.raw
  have a3 : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), RawK b (signedSample b w) w.2 := by
    filter_upwards [a1, a2] with w k1 k2
    exact (rawK_iff k1).2 k2
  have m0 : Measurable fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin) :=
    (P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  exact ae_pull m0 (fresh_map μ b) a3

end CriticalFK.P475
