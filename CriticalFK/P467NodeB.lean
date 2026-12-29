import CriticalFK.P467Node

/-! P467, part 16: almost every bead with its line. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

variable {K K' : ℝ → Measure (RawChain HField)} {D D' : Measure (RawChain HField)} {s t s' t' : Side} {W W' : ℝ}

/-- Borel properties of almost every chain hold on both sides of the cut. -/
theorem cut_in {M : Measure HField} {μ : Measure Curve} (H : CutIdentity M μ K K') (h : Fam K D s t W) (h' : Fam K' D' s' t' W') {A A' : Set (Chain (Bead 2))}
    (mA : MeasurableSet A) (mA' : MeasurableSet A') (hA : ∀ᵐ r ∂D, plainBeads 2 r ∈ A) (hA' : ∀ᵐ r ∂D', plainBeads 2 r ∈ A') :
    ∀ᵐ p ∂M.prod μ, Cut.side 2 .left p ∈ A ∧ Cut.side 2 .right p ∈ A' := by
  obtain ⟨h1, c, -, -, hc⟩ := H
  have mA : MeasurableSet (A ×ˢ A') := mA.prod mA'
  have h3 := hc ((A ×ˢ A')ᶜ.indicator 1) (measurable_one.indicator mA.compl)
  have h4 : weldInt K K' (fun r r' => (A ×ˢ A')ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r, plainBeads 2 r')) = 0 := by
    unfold weldInt
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_T ‹MeasurableSet A› hA, h'.ae_T mA' hA'] with T a b
    refine (lintegral_congr_ae (a.mono fun r hr => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae (b.mono fun r' hr' => ?_)).trans lintegral_zero
    exact indicator_of_notMem (notMem_compl_iff.2 (mk_mem_prod hr hr')) _
  rw [h4, mul_zero] at h3
  have h5 := (lintegral_eq_zero_iff' ((measurable_one.indicator mA.compl).comp_aemeasurable h1)).1 h3
  refine h5.mono fun p hp => ?_
  by_contra hn
  have hn' : Cut.sides 2 p ∈ (A ×ˢ A')ᶜ := hn
  have : (A ×ˢ A')ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (Cut.sides 2 p) = 1 := indicator_of_mem hn' _
  exact one_ne_zero (this.symm.trans hp)

/-- The pieces of weight `W`: `2` single disk, `3` chain. -/
def Oc (W : ℝ) (t : Side) : Set (Chain (Bead 2)) := if W = 2 then Occ1 t else OccI t
theorem meas_Oc (W : ℝ) (t : Side) : MeasurableSet (Oc W t) := by unfold Oc; split_ifs; exacts [meas_Occ1 t, meas_OccI t]

/-- Weights in a bead. -/
def Wc (s : Side) (s' : Side) : ℝ := if s' = s then 2 else 3

theorem ae_pull {M P : Measure HField} [SFinite M] [SFinite P] {L : HField → Curve} (mL : Measurable L) {p : Cut → Prop} (h : ∀ᵐ q ∂M.prod (P.map L), p q) :
    ∀ᵐ x ∂M.prod P, p (x.1, L x.2) := by
  have e : (M.prod P).map (Prod.map id L) = M.prod (P.map L) := by
    rw [← Measure.map_prod_map M P measurable_id mL, Measure.map_id]
  rw [← e] at h
  exact ae_of_ae_map (measurable_id.prodMap mL).aemeasurable h

/-- The law of a bead of level `n` with its field. -/
def MB (s : Side) (n : ℕ) : Measure Duo := (D3.map nrm).prod (beadData s n).law
instance : SFinite D3 := by unfold D3 beadLaw; infer_instance
instance : SFinite D2 := by unfold D2 beadLaw; infer_instance

/-- **The pieces of a bead**, both sides. -/
theorem bead_sides (c2 : CriticalFK.S41.C2) (s : Side) {n : ℕ} (hn : n ≠ 0) {N : Side → Set (ℝ × ℝ)} (mN : ∀ s', MeasurableSet (N s')) (h0 : ∀ s', rho (Wc s s') (N s') = 0) :
    ∀ᵐ x ∂MB s n, ∀ s', Cut.side 2 s' (x.1, nodeLine s n x.2) ∈ T0 s.opp ∩ (Oc (Wc s s') s.opp ∩ Av s.opp (N s')) := by
  have hl := force_left s
  have hr := force_right s
  have hS := (c2 false s.opp).1
  have eq3 : lineLaw false s.opp = adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0) := by cases s <;> rfl
  unfold SecondCut at hS
  rw [eq3] at hS
  have hS' := cut_nrm hl hr ae_D3 hS
  rw [← line_law s hn] at hS'
  have mA : ∀ s', MeasurableSet (T0 s.opp ∩ (Oc (Wc s s') s.opp ∩ Av s.opp (N s'))) := fun s' => (meas_T0 _).inter ((meas_Oc _ _).inter (meas_Av _ (mN s')))
  refine ae_pull (p := fun q => ∀ s', Cut.side 2 s' q ∈ T0 s.opp ∩ (Oc (Wc s s') s.opp ∩ Av s.opp (N s'))) (measurable_node s n) ?_
  have key : ∀ᵐ q ∂(D3.map nrm).prod ((beadData s n).law.map (nodeLine s n)), Cut.side 2 .left q ∈ T0 s.opp ∩ (Oc (Wc s .left) s.opp ∩ Av s.opp (N .left)) ∧
      Cut.side 2 .right q ∈ T0 s.opp ∩ (Oc (Wc s .right) s.opp ∩ Av s.opp (N .right)) := by
    have e3 : (3 : ℝ) ≠ 2 := by norm_num
    cases s
    · refine cut_in hS' (fam_disk .right .right) (fam_chain .left .right) (mA .left) (mA .right) ?_ ?_
      · have h1 : rho 2 (N .left) = 0 := by simpa [Wc] using h0 .left
        filter_upwards [(fam_disk .right .right).good, disk_ae .right (mN .left) h1] with r a b
        exact ⟨a, by simpa [Oc, Wc, Side.opp] using b⟩
      · have h1 : rho 3 (N .right) = 0 := by simpa [Wc] using h0 .right
        filter_upwards [(fam_chain .left .right).good, D1_ae .right (mN .right) h1] with r a b
        exact ⟨a, by simpa [Oc, Wc, e3, Side.opp] using b⟩
    · refine cut_in hS' (fam_chain .right .left) (fam_disk .left .left) (mA .left) (mA .right) ?_ ?_
      · have h1 : rho 3 (N .left) = 0 := by simpa [Wc] using h0 .left
        filter_upwards [(fam_chain .right .left).good, D1_ae .left (mN .left) h1] with r a b
        exact ⟨a, by simpa [Oc, Wc, e3, Side.opp] using b⟩
      · have h1 : rho 2 (N .right) = 0 := by simpa [Wc] using h0 .right
        filter_upwards [(fam_disk .left .left).good, disk_ae .left (mN .right) h1] with r a b
        exact ⟨a, by simpa [Oc, Wc, Side.opp] using b⟩
  filter_upwards [key] with q hq s'
  cases s'
  exacts [hq.1, hq.2]

/-- The same for the trunk. -/
theorem root_sides (c1 : CriticalFK.S41.C1) (t : Side) {N : Set (ℝ × ℝ)} (mN : MeasurableSet N) (h0 : rho 3 N = 0) :
    ∀ᵐ x ∂duoLaw, ∀ s', Cut.side 2 s' (x.1, S44.line x.2) ∈ T0 t ∩ (OccI t ∩ Av t N) := by
  have hF : Force (-1) := Or.inr rfl
  obtain ⟨m, e, h⟩ := line_cond hF hF
  have e0 : (lineData (-1) (-1)).law = gffLaw hWin (fun _ => 0) := by rw [← const_law]; unfold lineData; norm_num
  have h2 := c1.1
  unfold Q6_law at h2
  rw [trunkLaw_two, ← e, e0] at h2
  have := (root_cut c1).pr
  have mA : MeasurableSet (T0 t ∩ (OccI t ∩ Av t N)) := (meas_T0 _).inter ((meas_OccI _).inter (meas_Av _ mN))
  refine ae_pull (M := D2) (P := gffLaw hWin (fun _ => 0)) (L := S44.line) (p := fun q => ∀ s', Cut.side 2 s' q ∈ T0 t ∩ (OccI t ∩ Av t N)) m ?_
  have hA : ∀ s, ∀ᵐ r ∂D1, plainBeads 2 r ∈ T0 t ∩ (OccI t ∩ Av t N) := fun s => (fam_chain s t).good.and (D1_ae t mN h0)
  filter_upwards [cut_in h2 (fam_chain .right t) (fam_chain .left t) mA mA (hA .right) (hA .left)] with q hq s'
  cases s'
  exacts [hq.1, hq.2]

/-! ## One bead -/

/-- What is needed in a bead of level `n`. -/
structure NodeOK (s : Side) (n : ℕ) (x : Duo) : Prop where
  gc : nodeLine s n x.2 ∈ Gc
  good : GoodCut 2 (x.1, nodeLine s n x.2)
  side : ∀ s', Cut.side 2 s' (x.1, nodeLine s n x.2) ∈ T0 s.opp
  g0 : x.1 ∈ G0
  one : n ≠ 0 → Cut.side 2 s (x.1, nodeLine s n x.2) ∈ Occ1 s.opp
  many : Cut.side 2 (if n = 0 then s else s.opp) (x.1, nodeLine s n x.2) ∈ OccI s.opp

theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

theorem node_ok (c2 : CriticalFK.S41.C2) (s : Side) {n : ℕ} (hn : n ≠ 0) : ∀ᵐ x ∂MB s n, NodeOK s n x := by
  have h1 := bead_sides c2 s hn (N := fun _ => ∅) (fun _ => MeasurableSet.empty) fun _ => measure_empty
  have h2 := ae_pull (measurable_node s n) (bead_good c2 s hn)
  have h3 : ∀ᵐ c ∂(beadData s n).law.map (nodeLine s n), c ∈ Gc := (bead_cut c2 s hn).gc
  have h4 : ∀ᵐ x ∂MB s n, x.1 ∈ G0 := Measure.quasiMeasurePreserving_fst.ae ((ae_map_iff measurable_nrm.aemeasurable meas_G0).2 (ae_D3.mono fun h hh => nrm_mem hh))
  have h5 : ∀ᵐ x ∂MB s n, nodeLine s n x.2 ∈ Gc := Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map (measurable_node s n).aemeasurable h3)
  filter_upwards [h1, h2, h4, h5] with x a b d e
  refine ⟨e, b, fun s' => (a s').1, d, fun _ => ?_, ?_⟩
  · have := (a s).2.1; simpa [Oc, Wc] using this
  · have := (a s.opp).2.1; rw [ite_eq_right hn]; simpa [Oc, Wc, opp_ne] using this

theorem root_ok (c1 : CriticalFK.S41.C1) (s : Side) : ∀ᵐ x ∂duoLaw, NodeOK s 0 x := by
  have h1 := root_sides c1 s.opp MeasurableSet.empty measure_empty
  have hc := root_cut c1
  have := hc.pr
  have e : ∀ x : Duo, nodeLine s 0 x.2 = S44.line x.2 := fun x => by simp [nodeLine]
  have hm := c1.2
  unfold Q6_match at hm
  have hF : Force (-1) := Or.inr rfl
  obtain ⟨m, e1, -⟩ := line_cond hF hF
  have e0 : (lineData (-1) (-1)).law = gffLaw hWin (fun _ => 0) := by rw [← const_law]; unfold lineData; norm_num
  rw [trunkLaw_two, ← e1, e0] at hm
  have h2 : ∀ᵐ x ∂duoLaw, GoodCut 2 (x.1, S44.line x.2) := ae_pull (M := D2) (P := gffLaw hWin (fun _ => 0)) (L := S44.line) m hm
  have h4 : ∀ᵐ x ∂duoLaw, x.1 ∈ G0 := Measure.quasiMeasurePreserving_fst.ae ae_G2
  have h5 : ∀ᵐ x ∂duoLaw, S44.line x.2 ∈ Gc := Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map hc.mL.aemeasurable hc.gc)
  filter_upwards [h1, h2, h4, h5] with x a b d f
  refine ⟨by rw [e]; exact f, by rw [e]; exact b, fun s' => by rw [e]; exact (a s').1, d, fun h => absurd rfl h, ?_⟩
  rw [e]; exact (a _).2.1

/-! ## Reading the pieces -/

theorem row_can {x : Duo} {c : Curve} (hc : c ∈ Gc) (hT : Cut.side 2 s (x.1, c) ∈ T0 t) (k : ℕ) :
    (row s t (x, c) k).map (fun q => (q.1, q.2.1)) = can t (Cut.side 2 s (x.1, c)) k := by
  obtain ⟨e, -, -, h3, h4, -⟩ := row_spec hc hT
  rw [show row s t (x, c) = duos e x.2 from h3 x.2, h4]
  unfold duos
  cases e.out k <;> rfl

theorem row_some {x : Duo} {c : Curve} (hc : c ∈ Gc) (hT : Cut.side 2 s (x.1, c) ∈ T0 t) (k : ℕ) :
    (row s t (x, c) k).isSome ↔ (can t (Cut.side 2 s (x.1, c)) k).isSome := by rw [← row_can hc hT k]; simp

theorem row_lns {x : Duo} {c : Curve} (hc : c ∈ Gc) (hT : Cut.side 2 s (x.1, c) ∈ T0 t) : lnsD (row s t (x, c)) = lns (can t (Cut.side 2 s (x.1, c))) := by
  funext k
  show (row s t (x, c) k).map (fun q => (q.1, sideLens 2 q.2.1)) = (can t (Cut.side 2 s (x.1, c)) k).map fun q => (q.1, sideLens 2 q.2)
  rw [← row_can hc hT k]
  cases row s t (x, c) k <;> rfl

/-- **The totals**: both banks of the bead, and the line from both sides. -/
theorem NodeOK.tot {n : ℕ} {x : Duo} (h : NodeOK s n x) : (∀ s', totL s' (lnsD (row s' s.opp (x, nodeLine s n x.2))) = len 2 s' x.1) ∧
    totL .right (lnsD (row .left s.opp (x, nodeLine s n x.2))) = totL .left (lnsD (row .right s.opp (x, nodeLine s n x.2))) := by
  have hd : IsCut 2 (Cut.raw (x.1, nodeLine s n x.2)) fun s' => dt s' x (nodeLine s n x.2) := fun s' => dt_lst h.gc
  obtain ⟨h1, h2⟩ := P291.Cut_totals_of _ _ h.good hd
  have key : ∀ s' a, totL a (lnsD (row s' s.opp (x, nodeLine s n x.2))) = chainLen 2 a (dt s' x (nodeLine s n x.2)).out := fun s' a => by
    have hT := h.side s'
    rw [row_lns h.gc hT]
    have e := side_dt (s := s') h.gc x.1 x.2
    rw [e] at hT ⊢
    exact tot_can hT a
  refine ⟨fun s' => (key s' s').trans (h1 s'), ?_⟩
  rw [key, key]; exact h2

theorem NodeOK.piece {n : ℕ} {v : Node} (h : NodeOK s n v.duo) (s' : Side) (k : ℕ) :
    (v.piece s' s.opp (nodeLine s n v.duo.2) k).map (fun w => (w.label, w.duo)) = row s' s.opp (v.duo, nodeLine s n v.duo.2) k := piece_row h.gc (h.side s') k

theorem NodeOK.isSome {n : ℕ} {v : Node} (h : NodeOK s n v.duo) (s' : Side) (k : ℕ) :
    (v.piece s' s.opp (nodeLine s n v.duo.2) k).isSome ↔ (can s.opp (Cut.side 2 s' (v.duo.1, nodeLine s n v.duo.2)) k).isSome := by
  rw [← row_some h.gc (h.side s') k, ← h.piece s' k]; simp

/-- **The good nodes.** -/
theorem NodeOK.goodNode {n : ℕ} {v : Node} (h : NodeOK s n v.duo) : GoodNode s n v := by
  have ex : ∀ s', ∃ d : CutData, d.Of 2 half (walls (sideOf s')) (S41.Cut.raw (v.duo.1, nodeLine s n v.duo.2)) ∧ Numbered s.opp d := fun s' => by
    obtain ⟨e, h1, h2, -⟩ := row_spec h.gc (h.side s')
    exact ⟨e, h1 v.duo.2, h2⟩
  refine ⟨h.good, ex s, fun _ => ex s.opp, fun hn => ⟨0, ?_, fun k hk => ?_⟩, ?_, (fit h.g0).2⟩
  · exact (h.isSome s 0).2 ((h.one hn 0).2 rfl)
  · exact (h.one hn k).1 ((h.isSome s k).1 hk)
  · refine infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
    obtain ⟨k, hk, h3⟩ := h.many (b + 1)
    exact absurd (hb ((h.isSome _ k).2 h3)) (by omega)

end CriticalFK.P467
