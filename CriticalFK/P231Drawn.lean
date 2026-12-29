import CriticalFK.P223SideFacts

/-! P231, part (1): the full layer of a wall side is not larger than the drawn half-layers, also
when the side contains the pole. Converse of `P223.ev_inv` and `P223.Inn`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P231
open S10 P214 P223
variable {w : ℂ}

/-- Every point of the full layer inside the window is near a live half-layer. -/
def Out (V : Window) (c : ℝ) (T : Fld V) : Prop :=
  ∀ k, (P201.bl k : Set ℂ) ⊆ points V → ((fullLayer V c T).trace ∩ (P201.bl k : Set ℂ)).Nonempty →
    ∃ n, T ∈ ev (hitZ (P201.bl k)) c n V c

theorem ev_of_full {V : Window} {c : ℝ} {T : Fld V}
    (h : closure (⋃ n : ℕ, drawnHalfLayers V c T n) = (fullLayer V c T).trace)
    {O : Set ℂ} (hO : IsOpen O) (hOV : O ⊆ points V) (hT : ((fullLayer V c T).trace ∩ O).Nonempty) :
    ∃ n, T ∈ ev (hitZ O) c n V c := by
  obtain ⟨z, hz, hzO⟩ := hT
  rw [← h] at hz
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hz O hO hzO
  obtain ⟨n, hn⟩ := mem_iUnion.1 hy
  obtain ⟨x, hxO, hx⟩ := mem_closure_iff.1 hn O hO hyO
  rcases hx with hx | hx
  · rw [show frontier (points V) = closure (points V) \ points V from V.isOpen.frontier_eq] at hx
    exact absurd (hOV hxO) hx.2
  · simp only [mem_iUnion] at hx
    obtain ⟨a, -, hl, hxa⟩ := hx
    exact ⟨a.length, a, rfl, hl, x, hxa, hxO⟩

/-- The cells of the image, from the cells of the window. -/
theorem cell_fwd {F : Window} {A B : Layer}
    (h1 : ∀ z, z ∈ B.trace ↔ inv w z ∈ A.trace)
    (h2 : ∀ i, CellIndex (dn w F) B i → ∃ j, CellIndex F A j ∧
      cell (dn w F) B i = dn w (cell F A j) ∧ B.label i = A.label j) {j : ℕ} (hj : CellIndex F A j) :
    ∃ i, CellIndex (dn w F) B i ∧ cell (dn w F) B i = dn w (cell F A j) ∧ B.label i = A.label j := by
  have hz := P211.cell_nonempty hj
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ points (cell F A j), u ≠ 0 := by
    by_contra hn
    push Not at hn
    have h3 : (points (cell F A j)) ⊆ {0} := fun x hx => hn x hx
    have h4 := (cell F A j).isOpen.measure_pos volume ⟨_, hz⟩
    exact h4.ne' (measure_mono_null h3 (measure_singleton _))
  have h3 : u ∈ points F \ A.trace := by rw [← P202.points_offL]; exact P202.cell_le F A j hu
  obtain ⟨i, hi⟩ := P202.exists_cell (V := dn w F) (A := B)
    ⟨ret_mem h3.1 hu0, fun h => h3.2 (by have := (h1 _).1 h; rwa [inv_ret] at this)⟩
  have hidx := P202.index_of_mem hi
  obtain ⟨j', a1, a2, a3⟩ := h2 i hidx
  have h5 : u ∈ points (cell F A j') := by
    rw [a2] at hi
    have := hi.2; rwa [inv_ret] at this
  obtain rfl := P202.cell_unique hu h5
  exact ⟨i, hidx, a2, a3⟩

/-- **Hits go to hits.** -/
theorem ev_fwd (h1 : U6_1a) {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O')
    (hOO : ∀ u ∈ O', ret w u ∈ O) (c : ℝ) : ∀ n F, IsDirichletDomain F → Bornology.IsBounded (points F) →
    ((0 : ℂ) ∈ points F ∨ (0 : ℂ) ∉ closure (points F)) → ∀ m : ℝ, ∀ᵐ T ∂gffLaw F (fun _ => m * heightGap),
      T ∈ ev (hitZ O') c n F m → Ph w F T ∈ ev (hitZ O) c n (dn w F) m := by
  have hg := heightGap_pos
  have hs := famMeas_of h1
  intro n
  induction n with
  | zero =>
    intro F hF hb h0 m
    filter_upwards [two_push (w := w) h1 hF hb h0 (m := m * heightGap) hg hg (by linarith)] with T hT h
    rw [ev_zero] at h ⊢
    obtain ⟨z, hz, hzO⟩ := h
    exact ⟨ret w z, (hT.2.1 _).2 (by rw [inv_ret]; exact hz), hOO z hzO⟩
  | succ n ih =>
    intro F hF hb h0 m
    have hH : TwoValuedMap F (m * heightGap) heightGap heightGap (halfLayer F m) :=
      h1.1.1 F hF (m * heightGap) heightGap heightGap hg hg (by linarith)
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hF) (m * heightGap)
    have key : ∀ j, ∀ᵐ T ∂gffLaw F (fun _ => m * heightGap), CellIndex F (halfLayer F m T) j →
        restrictField (cell F (halfLayer F m T) j) T ∈
          ev (hitZ O') c n (cell F (halfLayer F m T) j) ((halfLayer F m T).label j / heightGap) →
        restrictField (dn w (cell F (halfLayer F m T) j)) (Ph w F T) ∈
          ev (hitZ O) c n (dn w (cell F (halfLayer F m T) j)) ((halfLayer F m T).label j / heightGap) := by
      intro j
      refine P212.up (gffLaw F fun _ => m * heightGap) hH.1 (p := fun A T => CellIndex F A j →
        restrictField (cell F A j) T ∈ ev (hitZ O') c n (cell F A j) (A.label j / heightGap) →
        restrictField (dn w (cell F A j)) (Ph w F T) ∈ ev (hitZ O) c n (dn w (cell F A j)) (A.label j / heightGap)) ?_ ?_
      · have m1 := (measurable_fst : Measurable (Prod.fst : Layer × Fld F → Layer)) (measurableSet_indexAt F j)
        have mc : Measurable fun p : Layer × Fld F => cell F p.1 j := (measurable_cellAt F j).comp measurable_fst
        have ml : Measurable fun p : Layer × Fld F => p.1.label j / heightGap :=
          ((P202.measurable_label_apply j).comp measurable_fst).div_const _
        have m2 := measurable_ev (Ω := Layer × Fld F) (U := dn w F) hs (measurable_hitZ hO) c
          (V := fun p => dn w (cell F p.1 j)) (d := fun p => p.1.label j / heightGap) (h := fun p => Ph w F p.2)
          ((measurable_dn w).comp mc) ml ((measurable_Ph F).comp measurable_snd)
          (fun p => dn_mono (P202.cell_le' F p.1 j)) n
        have m3 := measurable_ev (Ω := Layer × Fld F) (U := F) hs (measurable_hitZ hO') c
          (V := fun p => cell F p.1 j) (d := fun p => p.1.label j / heightGap) (h := fun p => p.2) mc ml measurable_snd
          (fun p => P202.cell_le' F p.1 j) n
        exact m1.imp (m3.imp m2)
      · filter_upwards [P212.ae_cells hF hH, (P212.map_spec hH).1, ae_no_origin hF hH h0] with S hS hg2 h00
        by_cases hi : CellIndex F (halfLayer F m S) j
        · obtain ⟨a1, -, a3⟩ := hS j hi
          have hle := P202.cell_le' F (halfLayer F m S) j
          have a4 := ih _ a1 (hb.subset hle) (closure_cell hg2.1 h00 j) ((halfLayer F m S).label j / heightGap)
          rw [div_mul_cancel₀ _ hg.ne', ← a3] at a4
          have a5 := ae_of_ae_map (P201.res_meas hle).aemeasurable a4
          refine a5.mono fun T hT _ h => ?_
          rw [Ph_restrict hle]; exact hT h
        · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [ae_all_iff.2 key, two_push (w := w) h1 hF hb h0 (m := m * heightGap) hg hg (by linarith)] with T hT ht h
    obtain ⟨j, b1, b2, b3⟩ := (mem_ev_succ c n F m T).1 h
    obtain ⟨i, j1, j2, j3⟩ := cell_fwd ht.2.1 ht.2.2 b1
    have j1 : CellIndex (dn w F) (halfLayer (dn w F) m (Ph w F T)) i := j1
    have j2 : cell (dn w F) (halfLayer (dn w F) m (Ph w F T)) i = dn w (cell F (halfLayer F m T) j) := j2
    have j3 : (halfLayer (dn w F) m (Ph w F T)).label i = (halfLayer F m T).label j := j3
    refine (mem_ev_succ c n (dn w F) m (Ph w F T)).2 ⟨i, j1, by rw [j3]; exact b2, ?_⟩
    rw [j2, j3]; exact hT j b1 b3

theorem out_jordan (h1 : U6_1a) {V : Window} (hV : IsJordanWindow V) (c : ℝ) :
    ∀ᵐ T ∂gffLaw V (fun _ => c * heightGap), Out V c T :=
  (jordan_drawn h1 hV c).mono fun _ h k hk hT => ev_of_full h (P201.bl k).isOpen hk hT

theorem out_image (h1 : U6_1a) {F : Window} (hF : IsJordanWindow F) (h0 : (0 : ℂ) ∈ points F) (c : ℝ) :
    ∀ᵐ T ∂gffLaw (dn w F) (fun _ => c * heightGap), Out (dn w F) c T := by
  have hg := heightGap_pos
  have hd := (dirichlet_of_jordan hF).1
  have hU := P202.admissible_of_dirichlet hd
  have := P202.isProbability_gff hU (c * heightGap)
  let _ : StandardBorelSpace (Fld F) := LQGMetric.standardBorelSpace_distOn _
  let _ : StandardBorelSpace (Fld (dn w F)) := LQGMetric.standardBorelSpace_distOn _
  have hne : Nonempty (Fld F) := ⟨0⟩
  rw [← Ph_law hU (c * heightGap)]
  refine P202.ae_map_of (measurable_Ph F) ?_
  let O' : ℕ → Set ℂ := fun k => {u : ℂ | u ≠ 0 ∧ ret w u ∈ (P201.bl k : Set ℂ)}
  have hO' : ∀ k, IsOpen (O' k) := fun k =>
    ContinuousOn.isOpen_inter_preimage (s := {0}ᶜ) (fun z hz => (diff_ret hz).continuousAt.continuousWithinAt)
      isClosed_singleton.isOpen_compl (P201.bl k).isOpen
  have key := fun k => ev_fwd (w := w) h1 (P201.bl k).isOpen (hO' k) (fun u hu => hu.2) c
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun k => key k n F hd hF.2 (Or.inl h0) c, jordan_drawn h1 hF c,
    two_push (w := w) h1 hd hF.2 (Or.inl h0) (m := c * heightGap) (a := 2 * heightGap) (b := 2 * heightGap)
      (by linarith) (by linarith) (by linarith)] with T h2 h3 h4 k hk hT
  obtain ⟨x, hx, hxk⟩ := hT
  have hxd := hk hxk
  obtain ⟨n, hn⟩ := ev_of_full h3 (hO' k) (fun u hu => by
      have := (hk hu.2).2; rwa [inv_ret] at this)
    ⟨inv w x, (h4.2.1 x).1 hx, fun h => hxd.1 (inv_eq_zero'.1 h), by rw [ret_inv]; exact hxk⟩
  exact ⟨n, h2 n k hn⟩

/-- Every side of a valid wall off the pole. -/
theorem side_out (h1 : U6_1a) (s : Side) (W : Wall) (hW : W.Valid) (hp : pole ∉ W.loop.trace) (c : ℝ) :
    ∀ᵐ T ∂gffLaw (sideWindow W s) (fun _ => c * heightGap), Out (sideWindow W s) c T := by
  by_cases hs : pole ∈ W.side s
  · have h2 := P220.opp_sides hW s
    obtain ⟨x, hx⟩ := h2.symm.connA.nonempty
    obtain ⟨w, hw⟩ : ∃ w : ℂ, pt w ∈ W.side (P220.opp s) := by
      induction x using OnePoint.rec with
      | infty => exact absurd hs fun h => h2.disj.le_bot ⟨h, hx⟩
      | coe w => exact ⟨w, hx⟩
    have hw2 : pt w ∉ closure (W.side s) := fun h =>
      (h2.disj.closure_left (P209.side_open hW _)).le_bot ⟨h, hw⟩
    obtain ⟨F, hF, h0, e⟩ := side_image hW hs hw2
    rw [e]; exact out_image h1 hF h0 c
  · exact out_jordan h1 (P220.disk_jordan hW hp hs) c

end CriticalFK.P231
