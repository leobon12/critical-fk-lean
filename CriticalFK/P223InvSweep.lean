import CriticalFK.P223InvLayer
import CriticalFK.P223Nodes
import CriticalFK.P201Main

/-! P223: the half-layers drawn by the sweep of a side stay in its full layer, also when the side contains the pole:
every hit of an open set by a live node of the image window comes from a hit in the bounded window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 P214
variable {w : ℂ}

theorem measurable_dn (w : ℂ) : Measurable (dn w) := by
  refine P201.meas_win_iff fun n => ?_
  by_cases hw : w ∈ (P201.bl n : Set ℂ)
  · have : {F : Window | (P201.bl n : Set ℂ) ⊆ points (dn w F)} = ∅ :=
      eq_empty_of_forall_notMem fun F h => (h hw).1 rfl
    rw [this]; exact MeasurableSet.empty
  · have e : {F : Window | (P201.bl n : Set ℂ) ⊆ points (dn w F)} =
        {F : Window | {u : ℂ | u ≠ 0 ∧ ret w u ∈ (P201.bl n : Set ℂ)} ⊆ points F} := by
      ext F
      constructor
      · intro h u hu; have := (h hu.2).2; rwa [inv_ret] at this
      · intro h z hz
        have hzw : z ≠ w := fun e => hw (e ▸ hz)
        exact ⟨hzw, h ⟨fun h0 => hzw (inv_eq_zero'.1 h0), by rwa [ret_inv]⟩⟩
    rw [e]
    refine P201.meas_sub ?_
    exact ContinuousOn.isOpen_inter_preimage (s := {0}ᶜ) (fun z hz => (diff_ret hz).continuousAt.continuousWithinAt)
      isClosed_singleton.isOpen_compl (P201.bl n).isOpen

/-- The layers which meet an open set. -/
def hitZ (O : Set ℂ) : Set (Window × Layer) := {p | (p.2.trace ∩ O).Nonempty}

theorem measurable_hitZ {O : Set ℂ} (hO : IsOpen O) : MeasurableSet (hitZ O) := by
  have h : MeasurableSet {A : Layer | (A.trace ∩ O).Nonempty} := P202.measurable_layer_hit hO
  exact (measurable_snd : Measurable (Prod.snd : Window × Layer → Layer)) h

theorem closure_cell {F : Window} {A : Layer} (hv : ValidLayer F A) (h0 : (0 : ℂ) ∉ A.trace) (j : ℕ) :
    (0 : ℂ) ∈ points (cell F A j) ∨ (0 : ℂ) ∉ closure (points (cell F A j)) := by
  by_cases h : (0 : ℂ) ∈ points (cell F A j)
  · exact Or.inl h
  refine Or.inr fun h2 => ?_
  by_cases hF : (0 : ℂ) ∈ points F
  · have hj : CellIndex F A j := by
      by_contra hj
      have : points (cell F A j) = ∅ := by
        have e : cell F A j = win ∅ := by unfold cell; rw [ite_eq_right hj]
        rw [e]; show interior ∅ = ∅; exact interior_empty
      rw [this, closure_empty] at h2; exact h2
    obtain ⟨n, hn⟩ := P202.exists_cell (V := F) (A := A) ⟨hF, h0⟩
    obtain ⟨z, hz, hz2⟩ := mem_closure_iff.1 h2 _ (cell F A n).isOpen hn
    have := P202.cell_unique hz hz2
    exact h (this ▸ hn)
  · refine h0 (hv.1 ?_)
    rw [frontier, show interior (points F) = points F from F.isOpen.interior_eq]
    exact ⟨closure_mono (P202.cell_le' F A j) h2, hF⟩

/-- **Hits come from hits.** -/
theorem ev_inv (h1 : U6_1a) {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O')
    (hOO : ∀ z ∈ O, z ≠ w → inv w z ∈ O') (c : ℝ) : ∀ n F, IsDirichletDomain F → Bornology.IsBounded (points F) →
    ((0 : ℂ) ∈ points F ∨ (0 : ℂ) ∉ closure (points F)) → ∀ m : ℝ, ∀ᵐ T ∂gffLaw F (fun _ => m * heightGap),
      Ph w F T ∈ ev (hitZ O) c n (dn w F) m → T ∈ ev (hitZ O') c n F m := by
  have hg := heightGap_pos
  have hs := famMeas_of h1
  intro n
  induction n with
  | zero =>
    intro F hF hb h0 m
    filter_upwards [two_push (w := w) h1 hF hb h0 (m := m * heightGap) hg hg (by linarith)] with T hT h
    rw [ev_zero] at h ⊢
    obtain ⟨z, hz, hzO⟩ := h
    have h2 := (hT.2.1 z).1 hz
    exact ⟨_, h2, hOO z hzO fun e => hT.1 (inv_eq_zero'.2 e ▸ h2)⟩
  | succ n ih =>
    intro F hF hb h0 m
    have hH : TwoValuedMap F (m * heightGap) heightGap heightGap (halfLayer F m) :=
      h1.1.1 F hF (m * heightGap) heightGap heightGap hg hg (by linarith)
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hF) (m * heightGap)
    have key : ∀ j, ∀ᵐ T ∂gffLaw F (fun _ => m * heightGap), CellIndex F (halfLayer F m T) j →
        restrictField (dn w (cell F (halfLayer F m T) j)) (Ph w F T) ∈
          ev (hitZ O) c n (dn w (cell F (halfLayer F m T) j)) ((halfLayer F m T).label j / heightGap) →
        restrictField (cell F (halfLayer F m T) j) T ∈
          ev (hitZ O') c n (cell F (halfLayer F m T) j) ((halfLayer F m T).label j / heightGap) := by
      intro j
      refine P212.up (gffLaw F fun _ => m * heightGap) hH.1 (p := fun A T => CellIndex F A j →
        restrictField (dn w (cell F A j)) (Ph w F T) ∈ ev (hitZ O) c n (dn w (cell F A j)) (A.label j / heightGap) →
        restrictField (cell F A j) T ∈ ev (hitZ O') c n (cell F A j) (A.label j / heightGap)) ?_ ?_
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
        exact m1.imp (m2.imp m3)
      · filter_upwards [P212.ae_cells hF hH, (P212.map_spec hH).1, ae_no_origin hF hH h0] with S hS hg2 h00
        by_cases hi : CellIndex F (halfLayer F m S) j
        · obtain ⟨a1, -, a3⟩ := hS j hi
          have hle := P202.cell_le' F (halfLayer F m S) j
          have a4 := ih _ a1 (hb.subset hle) (closure_cell hg2.1 h00 j) ((halfLayer F m S).label j / heightGap)
          rw [div_mul_cancel₀ _ hg.ne', ← a3] at a4
          have a5 := ae_of_ae_map (P201.res_meas hle).aemeasurable a4
          refine a5.mono fun T hT _ h => hT ?_
          rw [← Ph_restrict hle]; exact h
        · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [ae_all_iff.2 key, two_push (w := w) h1 hF hb h0 (m := m * heightGap) hg hg (by linarith)] with T hT ht h
    obtain ⟨i, b1, b2, b3⟩ := (mem_ev_succ c n (dn w F) m (Ph w F T)).1 h
    obtain ⟨j, j1, j2, j3⟩ := ht.2.2 i b1
    have j2 : cell (dn w F) (halfLayer (dn w F) m (Ph w F T)) i = dn w (cell F (halfLayer F m T) j) := j2
    have j3 : (halfLayer (dn w F) m (Ph w F T)).label i = (halfLayer F m T).label j := j3
    rw [j2, j3] at b3
    rw [j3] at b2
    exact (mem_ev_succ c n F m T).2 ⟨j, j1, b2, hT j j1 b3⟩

/-- The half-layers of the live nodes stay in the full layer. -/
def Inn (V : Window) (c : ℝ) (T : Fld V) : Prop :=
  ∀ n k, T ∈ ev (hitZ (P201.bl k)) c n V c → ((fullLayer V c T).trace ∩ (P201.bl k : Set ℂ)).Nonempty

theorem full_of_ev {V : Window} {c : ℝ} {T : Fld V} (h : closure (⋃ n : ℕ, drawnHalfLayers V c T n) = (fullLayer V c T).trace)
    {O : Set ℂ} {n : ℕ} (hT : T ∈ ev (hitZ O) c n V c) : ((fullLayer V c T).trace ∩ O).Nonempty := by
  obtain ⟨a, ha, hl, z, hz, hzO⟩ := hT
  refine ⟨z, ?_, hzO⟩
  rw [← h]
  refine subset_closure (mem_iUnion.2 ⟨n + 1, subset_closure (Or.inr ?_)⟩)
  exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨hl, hz⟩⟩⟩

theorem jordan_drawn (h1 : U6_1a) {V : Window} (hV : IsJordanWindow V) (c : ℝ) :
    ∀ᵐ T ∂gffLaw V (fun _ => c * heightGap), closure (⋃ n : ℕ, drawnHalfLayers V c T n) = (fullLayer V c T).trace :=
  (P201.U6_2a_of h1 V hV c _ Measure.AbsolutelyContinuous.rfl).mono fun _ h => h.2.2

theorem inn_jordan (h1 : U6_1a) {V : Window} (hV : IsJordanWindow V) (c : ℝ) :
    ∀ᵐ T ∂gffLaw V (fun _ => c * heightGap), Inn V c T :=
  (jordan_drawn h1 hV c).mono fun _ h _ _ hT => full_of_ev h hT

theorem inn_image (h1 : U6_1a) {F : Window} (hF : IsJordanWindow F) (h0 : (0 : ℂ) ∈ points F) (c : ℝ) :
    ∀ᵐ T ∂gffLaw (dn w F) (fun _ => c * heightGap), Inn (dn w F) c T := by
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
  have key := fun k => ev_inv (w := w) h1 (P201.bl k).isOpen (hO' k)
    (fun z hz hzw => ⟨fun h => hzw (inv_eq_zero'.1 h), by rw [ret_inv]; exact hz⟩) c
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun k => key k n F hd hF.2 (Or.inl h0) c, jordan_drawn h1 hF c,
    two_push (w := w) h1 hd hF.2 (Or.inl h0) (m := c * heightGap) (a := 2 * heightGap) (b := 2 * heightGap)
      (by linarith) (by linarith) (by linarith)] with T h2 h3 h4 n k hk
  obtain ⟨u, hu, hu0, hu2⟩ := full_of_ev h3 (h2 n k hk)
  exact ⟨ret w u, (h4.2.1 _).2 (by rw [inv_ret]; exact hu), hu2⟩

end CriticalFK.P223
