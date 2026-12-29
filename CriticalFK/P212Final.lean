import CriticalFK.P212Rim

/-! P212: one return whose full layer touches the rim in a proper closed part, and E6.1. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

theorem nonempty_jordan {U : Window} (hU : IsJordanWindow U) : (points U).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_ordinary hU
  by_contra hne
  have : onSphere U = ∅ := by rw [onSphere, not_nonempty_iff_eq_empty.1 hne, image_empty]
  have h4 := hxy.1
  rw [this, frontier_empty] at h4
  exact h4

theorem exists_index {U : Window} (hU : IsJordanWindow U) {A : Layer}
    (h : volume (A.trace ∩ points U) = 0) : ∃ i, CellIndex U A i := by
  obtain ⟨z, hz⟩ : (points U \ A.trace).Nonempty := by
    by_contra hne
    have h5 : points U ⊆ A.trace ∩ points U := fun z hz => by
      refine ⟨?_, hz⟩
      by_contra h; exact hne ⟨z, hz, h⟩
    exact (U.isOpen.measure_pos volume (nonempty_jordan hU)).ne' (measure_mono_null h5 h)
  obtain ⟨i, hzi⟩ := P202.exists_cell hz
  exact ⟨i, P202.index_of_mem hzi⟩

theorem preconn_jordan {U : Window} (hU : IsJordanWindow U) : IsPreconnected (points U) := by
  obtain ⟨f, hf⟩ := P214.exists_jordanMap hU
  rw [← hf.2.2.2.1.image_eq]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hf.2.1.continuousOn

/-- A return exists with positive probability: both labels occur, by the reflection. -/
theorem frequently_return (h1 : U6_1a) {W : Window} (hW : IsJordanWindow W) {c d : ℝ}
    (hd : d = c - 1 ∨ d = c + 1) : ∃ᵐ R ∂gffLaw W (fun _ => d * heightGap),
      ∃ j, CellIndex W (halfLayer W d R) j ∧ (halfLayer W d R).label j / heightGap = c := by
  have h0 := P202.heightGap_pos'
  have hWd := isDirichlet_of_jordan hW
  have hWa := P202.admissible_of_dirichlet hWd
  have := P202.isProbability_gff hWa (d * heightGap)
  intro hc
  obtain ⟨S, hS, hf, hl, hg⟩ := (hc.and ((ae_flip hWa hc).and ((halfLayer_flip h1 hWd d).and
    (map_spec (half_map h1 hWd d)).1))).exists
  obtain ⟨j, hj⟩ := exists_index hW hg.2.1
  have hj' : CellIndex W (halfLayer W d (flipF (d * heightGap) S)) j := (index_congr hl.1 j).2 hj
  have e := hl.2 j hj
  rcases label_div (hg.2.2.2 j hj) with h | h <;> rcases hd with h5 | h5
  · refine hf ⟨j, hj', ?_⟩
    rw [e, sub_div, h, h5]; field_simp; ring
  · exact hS ⟨j, hj, by rw [h, h5]; ring⟩
  · exact hS ⟨j, hj, by rw [h, h5]; ring⟩
  · refine hf ⟨j, hj', ?_⟩
    rw [e, sub_div, h, h5]; field_simp; ring

/-- Every point of the rim of a half-cell inside the domain lies on the rim of a cell of the wanted sign. -/
theorem other_side (h3 : L6_5) {W : Window} (hW : IsJordanWindow W) (d : ℝ) {t : ℝ} (ht : t = -1 ∨ t = 1) :
    ∀ᵐ R ∂gffLaw W (fun _ => d * heightGap), ∀ z ∈ points W, z ∈ (halfLayer W d R).trace →
      ∃ k, CellIndex W (halfLayer W d R) k ∧ (halfLayer W d R).label k = (d + t) * heightGap ∧
        z ∈ closure (points (cell W (halfLayer W d R) k)) := by
  obtain ⟨x, y, hxy⟩ := exists_ordinary hW
  filter_upwards [h3.1.fixed hW d (fun _ => x) (fun _ => y) fun _ => hxy,
    h3.2.1.fixed hW d (fun _ => x) (fun _ => y) fun _ => hxy] with R ha hb z hz hzA
  have F := P211.family_of_fan (ha 0).1
  have hT : P211.total (onSphere W) (fanExcursions W (fan W d x y R)) = pt '' (halfLayer W d R).trace := hb.1 0
  obtain ⟨a, haE, hza⟩ := F.mem_openTrace (z := pt z) ⟨z, hz, rfl⟩ (hT ▸ ⟨z, hzA, rfl⟩)
  obtain ⟨k, hk, hl, hs⟩ := hb.2.2.2 0 a haE t ht
  obtain ⟨w, hw, e⟩ := hs (P211.openTrace_subset a hza)
  exact ⟨k, hk, hl, frontier_subset_closure (P202.pt_inj e ▸ hw)⟩

/-- One return with a proper closed part of the rim which contains all contacts. -/
theorem exists_return (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) (c : ℝ) : ∃ (C : Window) (E : Set ℂ) (ζ : ℂ),
    IsJordanWindow C ∧ IsClosed E ∧ ζ ∈ frontier (points C) ∧ ζ ∉ E ∧ Touch C c E := by
  have h0 := P202.heightGap_pos'
  obtain ⟨W, d, hW, hd, hsep⟩ := exists_first h1 h2 h3 round_isJordanWindow c
  have hWd := isDirichlet_of_jordan hW
  have := P202.isProbability_gff (P202.admissible_of_dirichlet hWd) (d * heightGap)
  have hF := half_map h1 hWd d
  obtain ⟨t, ht, hdt⟩ : ∃ t : ℝ, (t = -1 ∨ t = 1) ∧ d + t ≠ c := by
    rcases hd with h | h
    · exact ⟨-1, Or.inl rfl, by rw [h]; intro h; linarith⟩
    · exact ⟨1, Or.inr rfl, by rw [h]; intro h; linarith⟩
  -- a point of the rim fixed before the field
  obtain ⟨z0, hz0⟩ : (frontier (points W)).Nonempty := by
    obtain ⟨g, hg⟩ := P214.exists_jordanMap hW
    rw [← image_circle hg]
    exact ⟨g 1, 1, by simp, rfl⟩
  let p : Layer → Fld W → Prop := fun A T => ∀ j k l : ℕ, CellIndex W A j → A.label j / heightGap = c →
    CellIndex W A k → ¬ A.label k / heightGap = c →
      CellIndex (cell W A j) (fullLayer (cell W A j) c (restrictField (cell W A j) T)) l →
        Disjoint (closure (points (cell W A k)))
          (closure (points (cell (cell W A j) (fullLayer (cell W A j) c (restrictField (cell W A j) T)) l)))
  have hp : ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap), p (halfLayer W d T) T := by
    filter_upwards [hsep] with T hT j k l hj hjc hk hkc hl
    have := hT j k l (decide_eq_true ⟨rfl, rfl, hj⟩) hjc (decide_eq_true ⟨rfl, rfl, hk⟩) hkc
    have e : FL (nextHalf c (rootNode W d T) j) = fullLayer (cell W (halfLayer W d T) j) c
        (restrictField (cell W (halfLayer W d T) j) T) := by
      show fullLayer (cell W (halfLayer W d T) j) ((halfLayer W d T).label j / heightGap) _ = _
      rw [hjc]; rfl
    rw [e] at this
    exact this hl
  obtain ⟨S, ⟨j, hj, hjc⟩, hS, hcells, hJ, hgood, hside, hpt⟩ := ((frequently_return h1 hW hd).and_eventually
    ((down (p := p) _ hF.1 hp).and ((ae_cells hWd hF).and ((jordan_cells h3 W hW d).and
      ((map_spec hF).1.and ((other_side h3 hW d ht).and (h3.2.2 W hW d z0 hz0))))))).exists
  set A := halfLayer W d S with hA
  set C := cell W A j with hC
  obtain ⟨-, -, hlaw⟩ := hcells j hj
  have hdl : A.label j = c * heightGap := by rw [← hjc]; field_simp
  rw [hdl] at hlaw
  have hfr : frontier (points C) ⊆ A.trace := P211.frontier_cell hgood.1.1 j
  obtain ⟨ζ, hζW, hζ⟩ : (points W ∩ frontier (points C)).Nonempty := by
    refine P211.meets_frontier (preconn_jordan hW) C.isOpen
      ⟨rationalPoint j, hj.1.1, P211.cell_nonempty hj⟩ ?_
    by_contra hne
    have : points W ⊆ points C := fun z hz => by
      by_contra h; exact hne ⟨z, hz, h⟩
    exact hpt j hj (closure_mono this (frontier_subset_closure hz0))
  refine ⟨C, frontier (points W), ζ, hJ j hj, isClosed_frontier, hζ, fun h => (mem_fr.1 h).2 hζW, ?_⟩
  -- the contacts
  have hr : Measurable (restrictField C : Fld W → Fld C) :=
    Lib.N2_3R.measurable_restrictField (P202.cell_le' _ _ _)
  have hq : ∀ᵐ Q ∂gffLaw C (fun _ => c * heightGap), ∀ k l : ℕ, CellIndex W A k →
      ¬ A.label k / heightGap = c → CellIndex C (fullLayer C c Q) l →
        Disjoint (closure (points (cell W A k))) (closure (points (cell C (fullLayer C c Q) l))) := by
    rw [← hlaw]
    refine (ae_map_iff hr.aemeasurable ?_).2 (hS.mono fun T hT k l hk hkc hl => hT j k l hj hjc hk hkc hl)
    simp only [ofPred_forall]
    refine .iInter fun k => .iInter fun l => ?_
    have hN := mnode_root C c
    exact .iInter fun _ => .iInter fun _ => meas_imp (meas_index h1.1 measurable_id hN l)
      (meas_disjoint measurable_const (meas_fcell h1.1 measurable_id hN l)
        fun _ => hW.2.subset (P202.cell_le' _ _ _))
  filter_upwards [hq] with Q hQ l hl z hz
  have hzc : z ∈ closure (points W) := closure_mono (P202.cell_le' _ _ _) (frontier_subset_closure hz.2)
  refine mem_fr.2 ⟨hzc, fun hzW => ?_⟩
  obtain ⟨k, hk, hkl, hzk⟩ := hside z hzW (hfr hz.2)
  refine disjoint_left.1 (hQ k l hk ?_ hl) hzk hz.1
  rw [hkl, mul_div_cancel_right₀ _ h0.ne']; exact hdt

/-- Boundary avoidance of the full layer. -/
theorem rimAvoidance_of (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) : RimAvoidance := by
  intro U hU c
  obtain ⟨C, E, ζ, hC, hE, hζ, hn, h⟩ := exists_return h1 h2 h3 c
  exact rim_of_one h1 hC hE hζ hn h hU

/-- **E6.1**, p. 96. No literature theorem is used. -/
theorem E6_1_of (h1 : S10.U6_1a) (h2 : S10.U6_2a) (h3 : S10.L6_5) : S10.E6_1 :=
  E6_1_of_rim h1 h3 (P211.D6_6_kernel_of h1 h2) (rimAvoidance_of h1 h2 h3)

end CriticalFK.P212
