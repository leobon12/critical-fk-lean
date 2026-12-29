import CriticalFK.P705Defs
import CriticalFK.P1063Field
import CriticalFK.P1069Final
import CriticalFK.P519Fields
import CriticalFK.P706Walls

/-! P705: `WallsLocal` from P6.1: affine invariance of the auxiliary field, one reader of the walls inside a window, and
measurability of "there is a whole wall around a compact". -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

section Affine
open IGBlueprint.Lib IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N22_1

theorem part_top (J : S10.AuxiliaryField) : S10.localField ⊤ J = J := by
  have h : restrictField ⊤ J.rep = J.rep := by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [N4_7.restrictField_apply (le_top : (⊤ : Window) ≤ ⊤)]
    congr 1
    ext z
    exact N4_7.asTest_apply le_top φ z
  unfold S10.localField ModField.part
  rw [h]
  exact IGBlueprint.Lib.N21_2.reduce_rep S10.commonPeriod_pos J

theorem affine_field (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    Measurable (fun J : S10.AuxiliaryField =>
      (S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J) : S10.AuxiliaryField)) ∧
    S10.auxiliaryLaw.map (fun J => (S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J) :
      S10.AuxiliaryField)) = S10.auxiliaryLaw := by
  have hconf : MoT.Conf (fun w => z + a * w) (⊤ : Window) ⊤ :=
    ⟨by fun_prop, fun _ _ _ _ h => mul_left_cancel₀ ha (add_left_cancel h), fun _ _ => trivial⟩
  have hA : Measurable (fun J : S10.AuxiliaryField =>
      (S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J) : S10.AuxiliaryField)) :=
    (P519.pull_measurable hconf).comp (P203.measurable_localField ⊤)
  refine ⟨hA, ?_⟩
  have hr := S10.commonPeriod_pos
  have hν := S10.auxiliaryLaw_spec
  obtain ⟨ρ, hρ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor (⟨0, trivial⟩ : (points (⊤ : Window)).Nonempty)
  have hd : DifferentiableOn ℂ (fun w : ℂ => z + a * w) (points (⊤ : Window)) := by fun_prop
  have hi : InjOn (fun w : ℂ => z + a * w) (points (⊤ : Window)) :=
    fun _ _ _ _ h => mul_left_cancel₀ ha (add_left_cancel h)
  have hm : MapsTo (fun w : ℂ => z + a * w) (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => trivial
  have hb : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points (⊤ : Window)) := continuousOn_const
  have := (Measure.isProbabilityMeasure_map_iff (μ := S10.auxiliaryLaw) hA.aemeasurable).2 inferInstance
  apply modField_unique_of_characters hr hρ
  intro φ hφ
  obtain ⟨P, hs, happ, hint, _⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  have hc : Measurable (fun x : ModField (⊤ : Window) S10.commonPeriod => x.character φ) :=
    measurable_character_window hr hρ
  rw [integral_map hA.aemeasurable hc.aestronglyMeasurable]
  have hmP : mass (P φ) = mass φ := by
    simpa only [one_mul, mass] using hint (fun _ => 1) φ
  have hL (h : S10.AuxiliaryField) : ((S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ h) :
      S10.AuxiliaryField)).character φ = h.character (P φ) := by
    rw [part_top]
    unfold S10.scalarPullback ModField.inChart
    rw [character_reduce_window hr hρ hφ, happ]
    simp only [zero_mul, integral_zero, add_zero, ModField.character]
  simp_rw [hL]
  have hrP : resonant S10.commonPeriod (P φ) := by simpa only [resonant, hmP] using hφ
  rw [hν.2 _ hrP, hν.2 _ hφ, hmP]
  by_cases h0 : mass φ = 0
  · rw [ite_eq_left h0, ite_eq_left h0, P1063.planeCov_affine ha (b := -(z / a)) φ (P φ) h0]
    intro f
    rw [hint f φ]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : a * (w - -(z / a)) = z + a * w := by field_simp; ring
    dsimp only
    rw [this]
  · rw [ite_eq_right h0, ite_eq_right h0]

end Affine

/-- One function of the field on U gives the walls inside U. -/
theorem walls_reader (hb : S10.U6_1b) (hh : S10.U6_1h) (U : Window) :
    ∃ F : S10.LocalAuxiliaryField U → S10.AuxiliaryField, ∀ᵐ J ∂S10.auxiliaryLaw,
      P801.SameContainedWalls (onSphere U) (S10.walls false J) (S10.walls false (F (S10.localField U J))) := by
  have := P206.auxiliary_standardBorel
  have := P208.localAuxiliary_standardBorel U
  have : Nonempty S10.AuxiliaryField := ⟨Quot.mk _ 0⟩
  have hK : S10.IsExteriorKernel U (S10.exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (S10.exteriorKernel U) := hK.1
  have h1 := P1069.contained_of hb hh U false
  have h2 := P1069.ae_pair_swap U (R := fun J J' => ∀ W, S10.Occurs (S10.walls false J) W →
    W.loop.trace ⊆ onSphere U → P1069.Occ false J' W) h1
  have h3 : ∀ᵐ x ∂(S10.auxiliaryLaw.map (S10.localField U)).compProd
      ((S10.exteriorKernel U).prod (S10.exteriorKernel U)),
      P801.SameContainedWalls (onSphere U) (S10.walls false x.2.1) (S10.walls false x.2.2) := by
    filter_upwards [h1, h2] with x h3 h4
    refine ⟨h3, fun V hV hVU => ?_⟩
    obtain ⟨W, hW, hs⟩ := h4 V hV hVU
    exact ⟨W, hW, P208.sameWall_symm hs⟩
  obtain ⟨F, -, h4⟩ := P208.measurable_representative_of_conditional_pairs
    (S10.auxiliaryLaw.map (S10.localField U)) (S10.exteriorKernel U)
    (fun _ J J' => P801.SameContainedWalls (onSphere U) (S10.walls false J) (S10.walls false J')) h3
  rw [← hK.2] at h4
  exact ⟨F, ae_of_ae_map ((P203.measurable_localField U).prodMk measurable_id).aemeasurable h4⟩

theorem walls_pointwise (hb : S10.U6_1b) (hh : S10.U6_1h) (U : Window) :
    ∃ G : Set S10.AuxiliaryField, (∀ᵐ J ∂S10.auxiliaryLaw, J ∈ G) ∧
      ∀ J ∈ G, ∀ J' ∈ G, S10.localField U J = S10.localField U J' →
        ∀ W, S10.Occurs (S10.walls false J) W → W.loop.trace ⊆ onSphere U →
          ∃ V, S10.Occurs (S10.walls false J') V ∧ S10.SameWall W V := by
  obtain ⟨F, hF⟩ := walls_reader hb hh U
  refine ⟨_, hF, fun J hJ J' hJ' he W hW hWU => ?_⟩
  obtain ⟨V, hV, hs⟩ := hJ.1 W hW hWU
  rw [he] at hV
  obtain ⟨X, hX, ht⟩ := hJ'.2 V hV (hs.1 ▸ hWU)
  exact ⟨X, hX, P208.sameWall_trans hs (P208.sameWall_symm ht)⟩

/-- The side s of W surrounds K, and its closure lies in U, at distance 1/(n+1) from the outside. -/
def Around (K : Set ℂ) (U : Window) (W : S10.Wall) (s : Side) (n : ℕ) : Prop :=
  K ⊆ points (S10.sideWindow W s) ∧ ∀ m, TopologicalSpace.denseSeq Sph m ∈ W.side s →
    1 / ((n : ℝ) + 1) ≤ Metric.infDist (TopologicalSpace.denseSeq ST3.Sphere m) (pt '' points U : Set ST3.Sphere)ᶜ

theorem around_measurable {K : Set ℂ} (hK : IsCompact K) (U : Window) (s : Side) (n : ℕ) :
    MeasurableSet {W | Around K U W s n} := by
  refine (P206.measurableSet_side hK s).inter ?_
  change MeasurableSet {W : S10.Wall | ∀ m, _ → _}
  simp_rw [ofPred_forall]
  refine MeasurableSet.iInter fun m => ?_
  have hp : MeasurableSet {W : S10.Wall | TopologicalSpace.denseSeq Sph m ∈ W.side s} :=
    (measurable_id.prodMk measurable_const) (P207.measurableSet_point_mem_wall_side s)
  exact hp.imp (MeasurableSet.const _)

theorem around_iff {K : Set ℂ} (hK : IsCompact K) (U : Window) {W : S10.Wall} (hW : W.Valid) (s : Side) :
    (pole ∉ closure (W.side s) ∧ closure (W.side s) ∪ W.loop.trace ⊆ pt '' points U ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ K, pt '' Metric.closedBall x δ ⊆ W.side s) ↔ ∃ n, Around K U W s n := by
  have hO : IsOpen (pt '' points U : Set ST3.Sphere) := OnePoint.isOpenMap_coe _ U.isOpen
  have hpole : (OnePoint.infty : ST3.Sphere) ∈ (pt '' points U : Set ST3.Sphere)ᶜ := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have ho := P706.side_open_all W s
  constructor
  · rintro ⟨-, h2, δ, hδ, h3⟩
    have hc : IsCompact (closure (W.side s) : Set ST3.Sphere) := isClosed_closure.isCompact
    obtain ⟨ε, hε, h4⟩ := hc.exists_thickening_subset_open hO (subset_union_left.trans h2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, fun x hx => ?_, fun m hm => ?_⟩
    · rw [P206.points_side]
      exact h3 x hx ⟨x, Metric.mem_closedBall_self hδ.le, rfl⟩
    · refine hn.le.trans ((Metric.le_infDist ⟨_, hpole⟩).2 fun y hy => ?_)
      by_contra hd
      exact hy (h4 (Metric.mem_thickening_iff.2 ⟨_, subset_closure hm, by rw [dist_comm]; exact not_le.1 hd⟩))
  · rintro ⟨n, h1, h2⟩
    have h3 : closure (W.side s) ⊆ (pt '' points U : Set ST3.Sphere) := by
      have hcl : IsClosed {x : ST3.Sphere | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x (pt '' points U : Set ST3.Sphere)ᶜ} :=
        isClosed_le continuous_const (Metric.continuous_infDist_pt _)
      have h4 : closure (W.side s) ⊆ {x : ST3.Sphere |
          1 / ((n : ℝ) + 1) ≤ Metric.infDist x (pt '' points U : Set ST3.Sphere)ᶜ} := by
        refine hcl.closure_subset_iff.2 fun x hx => ?_
        by_contra hnx
        obtain ⟨m, hm, hmk⟩ := (TopologicalSpace.denseRange_denseSeq ST3.Sphere).exists_mem_open
          (ho.inter hcl.isOpen_compl) ⟨x, hx, hnx⟩
        exact hmk (h2 m hm)
      intro x hx
      by_contra hnx
      have h5 : 1 / ((n : ℝ) + 1) ≤ Metric.infDist x (pt '' points U : Set ST3.Sphere)ᶜ := h4 hx
      rw [Metric.infDist_zero_of_mem hnx] at h5
      exact absurd h5 (not_le.2 (by positivity))
    refine ⟨fun h => hpole (h3 h), union_subset h3 ((P706.side_trace_closure hW s).trans h3), ?_⟩
    rw [P206.points_side] at h1
    obtain ⟨δ, hδ, h6⟩ := hK.exists_cthickening_subset_open (ho.preimage OnePoint.continuous_coe) h1
    refine ⟨δ, hδ, fun x hx => image_subset_iff.2 ((Metric.closedBall_subset_cthickening hx δ).trans h6)⟩

theorem enclosed_borel (hh : S10.U6_1h) {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∃ E : Set S10.AuxiliaryField, MeasurableSet E ∧
      ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, Enclosed K U (h,J) ↔ J ∈ E := by
  obtain ⟨hm, -, hv⟩ := (hh false).1
  let E0 : Set S10.WallSystem := ⋃ (n : ℕ) (s : Side) (k : ℕ),
    {S | S n ≠ none} ∩ {S | Around K U (S10.selectedWall S n) s k}
  have hE0 : MeasurableSet E0 := by
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun k => ?_
    have hon : MeasurableSet {S : S10.WallSystem | S n ≠ none} :=
      (measurable_pi_apply n : Measurable (fun S : S10.WallSystem => S n))
        (IGBlueprint.Lib.N34_2.measurableSet_option_ne_none S10.Wall)
    exact hon.inter ((P208.measurable_selectedWall n) (around_measurable hK U s k))
  refine ⟨S10.walls false ⁻¹' E0, hm hE0, ?_⟩
  filter_upwards [hv] with J hJ h
  simp only [E0, mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨W, side, ⟨n, hn⟩, hW, h3⟩
    obtain ⟨k, hk⟩ := (around_iff hK U hW _).1 h3
    exact ⟨n, _, k, by simp [show S10.walls false J n = some W from hn],
      by simpa [S10.selectedWall, show S10.walls false J n = some W from hn] using hk⟩
  · rintro ⟨n, s, k, hn, hk⟩
    obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
    have hk' : Around K U W s k := by simpa [S10.selectedWall, hW] using hk
    have hocc : S10.Occurs (S10.walls false J) W := ⟨n, hW⟩
    have hval := (hJ.1 W hocc).1
    have h3 := (around_iff hK U hval s).2 ⟨k, hk'⟩
    cases s
    · exact ⟨W, true, hocc, hval, h3⟩
    · exact ⟨W, false, hocc, hval, h3⟩

theorem WallsLocal_of (h : S10.P6_1) : WallsLocal :=
  ⟨fun z _ ha => affine_field z ha, walls_pointwise h.1 h.2.1, fun _ U hK => enclosed_borel h.2.1 hK U⟩

end CriticalFK.P705
