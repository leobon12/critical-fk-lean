import CriticalFK.S41StatementsSecond
import MoT.S15A21A
import MoT.S12G

/-! P431, part 1: the coupling. The trunk `X` up to the first visit of `[-∞,-1]` has the law of the image under `z ↦ z/(1-z)` of a trunk `Y`
up to the first visit of `[1,∞]`. The field coupling `target_ready` makes images of beginnings of `Y` beginnings of `X`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P431
attribute [-instance] IGBlueprint.curveTopology

/-- The change of the target. -/
abbrev mv : SphereMap := targetMap (-1)

/-- The boundary behind the new target, seen from 0 and ∞, and its image. -/
def behindR : Set Sph := insert pole (realPt '' Ici 1)
def behindL : Set Sph := insert pole (realPt '' Iic (-1))

theorem neg_one_ne : (-1 : ℝ) ≠ 0 := by norm_num
theorem mv_cont : Continuous mv := N33_1Fin.continuous_targetMap neg_one_ne
theorem mv_pole : mv pole = realPt (-1) := rfl
theorem mv_one : mv (realPt 1) = pole := by
  show (if ((1 : ℝ) : ℂ) = -((-1 : ℝ) : ℂ) then pole else _) = pole
  rw [ite_eq_left (by push_cast; ring)]

theorem mv_pt {z : ℂ} (h : z ≠ 1) : mv (pt z) = pt (z / (1 - z)) := by
  show (if z = -((-1 : ℝ) : ℂ) then pole else pt (((-1 : ℝ) : ℂ) * z / (((-1 : ℝ) : ℂ) + z))) = _
  rw [ite_eq_right (by push_cast; simpa using h)]
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : (-1 : ℂ) + z ≠ 0 := by intro e; exact h1 (by linear_combination -e)
  congr 1
  push_cast
  rw [div_eq_div_iff h2 h1]; ring

theorem mv_real {y : ℝ} (h : y ≠ 1) : mv (realPt y) = realPt (y / (1 - y)) := by
  rw [realPt, mv_pt (by exact_mod_cast h), realPt]; push_cast; rfl

theorem mv_zero : mv (pt 0) = pt 0 := by rw [mv_pt (by norm_num)]; simp

theorem mv_inj : Function.Injective mv := fun x y h => by
  have := congrArg (targetMap 1) h
  have e := N33_1Fin.targetMap_inv (e := 1) one_ne_zero
  rwa [e, e] at this

theorem mv_behind (q : Sph) (h : q ∈ behindR) : mv q ∈ behindL := by
  rcases h with rfl | ⟨y, hy, rfl⟩
  · exact mem_insert_of_mem _ ⟨-1, le_refl (-1 : ℝ), rfl⟩
  · rcases (show (1 : ℝ) ≤ y from hy).eq_or_lt with e | e
    · rw [← e, mv_one]; exact mem_insert _ _
    · rw [mv_real e.ne']
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      show y / (1 - y) ≤ -1
      rw [div_le_iff_of_neg (by linarith)]; linarith

theorem behind_mv (q : Sph) (h : mv q ∈ behindL) : q ∈ behindR := by
  rcases h with h | ⟨y, hy, h⟩
  · rw [← mv_one] at h
    rw [mv_inj h]; exact mem_insert_of_mem _ ⟨1, le_refl (1 : ℝ), rfl⟩
  · rcases (show y ≤ (-1 : ℝ) from hy).eq_or_lt with e | e
    · rw [e, ← mv_pole] at h
      rw [← mv_inj h]; exact mem_insert _ _
    · have h1 : y / (1 + y) ≠ 1 := by
        rw [Ne, div_eq_one_iff_eq (by linarith)]; linarith
      have h2 : mv (realPt (y / (1 + y))) = realPt y := by
        rw [mv_real h1]; congr 1
        have : (1 + y) ≠ 0 := by linarith
        field_simp; ring
      rw [← h2] at h
      rw [← mv_inj h]
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      show 1 ≤ y / (1 + y)
      rw [le_div_iff_of_neg (by linarith)]; linarith

theorem mv_mem {q : Sph} : mv q ∈ behindL ↔ q ∈ behindR := ⟨behind_mv q, mv_behind q⟩

theorem isClosed_ray {s : Set ℝ} (hs : IsClosed s) : IsClosed (insert pole (realPt '' s)) := by
  have h : (insert pole (realPt '' s))ᶜ = pt '' (((fun x : ℝ => (x : ℂ)) '' s)ᶜ) := by
    ext q
    induction q using OnePoint.rec with
    | infty => simp [pole, pt]
    | coe z =>
      constructor
      · intro hq
        refine ⟨z, fun ⟨x, hx, e⟩ => hq (mem_insert_of_mem _ ⟨x, hx, congrArg pt e⟩), rfl⟩
      · rintro ⟨z', hz', e⟩ hq
        obtain rfl := OnePoint.coe_injective e
        rcases hq with hq | ⟨x, hx, e'⟩
        · exact OnePoint.coe_ne_infty _ hq
        · exact hz' ⟨x, hx, OnePoint.coe_injective e'⟩
  rw [← isOpen_compl_iff, h]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hs).isOpen_compl

theorem closed_R : IsClosed behindR := isClosed_ray isClosed_Ici
theorem closed_L : IsClosed behindL := isClosed_ray isClosed_Iic

theorem zero_not_R : pt 0 ∉ behindR := by
  rintro (h | ⟨y, hy, h⟩)
  · exact OnePoint.coe_ne_infty _ h
  · have h1 : ((y : ℝ) : ℂ) = 0 := OnePoint.coe_injective h
    have h2 : y = 0 := by exact_mod_cast h1
    rw [h2] at hy; exact absurd (show (1 : ℝ) ≤ 0 from hy) (by norm_num)

theorem zero_not_L : pt 0 ∉ behindL := fun h => zero_not_R (behind_mv _ (by rw [mv_zero]; exact h))

/-! ## First times -/

theorem run_first {K : Set Sph} (hK : IsClosed K) {c : Curve} (h : c.run 1 ∈ K) : c.run (c.firstTime K) ∈ K := by
  have h1 := N15_4Fin.rep_ft hK (c := c) ⟨1, by rw [← N1_2.run_eq_rep]; exact h⟩
  rw [← N1_2.run_eq_rep] at h1; exact h1

theorem not_before {K : Set Sph} {c : Curve} {t : ℝ} (ht : 0 ≤ t) (h : t < c.firstTime K) : c.run t ∉ K := fun hk => by
  have h1 : t ≤ 1 := h.le.trans (N15_4Fin.ft_mem K c).2
  have := N15_4Fin.ft_le (c := c) (w := ⟨t, ht, h1⟩) (by rw [← N1_2.run_eq_rep]; exact hk)
  exact absurd h (not_lt.2 this)

/-- A time in the set with nothing before is the first time. -/
theorem first_eq {K : Set Sph} {c : Curve} {t : ℝ} (ht : t ∈ unitInterval) (h : c.run t ∈ K)
    (h' : ∀ u ∈ Ico 0 t, c.run u ∉ K) : c.firstTime K = t := by
  refine le_antisymm (N15_4Fin.ft_le (c := c) (w := ⟨t, ht⟩) (by rw [← N1_2.run_eq_rep]; exact h)) ?_
  refine N15_4Fin.ft_ge ht.2 fun u hu => ?_
  by_contra hn
  exact h' u ⟨u.2.1, not_le.1 hn⟩ (by rw [N1_2.run_eq_rep]; exact hu)

/-- **The first pieces correspond.** -/
theorem first_part {X Y : Curve} (hX : X.Simple) (hY0 : Y.run 0 = pt 0) (hY1 : Y.run 1 = pole)
    (h : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, Y.run t ≠ pole ∧ ∀ y : ℝ, Y.run t = realPt y → 0 < (-1 : ℝ) * (y + -1)) →
      ((Y.part 0 T).map mv).Prefix X) : X.through behindL = (Y.through behindR).map mv := by
  set T := Y.firstTime behindR with hT
  have hTI : T ∈ unitInterval := N15_4Fin.ft_mem _ _
  have hTm : Y.run T ∈ behindR := run_first closed_R (by rw [hY1]; exact mem_insert _ _)
  have hT0 : 0 < T := hTI.1.lt_of_ne fun e => zero_not_R (by rw [← hY0, e]; exact hTm)
  have key : Ico (0 : ℝ) T ⊆ {T : ℝ | ((Y.part 0 T).map mv).Prefix X} := fun T' hT' => by
    refine h T' ⟨hT'.1, hT'.2.le.trans hTI.2⟩ fun t ht => ?_
    have h1 := not_before ht.1 (ht.2.trans_lt hT'.2)
    refine ⟨fun e => h1 (by rw [e]; exact mem_insert _ _), fun y hy => ?_⟩
    by_contra hn
    exact h1 (by rw [hy]; exact mem_insert_of_mem _ ⟨y, by show (1 : ℝ) ≤ y; linarith, rfl⟩)
  have hcl : IsClosed {T : ℝ | ((Y.part 0 T).map mv).Prefix X} :=
    (N72_2Fin.Leg.isClosed_prefix X).preimage ((N17_2Chart.continuous_mapCurve mv_cont).comp (N5_4.continuous_prefix Y))
  have h2 := closure_minimal key hcl
  rw [closure_Ico hT0.ne] at h2
  obtain ⟨τ, hτ, e⟩ : ((Y.part 0 T).map mv).Prefix X := h2 ⟨hT0.le, le_rfl⟩
  have e1 : X.run τ = mv (Y.run T) := by
    rw [← N1_1J.part_finish X 0 τ, e, N6_3Fin.map_finish_of mv_cont, N1_1J.part_finish]
  have e2 : X.firstTime behindL = τ := by
    refine first_eq hτ (by rw [e1]; exact mv_behind _ hTm) fun u hu hm => ?_
    have h3 : X.run u ∈ (X.part 0 τ).trace := by
      rw [N49_3Fin.trace_part X hτ]; exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
    rw [e, N6_3Fin.map_trace_of mv_cont, N49_3Fin.trace_part Y hTI] at h3
    obtain ⟨_, ⟨v, hv, rfl⟩, h4⟩ := h3
    rcases hv.2.lt_or_eq with h5 | h5
    · exact not_before hv.1 h5 (behind_mv _ (by rw [h4]; exact hm))
    · rw [h5, ← e1] at h4
      exact hu.2.ne' (hX hτ ⟨hu.1, hu.2.le.trans hτ.2⟩ h4)
  show X.part 0 (X.firstTime behindL) = _
  rw [e2, e]; rfl

/-! ## The trunk -/

/-- The word of the trunk at `κ = 4`. -/
abbrev trunk : Word := Word.adjacent (-1) (-1)

theorem ord4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
theorem trunk_legal : trunk.legal := N7_1.legal_adj (by norm_num) (by norm_num)
theorem trunk_ready : trunk.ready := N5_2.ready_of_legal trunk_legal
theorem trunk_law : S41.trunkLaw 2 = chordal 4 trunk := S41.trunkLaw_two

theorem retarget_word : trunk.retarget 4 (-1) = ⟨[(0, -1)], [(0, -1), (1, 0)]⟩ := by
  have e : trunk.swap = trunk := by simp [Word.swap, Word.adjacent]
  have h1 : trunk.balance 4 = 0 := by
    have hl : trunk.total .left = -1 := by
      show (∑ i : Fin 1, (([(0, -1)] : Marks).get i).2) = _
      rw [Fin.sum_univ_one]; rfl
    have hr : trunk.total .right = -1 := by
      show (∑ i : Fin 1, (([(0, -1)] : Marks).get i).2) = _
      rw [Fin.sum_univ_one]; rfl
    unfold Word.balance; rw [hl, hr]; norm_num
  unfold Word.retarget Word.positiveTarget
  rw [ite_eq_right (by norm_num), e, h1]
  simp [Word.adjacent, Word.swap]

theorem retarget_legal : (trunk.retarget 4 (-1)).legal ∧ ∀ (s : Side) (r : ℝ), 0 ≤ r → (trunk.retarget 4 (-1)).cum s r = trunk.cum s r := by
  rw [retarget_word]
  have hl (r : ℝ) (hr : 0 ≤ r) : (⟨[(0, -1)], [(0, -1), (1, 0)]⟩ : Word).cum .left r = -1 := by
    show (∑ i : Fin 1, if |(([(0, -1)] : Marks).get i).1| ≤ r then (([(0, -1)] : Marks).get i).2 else 0) = _
    rw [Fin.sum_univ_one]; simp [hr]
  have hr (r : ℝ) (hr : 0 ≤ r) : (⟨[(0, -1)], [(0, -1), (1, 0)]⟩ : Word).cum .right r = -1 := by
    show (∑ i : Fin 2, if |(([(0, -1), (1, 0)] : Marks).get i).1| ≤ r then (([(0, -1), (1, 0)] : Marks).get i).2 else 0) = _
    rw [Fin.sum_univ_two]; simp [hr]
  refine ⟨⟨⟨fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_, fun (i j : Fin 2) h => ?_, fun (i : Fin 2) => ?_⟩, fun s r h => ?_⟩, fun s r h => ?_⟩
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)
  · fin_cases i <;> fin_cases j
    · exact le_refl (0 : ℝ)
    · exact zero_le_one (α := ℝ)
    · exact absurd h (Nat.not_succ_le_zero 0)
    · exact le_refl (1 : ℝ)
  · fin_cases i
    · exact le_refl (0 : ℝ)
    · exact zero_le_one (α := ℝ)
  · cases s
    · rw [hl r h]; norm_num
    · rw [hr r h]; norm_num
  · rw [N3_2.cum_adjacent_side _ _ s h]
    cases s
    · exact hl r h
    · exact hr r h

theorem ae_good {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal 4 w, N4_5I.Good c ∧ N5_3Fin.Good c := by
  filter_upwards [N4_5I.C3a 4 w ord4 (N5_2.ready_of_legal hw) hw] with c h
  exact ⟨h, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem meas_first {K : Set Sph} (hK : IsClosed K) : Measurable fun c : Curve => c.through K := N37_3.measurable_through hK

theorem meas_mv : Measurable fun c : Curve => c.map mv := N61_1.measurable_cmap mv_cont

/-- **The coupling**: the first pieces have the same law. -/
theorem first_law : (chordal 4 trunk).map (fun c => c.through behindL) = (chordal 4 trunk).map fun c => (c.through behindR).map mv := by
  have hk := ord4.1
  obtain ⟨hvl, hcum⟩ := retarget_legal
  have hchord : chordal 4 (trunk.retarget 4 (-1)) = chordal 4 trunk := N14_1.chordal_eq_of_cum hk hvl.1 trunk_legal.1 hcum
  have h1 := N72_7Fin.Fot.target_ready hk trunk_ready neg_one_ne (N5_2.ready_of_legal hvl)
  have hlaw := N49_3Fin.target_law hk trunk_legal.1 neg_one_ne
  have hT := N33_1FinBd.measurable_targetField (K := 4) neg_one_ne
  have mA := (N15_6.fieldGraph_graphPath hk hvl.1).1
  have mG := (N15_6.fieldGraph_graphPath hk trunk_legal.1).1
  have h2 := ae_good hvl
  rw [← S15A21.chordal_eq hk hvl.1] at h2
  have h2 := ae_of_ae_map mA.aemeasurable h2
  rw [← hlaw] at h2
  have h2 := ae_of_ae_map hT.aemeasurable h2
  have h3 := ae_good trunk_legal
  rw [← S15A21.chordal_eq hk trunk_legal.1] at h3
  have h3 := ae_of_ae_map mG.aemeasurable h3
  have mL := meas_first closed_L
  have mR := meas_mv.comp (meas_first closed_R)
  calc (chordal 4 trunk).map (fun c => c.through behindL)
      = (trunk.field 4).map ((fun c => c.through behindL) ∘ graphPath 4 trunk) := by
        rw [← Measure.map_map mL mG, S15A21.chordal_eq hk trunk_legal.1]
    _ = (trunk.field 4).map (((fun c => c.map mv) ∘ fun c => c.through behindR) ∘ (graphPath 4 (trunk.retarget 4 (-1)) ∘ targetField 4 (-1))) := by
        refine Measure.map_congr ?_
        filter_upwards [h1, h2, h3] with q a1 a2 a3
        exact first_part a3.2.1 a2.2.2.1 a2.2.2.2.1 a1
    _ = _ := by
        rw [← Measure.map_map mR (mA.comp hT), ← Measure.map_map mA hT, hlaw, S15A21.chordal_eq hk hvl.1, hchord]; rfl

end CriticalFK.P431
