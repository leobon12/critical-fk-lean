import CriticalFK.P466Cut
import CriticalFK.P466Ae

/-! P466: the first time at which the path towards `y` meets the arc between `y` and `y'`, as a Borel function of the marks and the signed record; it
is a stopping time up to null sets as soon as the path meets the arc almost surely. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open CriticalFK.S05 CriticalFK.S07 CriticalFK.S44

/-- A dense sequence of times, and one of `[0,1]`. -/
def Dt : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
def Du (m : ℕ) : ℝ := max 0 (min (TopologicalSpace.denseSeq ℝ m) 1)

/-- The arc, parametrized by `[0,1]`. -/
def seg (x y y' : ℂ) (u : ℝ) : ℂ := S04.circleFrom x (min (S04.turn x y) (S04.turn x y') +
  u * (max (S04.turn x y) (S04.turn x y') - min (S04.turn x y) (S04.turn x y')))

/-- The path, by its formula. -/
def loc (x y : ℂ) (F : SignedRecord) (s : ℝ≥0) : ℂ := P110.Mo x (P101.mid x y) (F.geometry.full s)

/-- The arc is met up to the time `t`. -/
def ev (x y y' : ℂ) (t : ℝ≥0) (F : SignedRecord) : Prop :=
  ∀ n : ℕ, ∃ k m : ℕ, dist (loc x y F (min (Dt k) t)) (seg x y y' (Du m)) < 1 / ((n : ℝ) + 1)

theorem seg_cont (x y y' : ℂ) : Continuous (seg x y y') := by
  unfold seg; exact (circleFrom_cont x).comp (by fun_prop)

theorem seg_image (x y y' : ℂ) : arc x y y' = seg x y y' '' Icc 0 1 := by
  have hab : min (S04.turn x y) (S04.turn x y') ≤ max (S04.turn x y) (S04.turn x y') := min_le_max
  unfold arc seg
  set a := min (S04.turn x y) (S04.turn x y')
  set b := max (S04.turn x y) (S04.turn x y')
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hab.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
        show S04.circleFrom x (a + 0 * (b - a)) = _
        rw [zero_mul, add_zero, le_antisymm hv.1 (hv.2.trans h.ge)]⟩
    · have h1 : 0 < b - a := sub_pos.2 h
      refine ⟨(v - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hv.1) h1.le, (div_le_one h1).2 (by linarith [hv.2])⟩, ?_⟩
      show S04.circleFrom x _ = _
      rw [div_mul_cancel₀ _ h1.ne', add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    have h1 : 0 ≤ b - a := sub_nonneg.2 hab
    exact ⟨_, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩

variable {x y y' : ℂ} {F : SignedRecord}

theorem ev_iff (hc : Continuous (loc x y F)) (t : ℝ≥0) : ev x y y' t F ↔ ∃ s ≤ t, loc x y F s ∈ arc x y y' := by
  let G : ℝ≥0 × ℝ → ℝ := fun p => dist (loc x y F (min p.1 t)) (seg x y y' (max 0 (min p.2 1)))
  have hG : Continuous G := (hc.comp (by fun_prop)).dist ((seg_cont x y y').comp (by fun_prop))
  constructor
  · intro h
    obtain ⟨p, hp, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
      ⟨(0, 0), ⟨le_rfl, zero_le⟩, le_rfl, zero_le_one⟩ hG.continuousOn
    have h0 : G p = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hne) : 0 < G p)
      obtain ⟨k, m, hkm⟩ := h n
      have h1 : G p ≤ G (min (Dt k) t, Du m) := hmin ⟨⟨zero_le, min_le_right _ _⟩, le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      have h2 : max 0 (min (Du m) 1) = Du m := by
        have q1 : Du m ≤ 1 := max_le zero_le_one (min_le_right _ _)
        have q0 : 0 ≤ Du m := le_max_left _ _
        rw [min_eq_left q1, max_eq_right q0]
      have h3 : G (min (Dt k) t, Du m) = dist (loc x y F (min (Dt k) t)) (seg x y y' (Du m)) := by
        show dist (loc x y F (min (min (Dt k) t) t)) (seg x y y' (max 0 (min (Du m) 1))) = _
        rw [h2, min_assoc, min_self]
      linarith
    refine ⟨min p.1 t, min_le_right _ _, ?_⟩
    rw [dist_eq_zero.1 h0, seg_image]
    exact ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩
  · rintro ⟨s, hs, hsA⟩ n
    rw [seg_image] at hsA
    obtain ⟨u, hu, e⟩ := hsA
    have h0 : G (s, u) = 0 := by
      show dist (loc x y F (min s t)) (seg x y y' (max 0 (min u 1))) = 0
      rw [min_eq_left hs, min_eq_left hu.2, max_eq_right hu.1, e, dist_self]
    have ho : IsOpen {p | G p < 1 / ((n : ℝ) + 1)} := isOpen_lt hG continuous_const
    have hd : DenseRange (Prod.map (TopologicalSpace.denseSeq ℝ≥0) (TopologicalSpace.denseSeq ℝ)) :=
      (TopologicalSpace.denseRange_denseSeq _).prodMap (TopologicalSpace.denseRange_denseSeq _)
    obtain ⟨⟨k, m⟩, hkm⟩ := hd.exists_mem_open ho ⟨(s, u), by show G (s, u) < _; rw [h0]; positivity⟩
    exact ⟨k, m, hkm⟩

/-- **The time of separation as a function of the record.** -/
def hit (x y y' : ℂ) (F : SignedRecord) : ℝ≥0 := sInf {q | ∃ k, q = Dt k ∧ ev x y y' (Dt k) F}

theorem hit_eq (hc : Continuous (loc x y F)) (h : ∃ t, loc x y F t ∈ arc x y y') :
    hit x y y' F = sInf {t : ℝ≥0 | loc x y F t ∈ arc x y y'} := by
  obtain ⟨h1, h2⟩ := exists_first hc (arc_compact x y y').isClosed h
  set σ := sInf {t : ℝ≥0 | loc x y F t ∈ arc x y y'}
  have key : ∀ t, ev x y y' t F ↔ σ ≤ t := fun t => by
    rw [ev_iff hc]
    exact ⟨fun ⟨s, hs, hA⟩ => (not_lt.1 fun k => h2 s k hA).trans hs, fun hs => ⟨σ, hs, h1⟩⟩
  have hd : ∀ b, σ < b → ∃ k, σ < Dt k ∧ Dt k < b := fun b hb => by
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hb)
    exact ⟨k, hk⟩
  refine le_antisymm (le_of_forall_gt fun b hb => ?_) (le_csInf ?_ ?_)
  · obtain ⟨k, hk1, hk2⟩ := hd b hb
    exact (csInf_le (OrderBot.bddBelow _) (show Dt k ∈ {q | ∃ k, q = Dt k ∧ ev x y y' (Dt k) F} from ⟨k, rfl, (key _).2 hk1.le⟩)).trans_lt hk2
  · obtain ⟨k, hk1, -⟩ := hd (σ + 1) (lt_add_of_pos_right _ one_pos)
    exact ⟨_, k, rfl, (key _).2 hk1.le⟩
  · rintro _ ⟨k, rfl, hk⟩; exact (key _).1 hk

/-! ### Measurability -/

theorem measurable_geometry : Measurable SignedRecord.geometry :=
  measurable_fst.comp (comap_measurable (fun e : SignedRecord => (e.geometry, e.revealed)))

theorem full_meas (s : ℝ≥0) : Measurable fun F : SignedRecord => F.geometry.full s :=
  (measurable_pi_apply s).comp (P112.measurable_full.comp measurable_geometry)

theorem mo_meas {A : Type} [MeasurableSpace A] {x m z : A → ℂ} (hx : Measurable x) (hm : Measurable m) (hz : Measurable z) :
    Measurable fun t => P110.Mo (x t) (m t) (z t) := by
  unfold P110.Mo
  exact ((hx.mul hm).mul ((hm.mul hz).add_const 1)).div (hz.add hm)

section Joint
variable {Ω : Type} [MeasurableSpace Ω] {X Y Y' : Ω → ℂ}

theorem measurable_seg (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y') (u : ℝ) :
    Measurable fun ω => seg (X ω) (Y ω) (Y' ω) u := by
  have h1 : Measurable fun ω => S04.turn (X ω) (Y ω) := P91.measurable_turn.comp (hX.prodMk hY)
  have h2 : Measurable fun ω => S04.turn (X ω) (Y' ω) := P91.measurable_turn.comp (hX.prodMk hY')
  unfold seg S04.circleFrom
  fun_prop

/-- The path at a rational time, in marks and record. -/
theorem measurable_loc (hX : Measurable X) (hY : Measurable Y) (s : ℝ≥0) :
    Measurable fun p : Ω × SignedRecord => loc (X p.1) (Y p.1) p.2 s := by
  have hm : Measurable fun ω => P101.mid (X ω) (Y ω) := by
    have h := hX.prodMk hY
    have h2 := P101.measurable_mid.comp h
    exact h2
  have a1 : Measurable fun p : Ω × SignedRecord => X p.1 := hX.comp measurable_fst
  have a2 : Measurable fun p : Ω × SignedRecord => P101.mid (X p.1) (Y p.1) := by
    have h : Measurable ((fun ω => P101.mid (X ω) (Y ω)) ∘ (Prod.fst : Ω × SignedRecord → Ω)) := hm.comp measurable_fst
    exact h
  have a3 : Measurable fun p : Ω × SignedRecord => p.2.geometry.full s := by
    have h : Measurable ((fun F : SignedRecord => F.geometry.full s) ∘ (Prod.snd : Ω × SignedRecord → SignedRecord)) :=
      (full_meas s).comp measurable_snd
    exact h
  have h := mo_meas a1 a2 a3
  exact h

theorem measurable_ev (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y') (t : ℝ≥0) :
    MeasurableSet {p : Ω × SignedRecord | ev (X p.1) (Y p.1) (Y' p.1) t p.2} := by
  have h : ∀ n k m : ℕ, MeasurableSet {p : Ω × SignedRecord |
      dist (loc (X p.1) (Y p.1) p.2 (min (Dt k) t)) (seg (X p.1) (Y p.1) (Y' p.1) (Du m)) < 1 / ((n : ℝ) + 1)} := fun n k m =>
    measurableSet_lt ((measurable_loc hX hY _).dist ((measurable_seg hX hY hY' _).comp measurable_fst)) measurable_const
  have e : {p : Ω × SignedRecord | ev (X p.1) (Y p.1) (Y' p.1) t p.2} = ⋂ n : ℕ, ⋃ k : ℕ, ⋃ m : ℕ, {p : Ω × SignedRecord |
      dist (loc (X p.1) (Y p.1) p.2 (min (Dt k) t)) (seg (X p.1) (Y p.1) (Y' p.1) (Du m)) < 1 / ((n : ℝ) + 1)} := by
    ext p; simp only [ev, mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m => h n k m

theorem measurable_hit (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y') :
    Measurable (Function.uncurry fun ω F => hit (X ω) (Y ω) (Y' ω) F) := by
  refine measurable_of_Iio fun a => ?_
  let hs : Ω × SignedRecord → Set ℝ≥0 := fun p => {q | ∃ k, q = Dt k ∧ ev (X p.1) (Y p.1) (Y' p.1) (Dt k) p.2}
  rcases eq_or_ne a 0 with rfl | ha
  · convert MeasurableSet.empty using 1
    ext p; simp
  have e : (Function.uncurry fun ω F => hit (X ω) (Y ω) (Y' ω) F) ⁻¹' Iio a =
      (⋃ k : {k // Dt k < a}, {p | ev (X p.1) (Y p.1) (Y' p.1) (Dt k) p.2}) ∪
        ⋂ k : ℕ, {p | ev (X p.1) (Y p.1) (Y' p.1) (Dt k) p.2}ᶜ := by
    ext p
    show hit _ _ _ _ < a ↔ _
    unfold hit
    by_cases hne : ∃ k, ev (X p.1) (Y p.1) (Y' p.1) (Dt k) p.2
    · obtain ⟨k0, hk0⟩ := hne
      constructor
      · intro h
        obtain ⟨_, ⟨k, rfl, hk⟩, hka⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (show (hs p).Nonempty from ⟨_, k0, rfl, hk0⟩)).1 h
        exact Or.inl (mem_iUnion.2 ⟨⟨k, hka⟩, hk⟩)
      · rintro (h | h)
        · obtain ⟨⟨k, hka⟩, hk⟩ := mem_iUnion.1 h
          exact (csInf_le (OrderBot.bddBelow _) (show Dt k ∈ hs p from ⟨k, rfl, hk⟩)).trans_lt hka
        · exact absurd hk0 (mem_iInter.1 h k0)
    · have h0 : {q | ∃ k, q = Dt k ∧ ev (X p.1) (Y p.1) (Y' p.1) (Dt k) p.2} = ∅ := by
        ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨k, -, hk⟩; exact hne ⟨k, hk⟩
      rw [h0, NNReal.sInf_empty]
      refine iff_of_true (pos_iff_ne_zero.2 ha) (Or.inr (mem_iInter.2 fun k hk => hne ⟨k, hk⟩))
  rw [e]
  exact (MeasurableSet.iUnion fun k => measurable_ev hX hY hY' _).union
    (MeasurableSet.iInter fun k => (measurable_ev hX hY hY' _).compl)

end Joint

theorem past_full (t s : ℝ≥0) : Measurable[signedPast t] fun F : SignedRecord => F.geometry.full (min s t) := by
  have h : Measurable[signedPast t] fun e : SignedRecord => (fun s : ℝ≥0 => (e.geometry.full (min s t), e.revealed (min s t))) :=
    comap_measurable _
  have h1 : Measurable fun f : ℝ≥0 → ℂ × S10.Layer => (f s).1 := measurable_fst.comp (measurable_pi_apply s)
  exact h1.comp h

theorem past_ev (x y y' : ℂ) (t : ℝ≥0) : MeasurableSet[signedPast t] {F | ev x y y' t F} := by
  have h : ∀ n k m : ℕ, MeasurableSet[signedPast t] {F : SignedRecord |
      dist (loc x y F (min (Dt k) t)) (seg x y y' (Du m)) < 1 / ((n : ℝ) + 1)} := fun n k m => by
    have h1 : Measurable fun z : ℂ => P110.Mo x (P101.mid x y) z := mo_meas measurable_const measurable_const measurable_id
    have h2 : MeasurableSet {z : ℂ | dist (P110.Mo x (P101.mid x y) z) (seg x y y' (Du m)) < 1 / ((n : ℝ) + 1)} :=
      measurableSet_lt (h1.dist measurable_const) measurable_const
    exact past_full t (Dt k) h2
  have e : {F : SignedRecord | ev x y y' t F} = ⋂ n : ℕ, ⋃ k : ℕ, ⋃ m : ℕ, {F : SignedRecord |
      dist (loc x y F (min (Dt k) t)) (seg x y y' (Du m)) < 1 / ((n : ℝ) + 1)} := by
    ext p; simp only [ev, mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m => h n k m

theorem hit_meas (x y y' : ℂ) : Measurable (hit x y y') := by
  have h1 := measurable_hit (Ω := Unit) (X := fun _ => x) (Y := fun _ => y) (Y' := fun _ => y') measurable_const measurable_const
    measurable_const
  have h2 : Measurable fun F : SignedRecord => ((), F) := measurable_prodMk_left
  have h3 := h1.comp h2
  exact h3

/-- **A stopping time.** -/
theorem stop_hit (c : ℝ) (x y y' : ℂ) (h : ∀ᵐ J ∂levelLaw c, Continuous (loc x y (S44.signedExploration c x y J)) ∧
    ∃ t, loc x y (S44.signedExploration c x y J) t ∈ arc x y y') : AEStop c x y (hit x y y') := by
  refine ⟨?_, fun t => ⟨_, past_ev x y y' t, ?_⟩⟩
  · exact hit_meas x y y'
  · filter_upwards [h] with J hJ
    obtain ⟨h1, h2⟩ := exists_first hJ.1 (arc_compact x y y').isClosed hJ.2
    show _ ↔ ev x y y' t (S44.signedExploration c x y J)
    rw [hit_eq hJ.1 hJ.2, ev_iff hJ.1]
    exact ⟨fun hs => ⟨_, hs, h1⟩, fun ⟨s, hs, hA⟩ => (not_lt.1 fun k => h2 s k hA).trans hs⟩

end CriticalFK.P466
