import CriticalFK.P2121Count
import CriticalFK.P1957

/-! P2121: near a typical point s of the scales the numbers of large bridges in the requests of a chart are fixed. Only the bridges are
counted: their sizes stand exactly in the key, so nothing about the sides of the rings is needed. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2121
open I01 P1923 P1959 P1960

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Two designated bridges never stand at one step: the darts at the active edge would belong to two pieces. -/
theorem apart_all (hx : c.Realized x P m) : Apart c P m x := by
  intro i j a ε ε' hi hj hij hf
  have A : P865.Adm x P (P865.reqs c) m := P865.adm_of hx.1
  obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi rfl (A.valid i _ hi)
  obtain ⟨z', e', -, k2', k3', k4', k5'⟩ := P1647.jump_read hj rfl (A.valid j _ hj)
  obtain ⟨d, hd⟩ := P1118.caller_of_state k2
  obtain ⟨w, hw, hpe, -, hs, -⟩ := P872.step_data hd k3
  cases k2.symm.trans hw
  have h1 : z.frame.active ∈ z.disk.boundary := P1312.frame_boundary hd k2 (P874.valid_pos hpe.1) (.inl rfl)
  obtain ⟨q, -, y, -, hy⟩ := (P656.boundary_mem _).1 h1
  have own : ∀ {Y i ε z e}, (readMosaicPiece x P (P865.reqs c) m i (.bridge a ε)).before = some z →
      (readMosaicPiece x P (P865.reqs c) m i (.bridge a ε)).events = [e] →
      Y ∈ range z.disk.dart → Y ∉ range e.child.dart → Y ∉ range e.after.disk.dart →
      Y ∈ (readMosaicPiece x P (P865.reqs c) m i (.bridge a ε)).ownedDarts := by
    intro Y i ε z e a1 a2 a0 a3 a4
    unfold MosaicPiece.ownedDarts
    rw [P865.request_eq]
    exact ⟨⟨z, a1, a0⟩, fun e' he' => by rw [a2, List.mem_singleton] at he'; subst he'; exact ⟨a3, a4⟩⟩
  have hf' : (readMosaicPiece x P (P865.reqs c) m i (.bridge a ε)).first = (readMosaicPiece x P (P865.reqs c) m j (.bridge a ε')).first := hf
  rw [← hf'] at k2' k3'
  cases k2.symm.trans k2'
  cases k3.symm.trans k3'
  have n1 : z.disk.dart y ∉ range e.child.dart := fun h => hs.slot _ (.inl h) hy
  have n2 : z.disk.dart y ∉ range e.after.disk.dart := fun h => hs.slot _ (.inr h) hy
  exact Set.disjoint_left.1 (A.apart i _ j _ hi hj hij).1 (own k4 k5 ⟨y, rfl⟩ n1 n2) (own k4' k5' ⟨y, rfl⟩ n1 n2)

/-- Large bridges of a sweep, from its word. -/
theorem sweep_down {i a t u} (hi : (P1752.reqs c)[i]? = some (.sweep a t u)) {κ : ℚ} (hκ : 0 < κ) :
    sweepBig c P m x i κ false =
      bigMoves (keyWord c (rawChartKey c x P m) (sweepRank (P1752.reqs c) i)) false (κ * palmBlue x + 2) := by
  rw [word_eq hi, moves_eq, sweepBig_eq hi]
  change (P1752.pieceOf c x P m i (.sweep a t u)).events.countP _ = _
  refine List.countP_congr fun e he => ?_
  have h0 : 0 ≤ (κ : ℝ) * palmBlue x := by positivity
  rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> simp [Big, F14.Step.increment]
  · constructor <;> intro h <;> linarith
  · have : (0 : ℝ) ≤ runs.length := Nat.cast_nonneg _
    linarith

/-- A designated bridge is large if its form is positive; a slice of a ring is no bridge. -/
theorem jump_down (hP : 1 < P) (hx : c.Realized x P m) {i r} (hi : (P1752.reqs c)[i]? = some r) (hr : r.isJump = true) (κ : ℚ) :
    sweepBig c P m x i κ false =
      if isUp r = false ∧ 0 < lin c (keyForm c (.bridge i) - (κ : ℝ) • centralForm c) (keyScales c P (rawChartKey c x P m)) then 1 else 0 := by
  obtain ⟨e, he, h1, h2, hk⟩ := jump_get hx hi hr
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  have e1 : sweepBig c P m x i κ false = if Big (κ * palmBlue x) false e.step then 1 else 0 := by
    rw [sweepBig_eq hi, h1, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons h3, h4]
    simp [List.countP_cons]
  rw [e1]
  refine if_congr ?_ rfl rfl
  cases r with
  | bridge a ε =>
    obtain ⟨s, k, hs⟩ : ∃ s k, e.step = .bridge s k := by simpa [isUp] using hk
    have hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some (P1752.pieceOf c x P m i (.bridge a ε)) := P1302.piece_at hi
    have e2 : lin c (keyForm c (.bridge i)) (keyScales c P (rawChartKey c x P m)) = k / P := by
      rw [lin_key hx (bridge_mem hi) (by simp)]
      simp only [mosaicFirstValue, hp, Option.bind_some, he, List.head?_cons, Option.map_some, hs]
      simp
    have hP0 : 0 < P := by linarith
    rw [lin_sub, lin_smul, e2, lin_central hx, hs]
    simp only [Big, isUp, true_and]
    rw [show (k : ℝ) / P - κ * (palmBlue x / P) = (k - κ * palmBlue x) / P by ring, div_pos_iff_of_pos_right hP0, sub_pos]
  | face a ε =>
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa [isUp] using hk
    simp [hs, Big, isUp]
  | chunk a ε t u =>
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa [isUp] using hk
    simp [hs, Big, isUp]
  | _ => cases hr

/-- The forms whose sign counts the designated bridges. -/
def bridgeForms (c : FiniteChartCode) : Set (Fin c.firsts → ℝ) :=
  (fun q : ℕ × ℚ => keyForm c (.bridge q.1) - (q.2 : ℝ) • centralForm c) ''
    ({j | ∃ a ε, (P1752.reqs c)[j]? = some (.bridge a ε)} ×ˢ cutoffs c)

theorem bridgeForms_finite (c : FiniteChartCode) : (bridgeForms c).Finite :=
  Set.Finite.image _ (Set.Finite.prod ((Set.finite_Iio (P1752.reqs c).length).subset
    fun _ ⟨_, _, h⟩ => (List.getElem?_eq_some_iff.1 h).1) (cutoffs_finite c))

theorem bridgeForms_ne : ∀ w ∈ bridgeForms c, w ≠ 0 := by
  rintro w ⟨⟨j, κ⟩, ⟨⟨a, ε, hj⟩, -⟩, rfl⟩ h
  refine cut_ne hj rfl κ ?_
  rw [cutForm, show sizeForm c j = keyForm c (.bridge j) by simp only [sizeForm, hj]]
  exact h

/-- Typical scales for the matching. -/
structure Typical (c : FiniteChartCode) (s : ChartScales) : Prop where
  calm : s ∈ Calm c
  forms : ∀ w ∈ bridgeForms c, lin c w s ≠ 0

/-- **Near a typical point the numbers of large bridges are fixed.** -/
theorem numbers (hc : c.Separable) {P : ℕ → ℝ} (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) {s : ChartScales} (hs : Typical c s) :
    ∃ (M : ℕ → ℚ → ℕ) (V : Set ChartScales), IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ x m, c.Realized x (P j) m →
      keyScales c (P j) (rawChartKey c x (P j) m) ∈ V → ∀ i, ∀ κ ∈ cutoffs c, sweepBig c (P j) m x i κ false = M i κ := by
  by_cases hpos : 0 < lin c (centralForm c) s
  swap
  · -- no chart is near s
    have h0 : lin c (centralForm c) s < 0 := lt_of_le_of_ne (not_lt.1 hpos) hs.calm.1
    refine ⟨fun _ _ => 0, {s | lin c (centralForm c) s < 0}, isOpen_lt (lin_continuous _ _) continuous_const, h0, .of_forall
      fun j x m hx hk => absurd (show lin c (centralForm c) _ < 0 from hk) (not_lt.2 ?_)⟩
    rw [lin_central hx]
    have := hP j
    positivity
  obtain ⟨N, hN⟩ := P1957.Gap3_of c hc 0 P hP ht
  have hT : (Set.Iio c.key.schema.sweeps ×ˢ cutoffs c).Finite := (Set.finite_Iio _).prod (cutoffs_finite c)
  set T := Set.Iio c.key.schema.sweeps ×ˢ cutoffs c
  have hG : ∀ q : ℕ × ℚ, ∃ V, IsOpen V ∧ s ∈ V ∧ (q ∈ T → ∀ᶠ j in atTop, ∀ k, keyScales c (P j) k ∈ V → ∀ θ : ℝ,
      |θ - q.2 * (P j * lin c (centralForm c) (keyScales c (P j) k))| ≤ 3 * P j ^ (3/4 : ℝ) →
        bigMoves (keyWord c k q.1) false θ = N s q.1 q.2 false) := by
    intro q
    by_cases hq : q ∈ T
    · obtain ⟨V, a1, a2, a3⟩ := (hN s hs.calm hpos q.1 hq.1 q.2 hq.2 false).2 3
      exact ⟨V, a1, a2, fun _ => a3⟩
    · exact ⟨univ, isOpen_univ, trivial, fun h => absurd h hq⟩
  choose V hVo hVs hV using hG
  refine ⟨fun i κ => match (P1752.reqs c)[i]? with
      | some r => if r.isSweep = true then N s (sweepRank (P1752.reqs c) i) κ false else
          if r.isJump = true ∧ isUp r = false ∧ 0 < lin c (keyForm c (.bridge i) - (κ : ℝ) • centralForm c) s then 1 else 0
      | none => 0,
    (⋂ w ∈ bridgeForms c, near c s w) ∩ ⋂ q ∈ T, V q,
    ((bridgeForms_finite c).isOpen_biInter fun w _ => near_open s w).inter (hT.isOpen_biInter fun q _ => hVo q),
    ⟨mem_iInter₂.2 fun w hw => near_self (hs.forms w hw), mem_iInter₂.2 fun q _ => hVs q⟩, ?_⟩
  filter_upwards [(Filter.eventually_all_finite hT).2 fun q hq => hV q hq] with j h1 x m hx hk i κ hκ
  have hP1 := hP j
  rcases hi : (P1752.reqs c)[i]? with _ | r
  · exact sweepBig_none hi κ false
  · dsimp only
    by_cases hr : r.isSweep = true
    · rw [ite_eq_left hr]
      obtain ⟨a, t, u, rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> first | exact ⟨_, _, _, rfl⟩ | cases hr
      have hq : (sweepRank (P1752.reqs c) i, κ) ∈ T :=
        ⟨(List.getElem?_eq_some_iff.1 (P865.filter_get MosaicRequest.isSweep _ hi hr)).1, hκ⟩
      have hb : P j * lin c (centralForm c) (keyScales c (P j) (rawChartKey c x (P j) m)) = palmBlue x := by
        rw [lin_central hx]; field_simp
      have h1P : 1 ≤ P j ^ (3/4 : ℝ) := Real.one_le_rpow hP1.le (by norm_num)
      rw [sweep_down hi hκ.1]
      refine h1 _ hq _ (mem_iInter₂.1 hk.2 _ hq) _ ?_
      rw [hb, add_sub_cancel_left, abs_of_nonneg (by norm_num)]
      linarith
    · rw [ite_eq_right hr]
      by_cases hj : r.isJump = true
      · rw [jump_down hP1 hx hi hj]
        refine if_congr ⟨fun h => ⟨hj, h.1, ?_⟩, fun h => ⟨h.2.1, ?_⟩⟩ rfl rfl
        all_goals
          obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
            cases r <;> first | exact ⟨_, _, rfl⟩ | (cases hj; done) | exact (by simp [isUp] at h : False).elim
          have h3 := (near_read (mem_iInter₂.1 hk.1 _ ⟨(i, κ), ⟨⟨a, ε, hi⟩, hκ⟩, rfl⟩)).2
        · exact h3.1 h.2
        · exact h3.2 h.2.2
      · rw [other_big hi (by simpa using hr) (by simpa using hj), ite_eq_right fun h => hj h.1]

end CriticalFK.P2121
