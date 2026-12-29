import CriticalFK.P1895Local

/-! P1895: loops near a point; the jump of a loop is not constant near a point of its trace; finitely many connected pieces cover the crossing loops in a compact set. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166

variable {p : Bool} {S T : WallSystem}

theorem loop_unique (hS : ValidSystem p S) {L M : ST3.Loop} (hL : ∃ W, Occurs S W ∧ W.loop = L) (hM : ∃ W, Occurs S W ∧ W.loop = M) {x : Sph}
    (h1 : x ∈ L.trace) (h2 : x ∈ M.trace) : L = M := by
  obtain ⟨W, hW, rfl⟩ := hL
  obtain ⟨V, hV, rfl⟩ := hM
  by_contra hn
  exact (hS.2.2.2 W V hW hV hn).le_bot ⟨h1, h2⟩

/-- Near a point w a finite sum of jumps is, up to a constant, the sum over the loops through w. -/
theorem near_step (S : WallSystem) (F : Finset ST3.Loop) {O : Set ℂ} (hO : IsOpen O) {w : ℂ} (hw : w ∈ O) :
    ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ V ⊆ O ∧ ∃ c : ℝ, ∀ z ∈ V, step F S z = c + ∑ L ∈ F with pt w ∈ L.trace, jump S L z := by
  let A : Set Sph := ⋃ L ∈ F.filter (fun L => pt w ∉ L.trace), L.trace
  have hA : IsClosed A := (Finset.finite_toSet _).isClosed_biUnion fun L _ => P170.trace_isClosed L
  have hwA : pt w ∉ A := fun h => by
    obtain ⟨L, hL, h2⟩ := mem_iUnion₂.1 h
    exact (Finset.mem_filter.1 hL).2 h2
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hO.inter (hA.isOpen_compl.preimage OnePoint.continuous_coe)) w ⟨hw, hwA⟩
  have hK : IsPreconnected (pt '' Metric.ball w r) := (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have h1 : ∀ L ∈ F.filter (fun L => pt w ∉ L.trace), ∃ c : ℝ, ∀ z ∈ Metric.ball w r, jump S L z = c := fun L hL => by
    obtain ⟨j, hj⟩ := jump_const S hK (L := L) (disjoint_left.2 fun x hx hx2 => by
      obtain ⟨z, hz, rfl⟩ := hx
      exact (hb hz).2 (mem_iUnion₂.2 ⟨L, hL, hx2⟩))
    exact ⟨_, hj⟩
  choose! c hc using h1
  refine ⟨Metric.ball w r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun z hz => (hb hz).1, ∑ L ∈ F with pt w ∉ L.trace, c L, fun z hz => ?_⟩
  rw [step, ← Finset.sum_filter_add_sum_filter_not F (fun L => pt w ∈ L.trace), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun L hL => hc L hL z hz

/-- At most one loop goes through a point. -/
theorem sum_through (hS : ValidSystem p S) (f : ST3.Loop → ℝ) {F : Finset ST3.Loop} (hF : ∀ L ∈ F, ∃ W, Occurs S W ∧ W.loop = L) {x : Sph} {L : ST3.Loop} (hL : L ∈ F)
    (hx : x ∈ L.trace) : ∑ M ∈ F with x ∈ M.trace, f M = f L := by
  have : F.filter (fun M => x ∈ M.trace) = {L} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => loop_unique hS (hF M h.1) (hF L hL) h.2 hx, fun h => h ▸ ⟨hL, hx⟩⟩
  rw [this, Finset.sum_singleton]

theorem ae_pick {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) {P : ℂ → Prop} (h : ∀ᵐ z, z ∈ V → P z) : ∃ z ∈ V, P z := by
  by_contra hn
  push Not at hn
  have h0 : volume V = 0 := measure_mono_null (fun z hz => fun h2 => hn z hz (h2 hz)) h
  exact (hV.measure_pos volume hne).ne' h0

/-- The jump along a wall is not constant near a point of the wall. -/
theorem jump_jumps (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W) (hp : pole ∉ W.loop.trace) {V : Set ℂ} (hV : IsOpen V) {w : ℂ} (hw : w ∈ V)
    (ht : pt w ∈ W.loop.trace) (c : ℝ) : ¬ ∀ᵐ z, z ∈ V → jump S W.loop z = c := by
  intro h
  have hs := P209.sides (hS.1 W hW).1 .left
  obtain ⟨A, B, hAB, hB⟩ : ∃ A B, P209.TwoSides W.loop.trace A B ∧ pole ∈ B := by
    have : pole ∈ W.side .left ∪ W.side Side.left.opp := by rw [hs.union]; exact hp
    exact this.elim (fun h => ⟨_, _, hs.symm, h⟩) fun h => ⟨_, _, hs, h⟩
  have haw := away_eq hAB hB
  have hVo : IsOpen (pt '' V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hV
  have pick : ∀ C : Set Sph, IsOpen C → W.loop.trace ⊆ closure C → ∃ z ∈ V, pt z ∈ C ∧ jump S W.loop z = c := by
    intro C hC hcl
    obtain ⟨x, hxV, hxC⟩ := _root_.mem_closure_iff.1 (hcl ht) _ hVo (mem_image_of_mem _ hw)
    obtain ⟨z, hz, rfl⟩ := hxV
    obtain ⟨y, hy, h2⟩ := ae_pick (hV.inter (hC.preimage OnePoint.continuous_coe)) ⟨z, hz, hxC⟩ (h.mono fun y h3 h4 => h3 h4.1)
    exact ⟨y, hy.1, hy.2, h2⟩
  obtain ⟨a, -, ha, h1⟩ := pick A hAB.openA hAB.clA
  obtain ⟨b, -, hb, h2⟩ := pick B hAB.openB hAB.clB
  rw [jump_eq hS hW, haw, ite_eq_left ha] at h1
  rw [jump_eq hS hW, haw, ite_eq_right (fun h => hAB.disj.le_bot ⟨h, hb⟩)] at h2
  rw [← h2] at h1
  have := abs_leftSign W
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact Real.pi_ne_zero h3
  · rw [h3] at this; norm_num at this

/-- A connected set which is covered by crossing loops lies in one of them. -/
theorem one_loop (hS : ValidSystem p S) {U : Window} {D : Set ℂ} (hD : IsCompact D) (hDU : D ⊆ points U) {K : Set Sph} (hK : IsPreconnected K)
    (hc : ∀ x ∈ K, ∃ L ∈ crossing S U D, x ∈ L.trace) {x : Sph} (hx : x ∈ K) : ∃ L ∈ crossing S U D, x ∈ L.trace ∧ K ⊆ L.trace := by
  obtain ⟨L, hL, hxL⟩ := hc x hx
  refine ⟨L, hL, hxL, ?_⟩
  have hfin := crossing_finite hS hD hDU
  let B : Set Sph := ⋃ M ∈ crossing S U D \ {L}, M.trace
  have hB : IsClosed B := (hfin.subset sdiff_subset).isClosed_biUnion fun M _ => P170.trace_isClosed M
  have hd : Disjoint L.trace B := disjoint_left.2 fun y h1 h2 => by
    obtain ⟨M, hM, h3⟩ := mem_iUnion₂.1 h2
    exact hM.2 (loop_unique hS hM.1.1 hL.1 h3 h1)
  have hcov : K ⊆ L.trace ∪ B := fun y hy => by
    obtain ⟨M, hM, h⟩ := hc y hy
    by_cases e : M = L
    · exact Or.inl (e ▸ h)
    · exact Or.inr (mem_iUnion₂.2 ⟨M, ⟨hM, e⟩, h⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (P170.trace_isClosed L) hB hcov (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h hx) (disjoint_left.1 hd hxL)

/-- Pieces of one loop. -/
theorem loop_pieces (L : ST3.Loop) {C : Set Sph} (hC : IsClosed C) {O : Set Sph} (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ P : Set (Set Sph), P.Finite ∧ (∀ K ∈ P, IsPreconnected K ∧ K ⊆ L.trace ∩ O) ∧ L.trace ∩ C ⊆ ⋃₀ P := by
  let γ : ST3.ParametrizedLoop := Quot.out L
  let f : ℝ → Sph := fun t => γ (t : AddCircle (1 : ℝ))
  have hf : Continuous f := γ.continuous.comp (AddCircle.continuous_mk' 1)
  have ht : L.trace = range γ := rfl
  have hI : IsCompact (Icc (0:ℝ) 1 ∩ f ⁻¹' C) := isCompact_Icc.inter_right (hC.preimage hf)
  have ho : IsOpen (f ⁻¹' O) := hO.preimage hf
  obtain ⟨F, hF⟩ := hI.elim_finite_subcover (fun t : f ⁻¹' O => connectedComponentIn (f ⁻¹' O) (t:ℝ)) (fun t => ho.connectedComponentIn)
    fun t h => mem_iUnion.2 ⟨⟨t, hCO h.2⟩, mem_connectedComponentIn (hCO h.2)⟩
  refine ⟨(fun t : f ⁻¹' O => f '' connectedComponentIn (f ⁻¹' O) (t:ℝ)) '' F, F.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    refine ⟨isPreconnected_connectedComponentIn.image _ hf.continuousOn, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨ht ▸ mem_range_self _, connectedComponentIn_subset (f ⁻¹' O) (t:ℝ) hr⟩
  · rintro x ⟨hx, hxC⟩
    rw [ht] at hx
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨r, hr, e⟩ : ∃ r ∈ Icc (0:ℝ) 1, (r : AddCircle (1:ℝ)) = (t : AddCircle (1:ℝ)) :=
      ⟨Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
        refine (QuotientAddGroup.eq.2 ?_)
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨⌊t⌋, by rw [zsmul_eq_mul, mul_one]; linarith [Int.self_sub_floor t]⟩⟩
    have hrC : f r ∈ C := by change γ _ ∈ C; rw [e]; exact hxC
    obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 (hF ⟨hr, hrC⟩)
    exact ⟨_, ⟨u, hu, rfl⟩, r, h, congrArg γ e⟩

/-- **Finitely many connected pieces of the crossing loops cover their part in a compact set.** -/
theorem pieces (hS : ValidSystem p S) {U : Window} {C D : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ interior D) (hDU : D ⊆ points U) :
    ∃ P : Set (Set Sph), P.Finite ∧ (∀ K ∈ P, IsPreconnected K ∧ K ⊆ pt '' D ∧ ∃ L ∈ crossing S U D, K ⊆ L.trace) ∧
      ∀ L ∈ crossing S U C, L.trace ∩ pt '' C ⊆ ⋃₀ P := by
  have hCD' := hCD.trans interior_subset
  have hfin := crossing_finite hS hC (hCD'.trans hDU)
  have h := fun L : ST3.Loop => loop_pieces L (hC.image OnePoint.continuous_coe).isClosed (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior) (image_mono hCD)
  choose P h1 h2 h3 using h
  refine ⟨⋃ L ∈ crossing S U C, P L, hfin.biUnion fun L _ => h1 L, fun K hK => ?_, fun L hL x hx => ?_⟩
  · obtain ⟨L, hL, h4⟩ := mem_iUnion₂.1 hK
    exact ⟨(h2 L K h4).1, ((h2 L K h4).2.trans inter_subset_right).trans (image_mono interior_subset), L, crossing_mono hCD' hL, (h2 L K h4).2.trans inter_subset_left⟩
  · obtain ⟨K, h5, h6⟩ := h3 L hx
    exact ⟨K, mem_iUnion₂.2 ⟨L, hL, h5⟩, h6⟩

/-- Locally constant almost everywhere on a connected open set. -/
theorem const_of_local {E : Set ℂ} (hE : IsOpen E) (hEc : IsPreconnected E) {f : ℂ → ℝ}
    (h : ∀ w ∈ E, ∃ V, IsOpen V ∧ w ∈ V ∧ ∃ c, ∀ᵐ z, z ∈ V → f z = c) : ∃ c, ∀ᵐ z, z ∈ E → f z = c := by
  choose! V hV hwV c hc using h
  rcases E.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨0, ae_of_all _ fun z hz => absurd hz (notMem_empty z)⟩
  have hloc : ∀ a ∈ E, ∀ b ∈ V a ∩ E, c b = c a := fun a ha b hb => by
    obtain ⟨z, hz, h1, h2⟩ := ae_pick ((hV a ha).inter (hV b hb.2)) ⟨b, hb.1, hwV b hb.2⟩ (P := fun z => f z = c a ∧ f z = c b)
      ((hc a ha).mp ((hc b hb.2).mono fun z h1 h2 h3 => ⟨h2 h3.1, h1 h3.2⟩))
    exact h2.symm.trans h1
  have hall : ∀ a ∈ E, c a = c w := by
    intro a ha
    by_contra hn
    let A : Set ℂ := ⋃ b ∈ {b | b ∈ E ∧ c b = c w}, V b ∩ E
    let B : Set ℂ := ⋃ b ∈ {b | b ∈ E ∧ c b ≠ c w}, V b ∩ E
    have hA : IsOpen A := isOpen_biUnion fun b hb => (hV b hb.1).inter hE
    have hB : IsOpen B := isOpen_biUnion fun b hb => (hV b hb.1).inter hE
    obtain ⟨x, hx, hxA, hxB⟩ := hEc A B hA hB (fun b hb => by
      by_cases e : c b = c w
      · exact Or.inl (mem_iUnion₂.2 ⟨b, ⟨hb, e⟩, hwV b hb, hb⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨b, ⟨hb, e⟩, hwV b hb, hb⟩))
      ⟨w, hw, mem_iUnion₂.2 ⟨w, ⟨hw, rfl⟩, hwV w hw, hw⟩⟩ ⟨a, ha, mem_iUnion₂.2 ⟨a, ⟨ha, hn⟩, hwV a ha, ha⟩⟩
    obtain ⟨b, hb, h1⟩ := mem_iUnion₂.1 hxA
    obtain ⟨b', hb', h2⟩ := mem_iUnion₂.1 hxB
    exact hb'.2 ((hloc b' hb'.1 x h2).symm.trans ((hloc b hb.1 x h1).trans hb.2))
  refine ⟨c w, ?_⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun a ha => ?_
  have haE : a ∈ E := by by_contra hn; exact ha fun h => absurd h hn
  refine ⟨V a ∩ {z | ¬ (z ∈ E → f z = c w)}, by rw [inter_comm]; exact inter_mem_nhdsWithin _ ((hV a haE).mem_nhds (hwV a haE)), ?_⟩
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (hc a haE))
  exact fun h2 => hz.2 fun hzE => (h2 hz.1).trans (hall a haE)

end CriticalFK.P1895
