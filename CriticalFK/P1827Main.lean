import CriticalFK.P1827Limit

/-! P1827: the limit of `mainBlue` along a marked comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open S09 S03 ST1 P539 I01

theorem blue_comp {x : FiniteSample} {H : Source x ≃ₜ Sph} {I : SourceLoop x} {η : ST3.ParametrizedLoop}
    (h : Function.Injective η ∧ range η = H '' tr x I) :
    ∃ p, H '' blueSide (representative x.2.1) I = connectedComponentIn (ST3.loopOf η).traceᶜ p := by
  set M := representative x.2.1
  have hx : flagInclusion M.1.val I.out (triangleCorner 0) ∈ (interfaceTrace M.1.val M.2 I)ᶜ := P539.corner_off M I _
  have hT : (ST3.loopOf η).trace = H '' interfaceTrace M.1.val M.2 I := (ST3.trace_loopOf η).trans h.2
  exact ⟨_, (H.image_connectedComponentIn hx).trans (congrArg (fun T => connectedComponentIn T
      (H (flagInclusion M.1.val I.out (triangleCorner 0))))
        ((image_compl_eq H.bijective).trans (congrArg compl hT.symm)))⟩

theorem mainBlue_limit {z : ℕ → PalmSample} {S : SphereMarked} (hM : MarkedComparison (fun j => markOf (z j)) S)
    (hG : P705.GoodMarked S) (hy : S.1.1.2.IsSimpleDisjoint) (hS : S.2.2 = false)
    (hat : ∀ p, (S.1.1.1.2 : Measure ST3.Sphere) {p} = 0) {col : ST3.Occurrence S.1.1.2 → Bool} (hcol : Alternates col)
    {i0 : ST3.Occurrence S.1.1.2} (hi0 : ST3.occurrenceLoop i0 = S.2.1) (hc0 : col i0 = false)
    {i : ST3.Occurrence S.1.1.2} (hi : MostEven S.1 i) :
    Tendsto (fun j => P704.mainBlue (P704.bareOf (z j))) atTop (𝓝 (sideMass S.1 i (col i))) := by
  obtain ⟨H, η0, -, -, w, ⟨η, hη, hm⟩, r, l, -, -, hF, -⟩ := hM
  obtain ⟨hs, -, hf⟩ := hG
  let x : ℕ → FiniteSample := fun j => (markOf (z j)).1
  let c : ∀ j, SourceLoop (x j) := fun j => (markOf (z j)).2.1
  let L : ∀ j, SourceLoop (x j) → ST3.Loop := fun j I => ST3.loopOf (η j I)
  have hpr (j : ℕ) : IsProbabilityMeasure (placedArea (x j) (H j)) := P191.placed_probability _ _
  have hν : IsProbabilityMeasure (S.1.1.1.2 : Measure ST3.Sphere) := S.1.1.1.2.2
  have simp' (j I) : (L j I).IsSimple := ⟨η j I, rfl, (hη j I).1⟩
  have tra (j I) : (L j I).trace = H j '' tr (x j) I := (ST3.trace_loopOf _).trans (hη j I).2
  have dis (j I J) (h : I ≠ J) : Disjoint (L j I).trace (L j J).trace := by
    rw [tra, tra]; exact (disjoint_image_iff (H j).injective).2 (disjoint_traces _ h)
  have hMat : Matches S.1.1.2 L := fun ε hε => (hm ε hε).mono fun j ⟨A', B', e, h1, h2, h3⟩ =>
    ⟨A', B', e, fun i => (h1 i).1, h2, h3⟩
  have : ∀ j, Nonempty (SourceLoop (x j)) := fun j => ⟨c j⟩
  obtain ⟨sel, t1, t2⟩ := exists_sel hy hMat
  have hinf (k) : (OnePoint.infty : ST3.Sphere) ∉ (ST3.occurrenceLoop k).trace := (hs.2 k).2.1
  have off (k) : ∀ᶠ j in atTop, (OnePoint.infty : ST3.Sphere) ∉ (L j (sel k j)).trace :=
    (t1 k).eventually (P191.trace_open_plane.mem_nhds (hinf k))
  -- the blue bit
  let β : ℕ → ST3.Occurrence S.1.1.2 → Bool := fun j k =>
    if h : (OnePoint.infty : ST3.Sphere) ∉ (L j (sel k j)).trace then (blue_side (hη j (sel k j)) h).choose else false
  have hβ (j k) (h : (OnePoint.infty : ST3.Sphere) ∉ (L j (sel k j)).trace) :
      H j '' blueSide (representative (x j).2.1) (sel k j) = S08.sideDomain (L j (sel k j)) (β j k) := by
    simp only [β, dite_eq_left h]; exact (blue_side (hη j (sel k j)) h).choose_spec
  have area (j I) : blueArea (representative (x j).2.1) I =
      (placedArea (x j) (H j) (H j '' blueSide (representative (x j).2.1) I)).toReal :=
    congrArg ENNReal.toReal (P191.placed_apply _ (H j) _).symm
  have sides (k b) : Tendsto (fun j => (placedArea (x j) (H j) (S08.sideDomain (L j (sel k j)) b)).toReal) atTop
      (𝓝 (sideMass S.1 k b)) :=
    P191.side_areas w (fun j => simp' j _) (hs.2 k).1 (hinf k) (hf k).1 (t1 k) b
  have hsum (k) : sideMass S.1 k true = 1 - sideMass S.1 k false := by
    have := congrArg ENNReal.toReal (P705.sides_sum (hs.2 k).1 (hinf k) (hf k).1 true)
    rwa [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this
  -- loops with nothing between them have related bits, hence all loops
  have rel : ∀ a b, ∀ᶠ j in atTop, (β j a = col a ↔ β j b = col b) := by
    refine chain hy (R := fun a b => ∀ᶠ j in atTop, (β j a = col a ↔ β j b = col b)) (fun a => Eventually.of_forall fun _ => Iff.rfl)
      (fun a b hab hbt => ?_) (fun a b d h1 h2 => (h1.and h2).mono fun j h => h.1.trans h.2)
    have hj := eventually_joined dis t1 t2 (i := a) (j := b) fun k h1 h2 h3 => by
      have : k ∈ between a b := ⟨h1, h2, h3⟩
      rw [hbt] at this; exact this
    obtain ⟨u, hu⟩ := conn_side (hs.2 a).1 (hinf a) (trace_conn (ST3.occurrenceLoop b)) (hy.2 b a hab.symm)
    obtain ⟨v, hv⟩ := conn_side (hs.2 b).1 (hinf b) (trace_conn (ST3.occurrenceLoop a)) (hy.2 a b hab)
    have hc := hcol a b hab hbt u v hu hv
    obtain ⟨p, hp⟩ := (trace_conn (ST3.occurrenceLoop a)).nonempty
    obtain ⟨q, hq⟩ := (trace_conn (ST3.occurrenceLoop b)).nonempty
    obtain ⟨p', hp', tp⟩ := points_to (t1 a) hp
    obtain ⟨q', hq', tq⟩ := points_to (t1 b) hq
    have s1 := P705.mark_side (hs.2 a).1 (hinf a) (fun j => (hη j (sel a j)).1) (t1 a) tq (hu hq)
    have s2 := P705.mark_side (hs.2 b).1 (hinf b) (fun j => (hη j (sel b j)).1) (t1 b) tp (hv hp)
    have hne : ∀ᶠ j in atTop, sel a j ≠ sel b j :=
      ((t1 a).prodMk_nhds (t1 b)).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (occ_ne hy hab)) |>.mono
        fun j h e => h (congrArg (L j) e)
    filter_upwards [hj, off a, off b, s1, s2, hne] with j h1 h2 h3 h4 h5 h6
    -- which side of one loop contains the other loop
    have side {I J : SourceLoop (x j)} (hIJ : I ≠ J) {p : ST3.Sphere} (hp : p ∈ (L j J).trace)
        (h : (OnePoint.infty : ST3.Sphere) ∉ (L j I).trace) {b u : Bool}
        (hb : H j '' blueSide (representative (x j).2.1) I = S08.sideDomain (L j I) b) (hu : p ∈ S08.sideDomain (L j I) u) :
        tr (x j) J ⊆ blueSide (representative (x j).2.1) I ↔ b = u := by
      rw [← image_subset_image_iff (H j).injective, hb, ← tra]
      constructor
      · intro hh; exact (side_unique (simp' j I) h (hh hp)).1 hu
      · rintro rfl
        obtain ⟨u', hu'⟩ := conn_side (simp' j I) h (trace_conn (L j J)) (dis j J I hIJ.symm)
        rwa [(side_unique (simp' j I) h (hu' hp)).1 hu] at hu'
    have key := facing (H j) (hη j) h6 fun K hK1 hK2 => by
      have := h1 K hK1 hK2
      unfold Cuts at this
      push Not at this
      obtain ⟨p, hp, q, hq, e⟩ := this
      rw [tra] at hp hq
      obtain ⟨p, hp, rfl⟩ := hp
      obtain ⟨q, hq, rfl⟩ := hq
      refine ⟨p, hp, q, hq, ?_⟩
      have hpK : p ∈ (tr (x j) K)ᶜ := fun h => (disjoint_traces _ hK1).le_bot ⟨h, hp⟩
      unfold Joins at e
      rw [tra, ← image_compl_eq (H j).bijective, ← (H j).image_connectedComponentIn hpK] at e
      exact (H j).injective.mem_set_image.1 e
    rw [side h6 (hq' j) h2 (hβ j a h2) h4, side h6.symm (hp' j) h3 (hβ j b h3) h5] at key
    revert key hc
    cases β j a <;> cases β j b <;> cases col a <;> cases col b <;> cases u <;> cases v <;> simp
  -- the central loop
  have hcen : ∀ᶠ j in atTop, sel i0 j = c j := by
    have hL (j) : L j (c j) = ST3.loopOf (η0 j) := P192.simple_eq_of_trace (simp' j _) ⟨_, rfl, (r j).1⟩
      ((tra j _).trans ((ST3.trace_loopOf _).trans (r j).2).symm)
    have tc : Tendsto (fun j => L j (c j)) atTop (𝓝 (ST3.occurrenceLoop i0)) := by
      simp only [hL, hi0]; exact tendsto_iff_dist_tendsto_zero.2 l
    obtain ⟨F, hFf, h1⟩ := t2 _ (half_pos (occ_pos i0))
    have h2 : ∀ k ∈ F, ∀ᶠ j in atTop, k ≠ i0 → L j (sel k j) ≠ L j (c j) := fun k _ => by
      by_cases hk : k = i0
      · exact Eventually.of_forall fun _ h => (h hk).elim
      · exact ((t1 k).prodMk_nhds tc).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (occ_ne hy hk)) |>.mono
          fun j h _ => h
    filter_upwards [h1, (eventually_all_finite hFf).2 h2, Metric.tendsto_nhds.1 tc _ (show 0 < (ST3.occurrenceLoop i0).diameter / 4 by
      linarith [occ_pos i0])] with j a b d
    obtain ⟨k, hk, e⟩ := a (c j) (by linarith [diam_near d])
    by_cases hk0 : k = i0
    · rw [← hk0]; exact e
    · exact (b k hk hk0 (by rw [e])).elim
  have hb0 : ∀ᶠ j in atTop, β j i0 = col i0 := by
    have f (b : Bool) : Tendsto (fun j => markedFillingArea (markOf (z j)) b) atTop (𝓝 (sideMass S.1 i0 b)) := by
      have := hF b
      simp only [hS] at this
      unfold sideMass
      rw [hi0]
      cases b <;> exact this
    have hb : Tendsto (fun j => P705.blueMass (z j)) atTop (𝓝 (sideMass S.1 i0 false)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (f false) (by simpa [hsum] using (f true).const_sub 1)
        (fun j => (P705.blue_between (z j)).1) fun j => (P705.blue_between (z j)).2
    have hne : sideMass S.1 i0 false ≠ sideMass S.1 i0 true := fun h =>
      (hf i0).2.2 ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
    have h1 := (hb.sub (sides i0 true)).eventually_ne (sub_ne_zero.2 hne)
    filter_upwards [h1, hcen, off i0] with j h2 h3 h4
    rw [hc0]
    by_contra hcc
    rw [Bool.not_eq_false] at hcc
    refine sub_ne_zero.1 h2 ?_
    rw [← hcc, ← hβ j i0 h4, ← area, h3]
    rfl
  have hbit (k) : ∀ᶠ j in atTop, β j k = col k := ((rel i0 k).and hb0).mono fun j h => h.1.1 h.2
  have blue (k) : Tendsto (fun j => blueArea (representative (x j).2.1) (sel k j)) atTop (𝓝 (sideMass S.1 k (col k))) :=
    (sides k (col k)).congr' (((hbit k).and (off k)).mono fun j h => by
      refine Eq.symm ((area j (sel k j)).trans ?_)
      rw [hβ j k h.2, h.1])
  have ev (k b) : even (sideMass S.1 k b) = even (sideMass S.1 k false) := by
    cases b
    · rfl
    · rw [hsum]; unfold even; rw [sub_sub_cancel, min_comm]
  have evs (k) : Tendsto (fun j => even (blueArea (representative (x j).2.1) (sel k j))) atTop (𝓝 (even (sideMass S.1 k false))) :=
    ev k (col k) ▸ (even_continuous.tendsto _).comp (blue k)
  -- the other loops are less even
  have h0 := half_pos hi.1
  obtain ⟨ρ, hρ, -, hball⟩ := P180.UniformSmallBalls_of ST3.Sphere _ _ w hat _ h0
  obtain ⟨ε, hε, hsm⟩ := P705.small_component hρ
  obtain ⟨F, hFf, hF'⟩ := t2 ε hε
  have hlt : ∀ k ∈ F, ∀ᶠ j in atTop, k ≠ i → even (blueArea (representative (x j).2.1) (sel k j)) <
      even (blueArea (representative (x j).2.1) (sel i j)) := fun k _ => by
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ h => (h hk).elim
    · exact ((evs k).eventually_lt (evs i) (hi.2 k hk)).mono fun _ h _ => h
  refine (blue i).congr' ?_
  filter_upwards [hball, hF', (eventually_all_finite hFf).2 hlt, (evs i).eventually (lt_mem_nhds (half_lt_self hi.1))] with j a b d e
  refine (mainBlue_eq (x := P704.bareOf (z j)) (I := sel i j) fun K hK => ?_).symm
  by_cases hKd : ε < (L j K).diameter
  · obtain ⟨k, hk, rfl⟩ := b K hKd
    exact d k hk fun h => hK (by rw [h])
  · refine lt_trans ?_ e
    obtain ⟨p, hp⟩ := blue_comp (hη j K)
    refine lt_of_eq_of_lt (congrArg even (area j K)) ?_
    rw [hp]
    exact even_small a (P170.trace_isClosed _).isOpen_compl.connectedComponentIn.measurableSet (hsm (L j K) (not_lt.1 hKd) p)

end CriticalFK.P1827
#print axioms CriticalFK.P1827.mainBlue_limit
