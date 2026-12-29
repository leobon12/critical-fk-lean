import CriticalFK.P2126Tape
import CriticalFK.P2126Places

/-! P2126: along charts which come close to one limit, it settles whether given new labels fit, and the answer is the same for all such sequences. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical symmDiff
namespace CriticalFK.P2126
open I01 P564 P1192 P1893 P2164
open P1302 (callers readsTarget setTape targetIndex)
open P1649 (Settles)

variable {c : FiniteChartCode} {s : ChartScales} {g : S12.Address → EntryFrame} {ε : ℝ} {bound : ℕ} {P : ℕ → ℝ}

/-- Charts which come close to the limit (s, g); S i are the labels which are drawn again. -/
structure Tends (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) (g : S12.Address → EntryFrame) (ε : ℝ) (P : ℕ → ℝ) (J : ℕ → ℕ)
    (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : ℕ → Finset (S12.Address × ℕ)) (η : ℕ → ℝ) : Prop where
  late : Tendsto J atTop atTop
  small : Tendsto η atTop (𝓝 0)
  usable : ∀ i, Usable c bound (P (J i)) (M i) (X i)
  close : ∀ i, Close c s g (η i) ε (X i) (P (J i)) (M i)
  born : ∀ i, ∀ e ∈ S i, P2126.Born (X i) e.1
  free : ∀ i, ∀ e ∈ S i, Free c e
  full : ∀ a ∈ chartCallers c, ∀ k, ((g a).pool,k+1) ∉ c.key.marks → ∀ᶠ i in atTop, ((g a).pool,k) ∈ S i
  near : Tendsto (fun i => keyScales c (P (J i)) (keyOf c (P (J i)) (M i) (X i))) atTop (𝓝 s)

/-- Labels in general position. -/
structure General (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (ρ : S12.Address × ℕ → ℝ) : Prop where
  inside : ∀ e, 0 < ρ e ∧ ρ e < 1
  ends : ∀ e, ∀ a ∈ chartCallers c, ρ e ≠ (g a).lo ∧ ρ e ≠ (g a).hi
  far : ∀ e, ∀ a ∈ chartCallers c, ρ e * width g a ∉ P2020.Sums c s
  hit : ∀ a ∈ chartCallers c, ∃ k, ((g a).pool,k+1) ∉ c.key.marks ∧ ρ ((g a).pool,k) ∈ Ioo (g a).lo (g a).hi

theorem settles_tail {p : ℕ → Prop} (n : ℕ) (h : Settles fun i => p (i+n)) : Settles p := by
  rcases h with h | h
  · refine .inl ?_
    rw [← map_add_atTop_eq_nat n]; exact h
  · refine .inr ?_
    rw [← map_add_atTop_eq_nat n]; exact h

section
variable {J : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {S : ℕ → Finset (S12.Address × ℕ)} {η : ℕ → ℝ}
  (T : Tends c bound s g ε P J M X S η) {ρ : S12.Address × ℕ → ℝ} (G : General c s g ρ)

include T in
theorem Tends.tail (n : ℕ) : Tends c bound s g ε P (fun i => J (i+n)) (fun i => M (i+n)) (fun i => X (i+n)) (fun i => S (i+n)) (fun i => η (i+n)) where
  late := T.late.comp (tendsto_add_atTop_nat n)
  small := T.small.comp (tendsto_add_atTop_nat n)
  usable _ := T.usable _
  close _ := T.close _
  born _ := T.born _
  free _ := T.free _
  full a ha k hk := (tendsto_add_atTop_nat n).eventually (T.full a ha k hk)
  near := T.near.comp (tendsto_add_atTop_nat n)

include T G in
theorem Tends.away (e : S12.Address × ℕ) : ∀ᶠ i in atTop, ∀ a ∈ chartCallers c, 2 * η i < |ρ e - (g a).lo| ∧ 2 * η i < |ρ e - (g a).hi| := by
  refine (Filter.eventually_all_finite (chart_finite c)).2 fun a ha => ?_
  have h0 : Tendsto (fun i => 2 * η i) atTop (𝓝 0) := by simpa using T.small.const_mul 2
  exact (h0.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 (G.ends e a ha).1))).and (h0.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 (G.ends e a ha).2)))

/-- The rims are of the order of the scale. -/
theorem near_rim {η : ℝ} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : Close c s g η ε x P m) {a : S12.Address} (ha : a ∈ chartCallers c) :
    ∃ l : ℝ, |l / P - (g a).size| < η ∧ |(rimLength x a : ℝ) / l - (g a).slope| < η := by
  obtain ⟨d,hd,hn⟩ := h.near a ha
  obtain ⟨-,-,h1,-,lo,n,st,-,-,-,-,-,-,-,h2⟩ := hn
  exact ⟨_,h1,by rw [rimLength_eq hd]; exact h2⟩

include T in
theorem Tends.rim {a : S12.Address} (ha : a ∈ chartCallers c) (hs : (g a).size ≠ 0) :
    Tendsto (fun i => (rimLength (X i) a : ℝ) / P (J i)) atTop (𝓝 (width g a)) := by
  choose l h1 h2 using fun i => near_rim (T.close i) ha
  have k1 : Tendsto (fun i => l i / P (J i)) atTop (𝓝 (g a).size) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact (h1 i).le) T.small)
  have k2 : Tendsto (fun i => (rimLength (X i) a : ℝ) / l i) atTop (𝓝 (g a).slope) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact (h2 i).le) T.small)
  refine (k1.mul k2).congr' ?_
  filter_upwards [k1.eventually_ne hs] with i hi
  have : l i ≠ 0 := fun h => hi (by rw [h, zero_div])
  field_simp

/-- The label number k of the pool of a is drawn again. -/
def Drawn (c : FiniteChartCode) (g : S12.Address → EntryFrame) (a : S12.Address) (k : ℕ) : Prop := ((g a).pool,k+1) ∉ c.key.marks

include T G in
/-- What a new label does settles. -/
theorem Tends.hits (hS : Started c) {a : S12.Address} (ha : a ∈ chartCallers c) {k : ℕ} (hk : Drawn c g a k) : ∀ᶠ i in atTop,
    ∀ d, mosaicCaller (X i) a = some d → targetSeed (newTape (X i) (S i) fun e => ρ e.1) d.poolKey k = ρ ((g a).pool,k) ∧
      (Hits d (ρ ((g a).pool,k)) ↔ ρ ((g a).pool,k) ∈ Ioo (g a).lo (g a).hi) := by
  filter_upwards [T.full a ha k hk, T.away G ((g a).pool,k)] with i h1 h2 d hd
  have R : Ready c (S i) (P (J i)) (M i) (X i) := ⟨⟨(T.usable i).real,hS⟩,T.free i,T.born i⟩
  exact ⟨relabel_seed R (T.close i) ha hd _ h1,(T.close i).hits ha hd ⟨(G.inside _).1.le,(G.inside _).2⟩ (h2 a ha).1 (h2 a ha).2⟩

include T G in
theorem Tends.free_or : (∀ᶠ i in atTop, ∀ e : S i, ρ e.1 ∈ freeSeeds c (X i) e.1.1 e.1.2) ∨
    ∀ᶠ i in atTop, ¬ ∀ e : S i, ρ e.1 ∈ freeSeeds c (X i) e.1.1 e.1.2 := by
  have bad : ∀ (e : S12.Address × ℕ), ∀ᶠ i in atTop, e ∈ S i → (ρ e ∈ freeSeeds c (X i) e.1 e.2 ↔ ρ e ∉ holes c s g e.1 e.2) := by
    intro e
    filter_upwards [T.away G e] with i h1 he
    obtain ⟨d,hd,hf,-⟩ := T.born i e he
    by_contra hno
    have h2 : ρ e ∈ freeSeeds c (X i) e.1 e.2 ∆ (holes c s g e.1 e.2)ᶜ := by
      rw [mem_symmDiff, mem_compl_iff]
      by_cases q : ρ e ∈ freeSeeds c (X i) e.1 e.2
      · exact .inl ⟨q,fun h => hno (iff_of_true q h)⟩
      · exact .inr ⟨not_not.1 fun h => hno (iff_of_false q h),q⟩
    obtain ⟨a,ha,h3⟩ := (T.close i).seeds (T.free i e he).1 hd hf e.2 ⟨(G.inside _).1.le,(G.inside _).2⟩ h2
    obtain ⟨h4,h5⟩ := h1 a ha.chart
    rcases h3 with h | h <;> linarith
  by_cases h : ∃ a ∈ chartCallers c, ∃ k, Drawn c g a k ∧ ρ ((g a).pool,k) ∈ holes c s g (g a).pool k
  · obtain ⟨a,ha,k,hk,hh⟩ := h
    refine .inr ?_
    filter_upwards [T.full a ha k hk, bad ((g a).pool,k)] with i h1 h2 h3
    exact (h2 h1).1 (h3 ⟨_,h1⟩) hh
  push Not at h
  refine .inl ?_
  obtain ⟨K,hK⟩ := ((chart_finite c).image (aim c s g)).bddAbove
  have h1 := (Filter.eventually_all_finite ((chart_finite c).prod (finite_Iio K))).2 fun e _ => bad e
  filter_upwards [h1] with i h1 e
  obtain ⟨⟨b,k⟩,he⟩ := e
  dsimp only
  have hb := (T.free i _ he).1
  by_cases hk : k < K
  · refine (h1 (b,k) ⟨hb,hk⟩ he).2 fun hh => ?_
    simp only [holes, mem_iUnion, mem_ofPred_eq, exists_prop] at hh
    obtain ⟨a,⟨ha,rfl,h2⟩,h3⟩ := hh
    exact h a ha.chart k (T.free i _ he).2 (by
      simp only [holes, mem_iUnion, mem_ofPred_eq, exists_prop]; exact ⟨a,⟨ha,rfl,h2⟩,h3⟩)
  · unfold freeSeeds
    cases hd : mosaicCaller (X i) b with
    | none => exact mem_univ _
    | some d =>
      rintro t - ⟨a,u,hu,d',hd',-,j,hj,hkj,-⟩
      rw [(T.close i).index ⟨u,hu⟩] at hj
      cases hj
      exact hk (hkj.trans_le (hK (mem_image_of_mem _ (Swept.chart ⟨u,hu⟩))))

theorem floor_place {N Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (hN : ∀ i, 0 ≤ N i) {w u : ℝ} (hu : 0 ≤ u) (h : Tendsto (fun i => N i / Q i) atTop (𝓝 w)) :
    Tendsto (fun i => (⌊u * N i⌋₊ : ℝ) / Q i) atTop (𝓝 (u * w)) := by
  have h1 : Tendsto (fun i => (u * N i - ⌊u * N i⌋₊) / Q i) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => 1 / Q i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hQ
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [hQ.eventually_gt_atTop 0] with i hi
      exact div_nonneg (sub_nonneg.2 (Nat.floor_le (mul_nonneg hu (hN i)))) hi.le
    · filter_upwards [hQ.eventually_gt_atTop 0] with i hi
      have := Nat.lt_floor_add_one (u * N i)
      gcongr; linarith
  have h3 := (h.const_mul u).sub h1
  rw [sub_zero] at h3
  exact h3.congr fun i => by ring

include T G in
/-- **It settles whether the new labels fit.** -/
theorem Tends.settle (hc : c.Separable) (hS : Started c) {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks} (H : P2122.Chart c x₀ P₀ m₀)
    (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) (hs : Generic c s) (hsz : ∀ a ∈ chartCallers c, (g a).size ≠ 0) :
    Settles fun i => (fun e : S i => ρ e.1) ∈ Fits c (S i) (X i) (P (J i)) (M i) := by
  rcases T.free_or G with hf | hf
  swap
  · exact .inr (hf.mono fun i h h' => h h'.1)
  obtain ⟨V,v1,v2,n0,hV⟩ := kind_near hc H bound hP ht hs
  -- some new label hits each arc
  have hall : ∀ᶠ i in atTop, ∀ a ∈ chartCallers c, ∀ d, mosaicCaller (X i) a = some d →
      ∃ k, Hits d (targetSeed (newTape (X i) (S i) fun e => ρ e.1) d.poolKey k) := by
    refine (Filter.eventually_all_finite (chart_finite c)).2 fun a ha => ?_
    obtain ⟨k,h1,h2⟩ := G.hit a ha
    filter_upwards [T.hits G hS ha h1] with i hi d hd
    obtain ⟨e1,e2⟩ := hi d hd
    exact ⟨k,by rw [e1]; exact e2.2 h2⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hf.and (hall.and ((T.late.eventually_ge_atTop n0).and (T.near.eventually (v1.mem_nhds v2)))))
  refine settles_tail n ?_
  have T' := T.tail n
  have hn' : ∀ i, _ := fun i => hn (i+n) (Nat.le_add_left n i)
  have Rd : ∀ i, Ready c (S (i+n)) (P (J (i+n))) (M (i+n)) (X (i+n)) := fun i => ⟨⟨(T'.usable i).real,hS⟩,T'.free i,T'.born i⟩
  have Rt : ∀ i, Retaped c (P (J (i+n))) (M (i+n)) (X (i+n)) (newTape (X (i+n)) (S (i+n)) fun e => ρ e.1) := fun i =>
    retaped (T'.usable i) (Rd i) (hn' i).1 (fun e => G.inside _) fun a ha => (hn' i).2.1 a (callers_chart ha)
  have R : P1986.Run c (fun i => P (J (i+n))) (fun i => M (i+n)) (fun i => X (i+n)) s :=
    ⟨hc,ht.comp T'.late,fun _ => hP _,fun i => (T'.usable i).draft,fun i j => hV _ (hn' i).2.2.1 _ (hn' j).2.2.1 _ _ _ _ (T'.usable i) (T'.usable j)
      (hn' i).2.2.2 (hn' j).2.2.2,fun i => (T'.usable i).typ,hs,T'.near⟩
  have R' := P2020.run_retaped R Rt
  have hplace : ∀ a, Loose c (setTape (X (0+n)) (newTape (X (0+n)) (S (0+n)) fun e => ρ e.1)) a →
      Placed c (fun i => P (J (i+n))) (fun i => setTape (X (i+n)) (newTape (X (i+n)) (S (i+n)) fun e => ρ e.1)) s a := by
    rintro a ⟨hac,-,hread⟩
    have ha := callers_chart hac
    have hex : ∃ k, Drawn c g a k ∧ ρ ((g a).pool,k) ∈ Ioo (g a).lo (g a).hi := G.hit a ha
    obtain ⟨h1,h2⟩ := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, ¬ (Drawn c g a k ∧ ρ ((g a).pool,k) ∈ Ioo (g a).lo (g a).hi) := fun k hk => Nat.find_min hex hk
    generalize Nat.find hex = K at h1 h2 hmin
    refine ⟨fun i => ⌊ρ ((g a).pool,K) * rimLength (X (i+n)) a⌋₊,ρ ((g a).pool,K) * width g a,
      floor_place (ht.comp T'.late) (fun _ => Nat.cast_nonneg _) (G.inside _).1.le (T'.rim ha (hsz a ha)),G.far _ a ha,?_⟩
    have low : ∀ᶠ i in atTop, ∀ k ∈ Iio K, ∀ d, mosaicCaller (X (i+n)) a = some d →
        ¬ Hits d (targetSeed (newTape (X (i+n)) (S (i+n)) fun e => ρ e.1) d.poolKey k) := by
      refine (Filter.eventually_all_finite (finite_Iio K)).2 fun k hk => ?_
      by_cases hd : Drawn c g a k
      · filter_upwards [T'.hits G hS ha hd] with i hi d hd'
        obtain ⟨e1,e2⟩ := hi d hd'
        rw [e1]
        exact fun h => hmin k hk ⟨hd,e2.1 h⟩
      · refine .of_forall fun i d hd' => ?_
        have hm : ((g a).pool,k+1) ∈ c.key.marks := not_not.1 hd
        rw [relabel_marked (Rd i) (T'.close i) ha hd' _ hm]
        exact (T'.close i).marked_off (T'.usable i).draft hac hread hd' hm
    filter_upwards [low, T'.hits G hS ha h1] with i l1 l2 d hd
    have hd' : mosaicCaller (X (i+n)) a = some d := ((Rt i).caller a hac).symm.trans hd
    obtain ⟨e1,e2⟩ := l2 d hd'
    have hK : targetIndex (setTape (X (i+n)) (newTape (X (i+n)) (S (i+n)) fun e => ρ e.1)).2.1 d = some K := by
      refine first_index (y := (setTape (X (i+n)) (newTape (X (i+n)) (S (i+n)) fun e => ρ e.1)).2.1) ?_ fun k hk => l1 k hk d hd'
      have := e2.2 h2
      rw [← e1] at this
      exact this
    obtain ⟨t,t1,t2⟩ := P1595.target_eq _ hK
    refine ⟨t,t2,?_⟩
    have hl := (T'.close i).long a ha
    rw [rimLength_eq hd'] at hl
    obtain ⟨q1,q2,-⟩ := seed_place hd' hl.1 (u := ρ ((g a).pool,K)) ⟨(G.inside _).1.le,(G.inside _).2⟩
    have t3 : seedSlot d (targetSeed (newTape (X (i+n)) (S (i+n)) fun e => ρ e.1) d.poolKey K) = some t := t1
    rw [e1] at t3
    rw [rimLength_eq hd']
    exact (List.getElem?_eq_getElem q1).trans (q2.symm.trans t3)
  obtain ⟨t,h⟩ := code_placed R' hplace
  by_cases hct : t = c
  · exact .inl (h.mono fun i h => ⟨(hn' i).1,h.trans hct⟩)
  · exact .inr (h.mono fun i h h' => hct (h.symm.trans h'.2))
end

end CriticalFK.P2126
#print axioms CriticalFK.P2126.Tends.settle
