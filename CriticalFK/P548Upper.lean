import CriticalFK.P548Lower

/-! P548: the upper comparison follows from the profiles of the tests with a fine chain of small balls. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- Drawn edges become short, uniformly over the sphere. -/
def FineWalks (s : Stages) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w : WalkCode, w.Valid (s j).2 → ∀ a < w.steps.length,
    ∀ t ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
    ∀ t' ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
      dist (walkPoint (s j).2 w t) (walkPoint (s j).2 w t') ≤ ε

/-- N+1 visits in u; between the visits i and i+1 the path stays in the region i. -/
def chainTest (N : ℕ) (u : RegionCode) (tc : ℕ → RegionCode) : TestCode :=
  (List.replicate (N + 1) u, u, (List.range N).map fun i => (i, i + 1, tc i))

theorem accepts_chainTest (N : ℕ) (u : RegionCode) (tc : ℕ → RegionCode) (k : ℕ) (p : ℝ → ST1.Sphere) :
    (bufferedTest (chainTest N u tc) k).Accepts p ↔ ∃ v : ℕ → ℝ, (∀ i j, i < j → j ≤ N → v i < v j) ∧
      (∀ i ≤ N, v i ∈ Icc (0 : ℝ) 1) ∧ p '' Icc 0 1 ⊆ region u (1 / ((k : ℝ) + 1)) ∧
      ∀ i < N, p '' Icc (v i) (v (i + 1)) ⊆ region (tc i) (1 / ((k : ℝ) + 1)) := by
  have hl : (chainTest N u tc).1.length = N + 1 := by simp [chainTest]
  constructor
  · rintro ⟨v, hv, hp, hc, hs⟩
    have hP : (bufferedTest (chainTest N u tc) k).ports = N + 1 := hl
    let v' : ℕ → ℝ := fun i => if h : i < N + 1 then v ⟨i, hP ▸ h⟩ else 0
    have e : ∀ i (h : i < N + 1), v' i = v ⟨i, hP ▸ h⟩ := fun i h => dite_eq_left h
    refine ⟨v', fun i j hij hj => ?_, fun i hi => ?_, hc, fun i hi => ?_⟩
    · rw [e i (by omega), e j (by omega)]; exact hv hij
    · rw [e i (by omega)]; exact (hp _).1
    · rw [e i (by omega), e (i + 1) (by omega)]
      refine (hs (⟨i, hP ▸ (by omega)⟩, ⟨i + 1, hP ▸ (by omega)⟩, region (tc i) (1 / ((k : ℝ) + 1))) ?_).2
      refine List.mem_filterMap.2 ⟨(i, i + 1, tc i), List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, ?_⟩
      have : i < (chainTest N u tc).1.length ∧ i + 1 < (chainTest N u tc).1.length := by omega
      exact dite_eq_left this
  · rintro ⟨v, hv, h01, hc, hs⟩
    refine ⟨fun i => v i, fun i j hij => hv i j hij (by have := j.2; change (j : ℕ) < (chainTest N u tc).1.length at this; omega),
      fun i => ?_, hc, fun q hq => ?_⟩
    · have hi : (i : ℕ) ≤ N := by have := i.2; change (i : ℕ) < (chainTest N u tc).1.length at this; omega
      refine ⟨h01 i hi, ?_⟩
      have : (chainTest N u tc).1[(i : ℕ)]'i.2 = u := by simp [chainTest]
      change p (v i) ∈ region ((chainTest N u tc).1[(i : ℕ)]'i.2) _
      rw [this]
      exact hc ⟨_, h01 i hi, rfl⟩
    · obtain ⟨t, ht, hte⟩ := List.mem_filterMap.1 hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      split_ifs at hte with hlt
      obtain rfl := Option.some.inj hte
      exact ⟨Nat.le_succ i, hs i (List.mem_range.1 hi)⟩

theorem available_of_range {q : WalkChart} {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, walkPoint x w t ∈ range fun z : q.1 => (pt (z : ℂ) : ST1.Sphere)) : walkAvailable x w q := by
  refine ⟨hw, (P502.draws_iff x w q).2 ⟨(P589.walkPoint_continuous x w hw).comp continuous_subtype_val, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  exact h t t.2

/-- A walk which visits a chain of small regions is cut at two vertices to a walk which goes through the chain. -/
theorem cut_chain {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hm : ∀ a < w.steps.length, ∀ t ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
      ∀ t' ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
      dist (walkPoint x w t) (walkPoint x w t') ≤ σ)
    {v : ℕ → ℝ} (hv : ∀ i j, i < j → j ≤ N → v i < v j) (h01 : ∀ i ≤ N, v i ∈ Icc (0 : ℝ) 1) {p₀ : ℝ → ST1.Sphere}
    (hs : ∀ i < N, ∀ t ∈ Icc (v i) (v (i + 1)), dist (walkPoint x w t) (p₀ ((i : ℝ) / N)) < 2 * σ) :
    ∃ a b, a ≤ b ∧ b ≤ w.steps.length ∧ ∃ s, Chain p₀ (walkPoint x (w.part a b)) N (4 * σ) s := by
  set L := w.steps.length with hL
  have hv0 := h01 0 (Nat.zero_le N)
  have hvN := h01 N le_rfl
  have h0N := hv 0 N hN le_rfl
  have hvm : ∀ i j, i ≤ j → j ≤ N → v i ≤ v j := fun i j hij hj => by
    rcases hij.lt_or_eq with h | h
    · exact (hv i j h hj).le
    · rw [h]
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · -- a constant walk
    have hc : ∀ t t', walkPoint x w t = walkPoint x w t' := fun t t' => by
      rw [P502.walkPoint_eq, P502.walkPoint_eq, P896.liftWalk_empty _ w hL0, P896.liftWalk_empty _ w hL0]
    refine ⟨0, 0, le_rfl, Nat.zero_le _, fun i => if i = 0 then 0 else 1, fun a b hab => ?_, by simp, by simp [hN.ne'],
      fun i hi u hu => ?_⟩
    · dsimp only
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · have hu' : u ∈ Icc (0 : ℝ) 1 := by
        refine ⟨le_trans ?_ hu.1, hu.2.trans ?_⟩ <;> (dsimp only; split_ifs <;> norm_num)
      rw [P896.walkPoint_part hw le_rfl (Nat.zero_le _) ⟨u, hu'⟩, hc _ (v i)]
      exact (hs i hi (v i) ⟨le_rfl, hvm _ _ (Nat.le_succ i) hi⟩).trans (by linarith)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  let a := ⌊v 0 * L⌋₊
  let b := ⌈v N * L⌉₊
  have ha1 : (a : ℝ) ≤ v 0 * L := Nat.floor_le (mul_nonneg hv0.1 hL'.le)
  have ha2 : v 0 * L < a + 1 := Nat.lt_floor_add_one _
  have hb1 : v N * L ≤ b := Nat.le_ceil _
  have hvL : v 0 * L < v N * L := mul_lt_mul_of_pos_right h0N hL'
  have hbL : b ≤ L := Nat.ceil_le.2 (by nlinarith [hvN.2])
  have hab' : (a : ℝ) < b := ha1.trans_lt (hvL.trans_le hb1)
  have hab : a < b := by exact_mod_cast hab'
  have hb2 : (b : ℝ) - 1 < v N * L := by
    have := Nat.ceil_lt_add_one (mul_nonneg hvN.1 hL'.le)
    change (b : ℝ) < _ at this
    linarith
  have hd : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 hab'
  let f : ℕ → ℝ := fun i => (v i * L - a) / ((b : ℝ) - a)
  have hf : ∀ i j, i ≤ j → j ≤ N → f i ≤ f j := fun i j hij hj => by
    have := hvm i j hij hj
    simp only [f]; gcongr
  have hf0 : 0 ≤ f 0 := div_nonneg (sub_nonneg.2 ha1) hd.le
  have hf1 : f N ≤ 1 := (div_le_one hd).2 (by linarith)
  let s : ℕ → ℝ := fun i => if i = 0 then 0 else if N ≤ i then 1 else f i
  have hsI : ∀ i, s i ∈ Icc (0 : ℝ) 1 := fun i => by
    simp only [s]
    split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hf0.trans (hf 0 i (Nat.zero_le i) (by omega)), (hf i N (by omega) le_rfl).trans hf1⟩
  refine ⟨a, b, hab.le, hbL, s, fun i j hij => ?_, by simp [s], by simp [s, hN.ne'], fun i hi u hu => ?_⟩
  · by_cases h1 : i = 0
    · have : s i = 0 := by simp [s, h1]
      rw [this]; exact (hsI j).1
    by_cases h2 : N ≤ j
    · have : s j = 1 := by simp only [s]; rw [ite_eq_right (by omega), ite_eq_left h2]
      rw [this]; exact (hsI i).2
    simp only [s]
    rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]
    exact hf i j hij (by omega)
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(hsI i).1.trans hu.1, hu.2.trans (hsI _).2⟩
  rw [P896.walkPoint_part hw hab.le hbL ⟨u, hu'⟩, P896.cutTime_coe w hab.le hbL]
  change dist (walkPoint x w (((a : ℝ) + u * ((b : ℝ) - a)) / L)) _ < _
  set τ : ℝ := ((a : ℝ) + u * ((b : ℝ) - a)) / L with hτ
  have hτL : τ * L = a + u * ((b : ℝ) - a) := by rw [hτ, div_mul_cancel₀ _ hL'.ne']
  have t1 : (a : ℝ) ≤ τ * L := by rw [hτL]; nlinarith [hu'.1]
  have t2 : τ * L ≤ b := by rw [hτL]; nlinarith [hu'.2]
  have ff : ∀ j, f j * ((b : ℝ) - a) = v j * L - a := fun j => div_mul_cancel₀ _ hd.ne'
  have hin : ∀ t, dist (walkPoint x w t) (p₀ ((i : ℝ) / N)) < 2 * σ → dist (walkPoint x w τ) (walkPoint x w t) ≤ σ →
      dist (walkPoint x w τ) (p₀ ((i : ℝ) / N)) < 4 * σ := fun t h1 h2 => by
    linarith [dist_triangle (walkPoint x w τ) (walkPoint x w t) (p₀ ((i : ℝ) / N))]
  have hvi := hvm i (i + 1) (Nat.le_succ i) hi
  rcases lt_or_ge τ (v i) with h1 | h1
  · -- only on the first edge
    have hi0 : i = 0 := by
      by_contra hne
      have h2 : s i = f i := by simp only [s]; rw [ite_eq_right hne, ite_eq_right (by omega)]
      have h3 := mul_le_mul_of_nonneg_right (h2 ▸ hu.1) hd.le
      rw [ff] at h3
      have : v i * L ≤ τ * L := by linarith
      exact absurd (le_of_mul_le_mul_right this hL') (not_le.2 h1)
    subst hi0
    refine hin (v 0) (hs 0 hi _ ⟨le_rfl, hvi⟩) (hm a (hab.trans_le hbL) _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩)
    · rw [div_le_iff₀ hL']; exact t1
    · rw [le_div_iff₀ hL']; nlinarith
    · rw [div_le_iff₀ hL']; exact ha1
    · rw [le_div_iff₀ hL']; exact ha2.le
  rcases le_or_gt τ (v (i + 1)) with h2 | h2
  · exact (hs i hi τ ⟨h1, h2⟩).trans (by linarith)
  · -- only on the last edge
    have hiN : i + 1 = N := by
      by_contra hne
      have h3 : s (i + 1) = f (i + 1) := by simp only [s]; rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (by omega)]
      have h4 := mul_le_mul_of_nonneg_right (h3 ▸ hu.2) hd.le
      rw [ff] at h4
      have : τ * L ≤ v (i + 1) * L := by linarith
      exact absurd (le_of_mul_le_mul_right this hL') (not_le.2 h2)
    rw [hiN] at h2 hvi
    have hb0 : 1 ≤ b := by omega
    have hbc : ((b - 1 : ℕ) : ℝ) = b - 1 := by push_cast [Nat.cast_sub hb0]; ring
    refine hin (v N) (hs i hi _ ⟨hvi, by rw [hiN]⟩) (hm (b - 1) (by omega) _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩)
    · rw [div_le_iff₀ hL', hbc]; nlinarith
    · rw [le_div_iff₀ hL', hbc]; linarith
    · rw [div_le_iff₀ hL', hbc]; exact hb2.le
    · rw [le_div_iff₀ hL', hbc]; linarith

/-- From the profiles to the comparison, upper half. -/
theorem upperAt_of_read {s : Stages} {T : ℕ → ℝ} (hT : ∀ j, 0 < T j) (hs : FineWalks s) {q : WalkChart}
    {d : P02.Distance q.1} {C : ℝ≥0} (h : UpperRead q.1 d C (prof s T)) : S17.UpperAt (det s T q) d C () := by
  intro γ hn hf p hp ε hε
  have he := ptO_openEmbedding q.1
  have hc := onSphere_continuous γ
  obtain ⟨t, ht, ht0, ht1, hport, htube⟩ := P368.follows_of_strictly hp
  let ι := Fin p.segments ⊕ Fin (p.segments + 1)
  let A : ι → ℝ := Sum.elim (fun i => t i.castSucc) (fun i => t i)
  let B : ι → ℝ := Sum.elim (fun i => t i.succ) (fun i => t i)
  let U : ι → Set ST1.Sphere := Sum.elim (fun i => (fun z : q.1 => pt (z : ℂ)) '' p.tube i)
    (fun i => (fun z : q.1 => pt (z : ℂ)) '' p.port i)
  have hABI : ∀ i, 0 ≤ A i ∧ A i ≤ B i ∧ B i ≤ 1 := by
    rintro (i | i)
    · exact ⟨(t _).2.1, Subtype.coe_le_coe.2 (ht (Fin.castSucc_lt_succ).le), (t _).2.2⟩
    · exact ⟨(t _).2.1, le_rfl, (t _).2.2⟩
  have hU : ∀ i, IsOpen (U i) := by
    rintro (i | i)
    · exact he.isOpenMap _ (hp.1.2 i)
    · exact he.isOpenMap _ (hp.1.1 i)
  have hin : ∀ i, onSphere γ '' Icc (A i) (B i) ⊆ U i := by
    rintro (i | i) _ ⟨u, hu, rfl⟩
    · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(t _).2.1.trans hu.1, hu.2.trans (t _).2.2⟩
      exact ⟨γ ⟨u, hu'⟩, htube i ⟨u, hu'⟩ ⟨hu.1, hu.2⟩, (onSphere_of_mem γ ⟨u, hu'⟩).symm⟩
    · obtain rfl : u = t i := le_antisymm hu.2 hu.1
      exact ⟨γ (t i), hport i, (onSphere_of_mem γ (t i)).symm⟩
  obtain ⟨ρ, hρ, hρ0⟩ := ((exists_chain hc hABI hU hin).and self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ0
  set σ := ρ / 4 with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨N, hN, hfine⟩ := exists_fine hc hσ0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfrac : ∀ i : ℕ, i ≤ N → (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hi)⟩
  -- the test
  obtain ⟨u, k₀, hu, hu'⟩ := P571.exists_code (isCompact_Icc.image hc (s := Icc (0 : ℝ) 1)) he.isOpen_range (by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨_, rfl⟩)
  have hball : ∀ i : ℕ, ∃ (c : RegionCode) (k₀ : ℕ), i < N → onSphere γ '' Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ⊆
      region c 0 ∧ ∀ k : ℕ, k₀ ≤ k → region c (1 / ((k : ℝ) + 1)) ⊆ Metric.ball (onSphere γ ((i : ℝ) / N)) (2 * σ) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨c, k, h1, h2⟩ := P571.exists_code (isCompact_Icc.image hc)
        (Metric.isOpen_ball (x := onSphere γ ((i : ℝ) / N)) (ε := 2 * σ)) (C := onSphere γ '' Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)) (by
          rintro _ ⟨r, hr, rfl⟩
          refine (hfine r ⟨(hfrac i hi.le).1.trans hr.1, hr.2.trans (hfrac (i + 1) hi).2⟩ _ (hfrac i hi.le) ?_).trans
            (by linarith)
          rw [abs_of_nonneg (sub_nonneg.2 hr.1)]
          have := hr.2
          push_cast at this
          rw [add_div] at this
          linarith)
      exact ⟨c, k, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], 0, fun h => (hi h).elim⟩
  choose tc kc htc using hball
  let n : ℕ := Encodable.encode (α := TestCode) (chainTest N u tc)
  have hcode : testCode n = chainTest N u tc := by simp [testCode, n]
  have hplain : Plain n := fun t ht => by
    rw [hcode] at ht ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    have := List.mem_range.1 hi
    simp only [chainTest, List.length_replicate]
    omega
  have hinside : Inside q.1 n := by
    refine ⟨k₀ + 1, ?_⟩
    change closure (region (testCode n).2.1 _) ⊆ _
    rw [hcode]
    refine (region_closure (slack_succ k₀)).trans ((hu' k₀ le_rfl).trans ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  have hacc : ∀ k, (tests n k).Accepts (onSphere γ) := fun k => by
    change (bufferedTest (testCode n) k).Accepts _
    have s0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    rw [hcode, accepts_chainTest]
    refine ⟨fun i => (i : ℝ) / N, fun i j hij _ => ?_, hfrac, hu.trans (P571.region_mono u s0), fun i hi =>
      (htc i hi).1.trans (P571.region_mono _ s0)⟩
    exact (div_lt_div_iff_of_pos_right hN').2 (by exact_mod_cast hij)
  let k := max k₀ ((Finset.range N).sup kc)
  have h1 : limsup (fun j => (stageArray s T).value j n k) atTop < C * P02.curveLength d γ + ε :=
    ((le_iSup (fun k => limsup (fun j => (stageArray s T).value j n k) atTop) k).trans (h n hinside hplain γ hn hf hacc)).trans_lt
      (ENNReal.lt_add_right (ENNReal.mul_lt_top ENNReal.coe_lt_top hf).ne (by exact_mod_cast hε.ne'))
  filter_upwards [eventually_lt_of_limsup_lt h1, hs σ hσ0] with j hj hmesh
  obtain ⟨⟨w, hw⟩, hwc⟩ := iInf_lt_iff.1 hj
  have hw := mem_array.1 hw
  have hwA : (bufferedTest (testCode n) k).Accepts (walkPoint (s j).2 w) := hw.2.1
  rw [hcode, accepts_chainTest] at hwA
  obtain ⟨v, hv, h01, hconf, hv2⟩ := hwA
  have hav : walkAvailable (s j).2 w q := available_of_range hw.1 fun t ht =>
    hu' k (le_max_left _ _) (hconf ⟨t, ht, rfl⟩)
  obtain ⟨a, b, hab, hb, r, hr⟩ := cut_chain hw.1 hN hσ0 (hmesh w hw.1) hv h01 (p₀ := onSphere γ) fun i hi t ht =>
    (htc i hi).2 k ((Finset.le_sup (Finset.mem_range.2 hi)).trans (le_max_right _ _)) (hv2 i hi ⟨t, ht, rfl⟩)
  rw [show 4 * σ = ρ by rw [hσ]; ring] at hr
  have hav' := P896.part_available hav hab hb
  have hch := hρ N hN (fun x hx y hy hxy => (hfine x hx y hy hxy).trans (by rw [hσ]; linarith)) _ r hr
  refine ⟨w.part a b, hav', ?_, ?_⟩
  · refine ⟨fun i => ⟨clockOf r N (t i), clockOf_mem hr (t i).2⟩, fun i i' hi => Subtype.coe_le_coe.1
      (clockOf_mono hr.1 N (Subtype.coe_le_coe.2 (ht hi))), Subtype.ext ?_, Subtype.ext ?_, fun i => ?_, fun i u hu => ?_⟩
    · change clockOf r N (t 0) = 0
      rw [ht0]; exact clockOf_zero hr.2.1 N
    · change clockOf r N (t _) = 1
      rw [ht1]; exact clockOf_one hr.2.2.1
    · obtain ⟨z, hz, hz'⟩ := hch (.inr i) ⟨clockOf r N (t i), ⟨le_rfl, le_rfl⟩, rfl⟩
      rw [walk_eq hav' (clockOf_mem hr (t i).2)] at hz'
      exact he.injective hz' ▸ hz
    · obtain ⟨z, hz, hz'⟩ := hch (.inl i) ⟨(u : ℝ), ⟨hu.1, hu.2⟩, rfl⟩
      rw [walk_eq hav' u.2] at hz'
      exact he.injective hz' ▸ hz
  · refine le_trans ?_ hwc.le
    change ENNReal.ofReal (((w.part a b).steps.length : ℝ) / T j) ≤ ENNReal.ofReal ((w.steps.length : ℝ) / T j)
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (hT j).le)
    rw [P896.part_length w hb]
    exact_mod_cast (Nat.sub_le b a).trans hb

end CriticalFK.P548
