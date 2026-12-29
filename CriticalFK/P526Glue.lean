import CriticalFK.P526Words

/-! P526, Gap3: from walks away from the three marks to all vertex pairs, at one sample point. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- A walk of `N` original edges, named by darts at its vertices. -/
def IsWalk {n : ℕ} (s : S19.FiniteSample n) (P : ℕ → S19.FiniteDart n) (N : ℕ) : Prop :=
  ∀ i < N, S19.origin s (ST1.edgeFlip _ (P i)) = S19.origin s (P (i+1))

/-- A walk of `N` edges joins vertices at graph distance at most `N`. -/
theorem IsWalk.distance {n : ℕ} {s : S19.FiniteSample n} {P : ℕ → S19.FiniteDart n} {N : ℕ}
    (h : IsWalk s P N) : S19.primalDistance s (P 0) (P N) ≤ N := by
  have key : ∀ i ≤ N, S19.primalDistance s (P 0) (P i) ≤ i := by
    intro i
    induction i with
    | zero => intro _; rw [primalDistance_self]; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h3 := primal_triangle s (P 0) (P i) (P (i+1))
      have h4 := flip_le s (P i)
      rw [primal_congr s rfl (h i (by omega))] at h4
      push_cast
      linarith
  exact key _ le_rfl

/-- A graph geodesic is a walk. -/
theorem exists_walk {n : ℕ} (s : S19.FiniteSample n) (u v : S19.FiniteDart n) :
    ∃ (N : ℕ) (P : ℕ → S19.FiniteDart n), IsWalk s P N ∧ S19.origin s (P 0) = S19.origin s u ∧
      S19.origin s (P N) = S19.origin s v ∧ (N : ℝ) = S19.primalDistance s u v := by
  obtain ⟨p, hp⟩ := (P266.primal_connected (ST1.representative s.1).1).exists_walk_length_eq_dist
    (S19.origin s u) (S19.origin s v)
  have key : ∀ (U W : ST1.Vertex (ST1.representative s.1).1.val)
      (p : (ST1.primalGraph (ST1.representative s.1).1.val).Walk U W) (u v : S19.FiniteDart n),
      S19.origin s u = U → S19.origin s v = W → ∃ P : ℕ → S19.FiniteDart n,
        IsWalk s P p.length ∧ S19.origin s (P 0) = U ∧ S19.origin s (P p.length) = W := by
    intro U W p
    induction p with
    | nil => exact fun u v h1 h2 => ⟨fun _ => u, fun i hi => absurd hi (Nat.not_lt_zero _), h1, h1⟩
    | @cons U U' W h p ih =>
      intro u v h1 h2
      obtain ⟨d, hd, hd'⟩ : ∃ d : S19.FiniteDart n, S19.origin s d = U ∧
          S19.origin s (ST1.edgeFlip _ d) = U' := by
        rcases h.2 with ⟨d, h, h'⟩ | ⟨d, h, h'⟩
        · exact ⟨d, h, h'⟩
        · refine ⟨ST1.edgeFlip _ d, h', ?_⟩
          rw [P368.flip_flip]; exact h
      obtain ⟨P, hP, h3, h4⟩ := ih _ v hd' h2
      refine ⟨fun i => Nat.casesOn i d P, ?_, hd, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hd'.trans h3.symm
        | succ i => exact hP i (by rw [SimpleGraph.Walk.length_cons] at hi; omega)
      · rw [SimpleGraph.Walk.length_cons]; exact h4
  obtain ⟨P, h1, h2, h3⟩ := key _ _ p u v rfl rfl
  exact ⟨p.length, P, h1, h2, h3, by rw [hp]; rfl⟩

/-- Adjacent vertices are close. -/
theorem FlagFine.step {x : SpatialData Ω} {ω : Ω} (h : FlagFine x ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ a b : S19.FiniteDart (x.index j),
      S19.origin (samp x ω j) (ST1.edgeFlip _ a) = S19.origin (samp x ω j) b →
      dist (loc x ω j a) (loc x ω j b) < ε := by
  filter_upwards [h (ε/2) (by linarith)] with j hj a b hab
  have e1 : loc x ω j b = S19.location (samp x ω j) (ST1.edgeFlip _ a) :=
    (location_congr (samp x ω j) hab).symm
  have e2 : loc x ω j a = S19.location (samp x ω j) a := rfl
  rw [e1, e2, ← halfEdge_zero, ← halfEdge_zero]
  have h1 := hj (a, false) (P368.halfPoint 0) (P368.halfPoint 1)
  have h2 := hj (ST1.edgeFlip _ a, false) (P368.halfPoint 1) (P368.halfPoint 0)
  rw [← halfEdge_eq, ← halfEdge_eq] at h1 h2
  rw [← halfEdge_one] at h2
  have := dist_triangle (S19.halfEdgePoint (samp x ω j) a 0) (S19.halfEdgePoint (samp x ω j) a 1)
    (S19.halfEdgePoint (samp x ω j) (ST1.edgeFlip _ a) 0)
  linarith

/-- The lower comparison for walks which may approach only the marks in `S`. -/
def LowerOn (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ≥0) (ω : Ω) (S : Finset (Fin 3)) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ r : ℕ → ℕ, StrictMono r → ∀ N : ℕ → ℕ,
    ∀ P : (k : ℕ) → ℕ → S19.FiniteDart (x.index (r k)),
    (∀ k, IsWalk (samp x ω (r k)) (P k) (N k)) →
    (∀ k, ∀ i ≤ N k, ∀ e ∉ S, ρ ≤ dist (loc x ω (r k) (P k i)) (ST2.standardMarks e)) →
    ∀ p q : ST1.Sphere, Tendsto (fun k => loc x ω (r k) (P k 0)) atTop (𝓝 p) →
      Tendsto (fun k => loc x ω (r k) (P k (N k))) atTop (𝓝 q) →
      ∀ B : ℝ, (∀ k, (N k : ℝ) / b (x.index (r k)) ≤ B) → (c : ℝ) * refd x D ω (p,q) ≤ B

variable {x : SpatialData Ω} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω} {S : Finset (Fin 3)}

/-- One end of the walk may be bad: cut off its last edge (`side = false`) or its first one. -/
theorem piece (hd : IsDist (refd x D ω)) (hf : FlagFine x ω) (hl : LowerOn x D c ω S)
    (side : Bool) {ρ : ℝ} (hρ : 0 < ρ) {r : ℕ → ℕ} (hr : StrictMono r) {N : ℕ → ℕ}
    {P : (k : ℕ) → ℕ → S19.FiniteDart (x.index (r k))}
    (hP : ∀ k, IsWalk (samp x ω (r k)) (P k) (N k))
    (haway : ∀ k, ∀ i ≤ N k, (if side then 0 < i else i < N k) → ∀ e ∉ S,
      ρ ≤ dist (loc x ω (r k) (P k i)) (ST2.standardMarks e))
    {p q : ST1.Sphere} (hp : Tendsto (fun k => loc x ω (r k) (P k 0)) atTop (𝓝 p))
    (hq : Tendsto (fun k => loc x ω (r k) (P k (N k))) atTop (𝓝 q)) {a : ℝ}
    (ha : Tendsto (fun k => (N k : ℝ) / b (x.index (r k))) atTop (𝓝 a)) :
    (c : ℝ) * refd x D ω (p,q) ≤ a := by
  have ha0 : 0 ≤ a := ge_of_tendsto' ha fun k => div_nonneg (Nat.cast_nonneg _) (b_pos _).le
  by_cases hfr : ∃ᶠ k in atTop, N k = 0
  · obtain ⟨φ, hφ, h0⟩ := extraction_of_frequently_atTop hfr
    have h1 : p = q := by
      refine tendsto_nhds_unique (hp.comp hφ.tendsto_atTop) ?_
      refine (hq.comp hφ.tendsto_atTop).congr fun k => ?_
      simp only [Function.comp_apply, h0 k]
    rw [h1, hd.1, mul_zero]; exact ha0
  · rw [not_frequently] at hfr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hfr.and (ha.eventually_le_const
      (show a < a + ε by linarith)))
    have hM1 : ∀ k, 0 < N (k+M) := fun k => Nat.pos_of_ne_zero (hM (k+M) (Nat.le_add_left _ _)).1
    have hr' : StrictMono fun k => r (k+M) := fun i j h => hr (by omega)
    have hp' := hp.comp (tendsto_add_atTop_nat M)
    have hq' := hq.comp (tendsto_add_atTop_nat M)
    have hcost : ∀ k, ((N (k+M) - 1 : ℕ) : ℝ) / b (x.index (r (k+M))) ≤ a + ε := fun k => by
      refine le_trans ?_ (hM (k+M) (Nat.le_add_left _ _)).2
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (b_pos _).le
    have hclose : ∀ i j : ℕ → ℕ, (∀ k, j k = i k + 1) → (∀ k, i k < N (k+M)) →
        Tendsto (fun k => dist (loc x ω (r (k+M)) (P (k+M) (i k))) (loc x ω (r (k+M)) (P (k+M) (j k))))
          atTop (𝓝 0) := by
      intro i j hij hi
      rw [Metric.tendsto_nhds]
      intro e he
      filter_upwards [hr'.tendsto_atTop.eventually (hf.step he)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hij k]
      exact hk _ _ (hP (k+M) (i k) (hi k))
    cases side with
    | false =>
      refine hl ρ hρ (fun k => r (k+M)) hr' (fun k => N (k+M) - 1) (fun k => P (k+M))
        (fun k i hi => hP (k+M) i (by omega))
        (fun k i hi e he => haway (k+M) i (by omega) (by simp; have := hM1 k; omega) e he) p q hp' ?_ _ hcost
      refine tendsto_of_tendsto_of_dist hq' ?_
      refine (hclose (fun k => N (k+M) - 1) (fun k => N (k+M)) (fun k => by have := hM1 k; omega)
        (fun k => by have := hM1 k; omega)).congr fun k => ?_
      rw [dist_comm]; rfl
    | true =>
      refine hl ρ hρ (fun k => r (k+M)) hr' (fun k => N (k+M) - 1) (fun k i => P (k+M) (i+1))
        (fun k i hi => hP (k+M) (i+1) (by omega))
        (fun k i hi e he => haway (k+M) (i+1) (by have := hM1 k; omega) (by simp) e he) p q ?_ ?_ _ hcost
      · refine tendsto_of_tendsto_of_dist hp' ?_
        exact hclose (fun _ => 0) (fun _ => 1) (fun _ => rfl) hM1
      · refine hq'.congr fun k => ?_
        simp only [Function.comp_apply]
        rw [Nat.sub_add_cancel (hM1 k)]

theorem lowerOn_insert (hd : IsDist (refd x D ω)) (hf : FlagFine x ω) (hl : LowerOn x D c ω S)
    (e₀ : Fin 3) : LowerOn x D c ω (insert e₀ S) := by
  intro ρ hρ r hr N P hP haway p q hp hq B hB
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let E := ST2.standardMarks e₀
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ p' q' : ST1.Sphere, dist p' E ≤ δ → dist q' E ≤ δ →
      (c:ℝ) * refd x D ω (p',q') ≤ ε := by
    have hc : ContinuousAt (fun z : ST1.Sphere × ST1.Sphere => (c:ℝ) * refd x D ω z) (E,E) := by
      fun_prop
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ/2, by linarith, fun p' q' h1 h2 => ?_⟩
    have h3 := h (show dist (p',q') (E,E) < δ by
      rw [Prod.dist_eq]; exact max_lt (by linarith) (by linarith))
    rw [hd.1, mul_zero, Real.dist_eq, sub_zero] at h3
    exact (abs_lt.mp h3).2.le
  let ρ' := min ρ δ
  have hρ' : 0 < ρ' := lt_min hρ hδ
  let Near : (k i : ℕ) → Prop := fun k i => i ≤ N k ∧ dist (loc x ω (r k) (P k i)) E < δ
  have hfar : ∀ k i, i ≤ N k → ¬ Near k i → ∀ e ∉ S,
      ρ' ≤ dist (loc x ω (r k) (P k i)) (ST2.standardMarks e) := by
    intro k i hi hn e he
    by_cases h : e = e₀
    · subst h
      exact (min_le_right _ _).trans (not_lt.mp fun hlt => hn ⟨hi, hlt⟩)
    · exact (min_le_left _ _).trans (haway k i hi e (by simp [h, he]))
  by_cases hfr : ∃ᶠ k in atTop, ∀ i, ¬ Near k i
  · obtain ⟨φ, hφ, h0⟩ := extraction_of_frequently_atTop hfr
    have := hl ρ' hρ' (r ∘ φ) (hr.comp hφ) (N ∘ φ) (fun k => P (φ k)) (fun k => hP (φ k))
      (fun k i hi => hfar (φ k) i hi (h0 k i)) p q (hp.comp hφ.tendsto_atTop)
      (hq.comp hφ.tendsto_atTop) B (fun k => hB (φ k))
    linarith
  rw [not_frequently] at hfr
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfr
  have hex : ∀ k, ∃ i, Near (k+M) i := fun k => by
    have := hM (k+M) (Nat.le_add_left _ _)
    push Not at this; exact this
  let i₀ : ℕ → ℕ := fun k => Nat.find (hex k)
  let j₀ : ℕ → ℕ := fun k => Nat.findGreatest (Near (k+M)) (N (k+M))
  have hi₀ : ∀ k, Near (k+M) (i₀ k) := fun k => Nat.find_spec (hex k)
  have hj₀ : ∀ k, Near (k+M) (j₀ k) := fun k =>
    Nat.findGreatest_spec (P := Near (k+M)) (hi₀ k).1 (hi₀ k)
  have hij : ∀ k, i₀ k ≤ j₀ k := fun k => Nat.le_findGreatest (hi₀ k).1 (hi₀ k)
  let α : ℕ → ℝ := fun k => (i₀ k : ℝ) / b (x.index (r (k+M)))
  let β : ℕ → ℝ := fun k => ((N (k+M) - j₀ k : ℕ) : ℝ) / b (x.index (r (k+M)))
  have hα0 : ∀ k, 0 ≤ α k := fun k => div_nonneg (Nat.cast_nonneg _) (b_pos _).le
  have hβ0 : ∀ k, 0 ≤ β k := fun k => div_nonneg (Nat.cast_nonneg _) (b_pos _).le
  have hαβ : ∀ k, α k + β k ≤ B := fun k => by
    refine le_trans ?_ (hB (k+M))
    change (_:ℝ) / _ + _ / _ ≤ _
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (b_pos _).le
    have h1 := hij k; have h2 := (hj₀ k).1
    exact_mod_cast (by omega : i₀ k + (N (k+M) - j₀ k) ≤ N (k+M))
  obtain ⟨⟨⟨p', q'⟩, ⟨a, a'⟩⟩, _, φ, hφ, hlim⟩ := ((isCompact_univ (X := ST1.Sphere × ST1.Sphere)).prod
    ((isCompact_Icc (a := (0:ℝ)) (b := B)).prod (isCompact_Icc (a := (0:ℝ)) (b := B)))).tendsto_subseq
    (x := fun k => ((loc x ω (r (k+M)) (P (k+M) (i₀ k)), loc x ω (r (k+M)) (P (k+M) (j₀ k))),
      (α k, β k))) (fun k => ⟨mem_univ _, ⟨hα0 k, by linarith [hαβ k, hβ0 k]⟩,
        ⟨hβ0 k, by linarith [hαβ k, hα0 k]⟩⟩)
  have l1 : Tendsto (fun k => loc x ω (r (φ k+M)) (P (φ k+M) (i₀ (φ k)))) atTop (𝓝 p') :=
    (continuous_fst.fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => loc x ω (r (φ k+M)) (P (φ k+M) (j₀ (φ k)))) atTop (𝓝 q') :=
    (continuous_fst.snd.tendsto _).comp hlim
  have l3 : Tendsto (fun k => α (φ k)) atTop (𝓝 a) := (continuous_snd.fst.tendsto _).comp hlim
  have l4 : Tendsto (fun k => β (φ k)) atTop (𝓝 a') := (continuous_snd.snd.tendsto _).comp hlim
  have hr' : StrictMono fun k => r (φ k + M) := fun i j h => hr (Nat.add_lt_add_right (hφ h) M)
  have hto : Tendsto (fun k => φ k + M) atTop atTop :=
    (tendsto_add_atTop_nat M).comp hφ.tendsto_atTop
  have c1 : (c:ℝ) * refd x D ω (p,p') ≤ a := by
    refine piece hd hf hl false hρ' hr' (N := fun k => i₀ (φ k)) (P := fun k => P (φ k + M))
      (fun k i hi => hP (φ k + M) i (hi.trans_le (hi₀ (φ k)).1)) (fun k i hi hi' => ?_)
      (hp.comp hto) l1 l3
    exact hfar _ i (hi.trans (hi₀ (φ k)).1) (Nat.find_min (hex (φ k))
      (show i < i₀ (φ k) from hi'))
  have c2 : (c:ℝ) * refd x D ω (q',q) ≤ a' := by
    refine piece hd hf hl true hρ' hr' (N := fun k => N (φ k + M) - j₀ (φ k))
      (P := fun k i => P (φ k + M) (j₀ (φ k) + i))
      (fun k i hi => hP (φ k + M) (j₀ (φ k) + i) (by omega)) (fun k i hi hi' => ?_) l2 ?_ l4
    · have h1 := (hj₀ (φ k)).1
      refine hfar _ _ (by omega) fun hn => ?_
      have := Nat.le_findGreatest hn.1 hn
      have h2 : 0 < i := by simpa using hi'
      change j₀ (φ k) + i ≤ j₀ (φ k) at this
      omega
    · refine (hq.comp hto).congr fun k => ?_
      simp only [Function.comp_apply]
      rw [Nat.add_sub_cancel' (hj₀ (φ k)).1]
  have c3 : (c:ℝ) * refd x D ω (p',q') ≤ ε := by
    refine hsmall p' q' ?_ ?_
    · exact le_of_tendsto' (l1.dist tendsto_const_nhds) fun k => (hi₀ (φ k)).2.le
    · exact le_of_tendsto' (l2.dist tendsto_const_nhds) fun k => (hj₀ (φ k)).2.le
  have c4 : a + a' ≤ B := le_of_tendsto' (l3.add l4) fun k => hαβ (φ k)
  have t1 := hd.2.2.2 p p' q
  have t2 := hd.2.2.2 p' q' q
  have hc0 : (0:ℝ) ≤ c := c.2
  nlinarith

/-- Gap3 of the plan. -/
theorem lowerAll_of_local (hd : IsDist (refd x D ω)) (hf : FlagFine x ω)
    (hl : LowerLocal x D c ω) : LowerAll x D c ω := by
  have h0 : LowerOn x D c ω ∅ := fun ρ hρ r hr N P hP ha =>
    hl ρ hρ r hr N P hP (fun k i hi e => ha k i hi e (Finset.notMem_empty e))
  have hall : ∀ S : Finset (Fin 3), LowerOn x D c ω S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact h0
    | insert e S _ ih => exact lowerOn_insert hd hf ih e
  intro r hr u v p q hu hv B hB
  choose N P hP hP0 hPN hN using fun k => exists_walk (samp x ω (r k)) (u k) (v k)
  refine hall Finset.univ 1 one_pos r hr N P hP (fun k i _ e he => absurd (Finset.mem_univ e) he)
    p q (hu.congr fun k => (location_congr (samp x ω (r k)) (hP0 k)).symm)
    (hv.congr fun k => (location_congr (samp x ω (r k)) (hPN k)).symm) B fun k => ?_
  rw [hN k]; exact hB k

end CriticalFK.P526
