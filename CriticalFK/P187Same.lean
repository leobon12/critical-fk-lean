import CriticalFK.P187Pinch

/-! Two occurrences of one vertex at a common state have one limiting position. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

def Big (w : PeelingSequence) (A : ℝ) (i : ℕ) : Prop :=
  ∃ s j, w i = some (.bridge s j) ∧ A ≤ (j : ℝ)

def FirstBig (w : PeelingSequence) (k₁ k₂ : ℕ) (A : ℝ) (i : ℕ) : Prop :=
  k₁ ≤ i ∧ i < k₂ ∧ Big w A i ∧ ∀ m, k₁ ≤ m → m < i → ¬ Big w A m

/-- What is used of a good sample up to a horizon, along one ultrafilter. -/
structure Hyp {D : Type} (U : Ultrafilter ℕ) (P : ℕ → ℝ) (b : ℕ → SideLengths)
    (r : ℕ → OccurrenceReadout) (β : S07.Branch D) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop where
  F : FR U P b r β H l
  hb : LabelInput β
  hr : ∀ n, IncidenceReadout (b n) (r n)
  hS : Short U P b (fun n => (r n).word) H l
  hal : ∀ H' < H, ∀ᶠ n in U, ∀ i, clock (l n) (P n) i ≤ H' → Alive (b n) (r n).word i
  np : ∀ q : ℚ, Real.toNNReal q < H → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U,
    ((r n).frontier (count (P n) (Real.toNNReal q))).2 ∉ pinchEvent _ ε
  dp : ∀ q₁ q₂ A : ℚ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ i,
    FirstBig (r n).word (count (P n) (Real.toNNReal q₁)) (count (P n) (Real.toNNReal q₂))
      (A * P n) i → Alive (b n) (r n).word (i + 1) →
    ∀ E, ((r n).finiteRecord (i + 1)).payload i = some E → E.2 ∉ pinchEvent E.1 ε
  pe : ∀ n i s j, Alive (b n) (r n).word (i + 1) → (r n).word i = some (.bridge s j) →
    ∃ E : S03.Disk j, ((r n).finiteRecord (i + 1)).payload i = some ⟨j, E⟩

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths}
  {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {D : Type} {β : S07.Branch D} {r : ℕ → OccurrenceReadout}

lemma mesh_zero (F : FR U P b r β H l) :
    Tendsto (fun n => 1 / F05.peelingTime (P n)) U (𝓝 0) := by
  simpa [Pi.inv_def, Function.comp_def] using
    (P33.tendsto_peelingTime.comp F.lim).inv_tendsto_atTop

lemma next_time (F : FR U P b r β H l) {i : ℕ → ℕ} {t : ℝ≥0} (ht : t < H)
    (h : Tendsto (fun n => clock (l n) (P n) (i n)) U (𝓝 t)) :
    Tendsto (fun n => clock (l n) (P n) (i n + 1)) U (𝓝 t) := by
  refine (F.time_limit (i := fun n => i n + 1) ht).2 ?_
  have := ((F.time_limit ht).1 h).add (mesh_zero F)
  rw [add_zero] at this
  refine this.congr fun n => ?_
  push_cast; ring

/-- The state at a rational time. -/
lemma at_rat (F : FR U P b r β H l) {t : ℝ≥0} (ht : t < H) :
    ∃ p, At U P H l (fun n => count (P n) t) t p := by
  refine F.exists_at ht ?_
  have hp : ∀ n, 0 < F05.peelingTime (P n) := fun n => time_pos (F.one n)
  have h1 : Tendsto (fun n => (t : ℝ) - 1 / F05.peelingTime (P n)) U (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (mesh_zero F)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have h2 : ¬ count (P n) t + 1 ≤ count (P n) t := by omega
    rw [le_count (F.one n), not_le, ← NNReal.coe_lt_coe, coe_tm (F.one n)] at h2
    push_cast at h2
    rw [add_div] at h2
    simp only
    linarith
  · have h2 := (le_count (F.one n)).1 (le_refl (count (P n) t))
    rw [← NNReal.coe_le_coe, coe_tm (F.one n)] at h2
    exact h2

/-- Equality of positions is inherited from a later state. -/
lemma same_later (G : Hyp U P b r β H l) {i j : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t s : ℝ≥0} {p q : Bool} {a a' : F14.Side} {h h' : ℝ} (L : Loc U P b r H l i o t p a h)
    (L' : Loc U P b r H l i o' t p a' h')
    (hv : ∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (i n) (o' n))
    (hj : At U P H l j s q) (hij : ∀ᶠ n in U, i n ≤ j n)
    (hq : ∀ᶠ n in U, ∃ q, ValidOccurrence (b n) (r n) (j n) q ∧
      (r n).vertex (j n) q = (r n).vertex (i n) (o n))
    (hend : ∀ {o o' a a' h h'}, Loc U P b r H l j o s q a h → Loc U P b r H l j o' s q a' h' →
      (∀ᶠ n in U, (r n).vertex (j n) (o n) = (r n).vertex (j n) (o' n)) →
      Bstate β (cs a) s q h = Bstate β (cs a') s q h') :
    Bstate β (cs a) t p h = Bstate β (cs a') t p h' := by
  obtain ⟨o₁, a₁, h₁, L₁, v₁, e₁⟩ := follow G.F G.hb G.hr G.hS L hj hij hq
  obtain ⟨o₂, a₂, h₂, L₂, v₂, e₂⟩ := follow G.F G.hb G.hr G.hS L' hj hij (by
    filter_upwards [hq, hv] with n ⟨q, h1, h2⟩ h3 using ⟨q, h1, h2.trans h3⟩)
  rw [e₁, e₂]
  refine hend L₁ L₂ ?_
  filter_upwards [v₁, v₂, hv] with n h1 h2 h3
  rw [h1, h2, h3]

lemma le_of_clock {i j : ℕ → ℕ} {t s : ℝ≥0} (h : t < s)
    (hi : Tendsto (fun n => clock (l n) (P n) (i n)) U (𝓝 t))
    (hj : Tendsto (fun n => clock (l n) (P n) (j n)) U (𝓝 s)) : ∀ᶠ n in U, i n < j n := by
  obtain ⟨c, h1, h2⟩ := exists_between h
  filter_upwards [hi.eventually (gt_mem_nhds h1), hj.eventually (lt_mem_nhds h2)] with n e1 e2
  by_contra hcon
  exact absurd ((e2.trans_le (clock_mono (not_lt.1 hcon))).trans e1) (lt_irrefl _)

lemma forall_between {i j : ℕ → ℕ} {C : ℕ → ℕ → Prop}
    (h : ∀ m : ℕ → ℕ, (∀ᶠ n in U, i n ≤ m n ∧ m n ≤ j n ∧ ¬ C n (m n)) → False) :
    ∀ᶠ n in U, ∀ m, i n ≤ m → m ≤ j n → C n m := by
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  push Not at h1
  refine h (fun n => if h : ∃ m, i n ≤ m ∧ m ≤ j n ∧ ¬ C n m then h.choose else 0) ?_
  filter_upwards [h1] with n hn
  simp only [hn, dite_true]
  exact hn.choose_spec

/-- An occurrence strictly below both neighbouring tips persists to a rational time. -/
lemma same_persist (G : Hyp U P b r β H l) {i : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t : ℝ≥0} {p : Bool} {a a' : F14.Side} {h h' : ℝ} (L : Loc U P b r H l i o t p a h)
    (L' : Loc U P b r H l i o' t p a' h')
    (hv : ∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (i n) (o' n))
    (h1 : h < stateHeight (S07.branchPath β) (cs a) t p)
    (h2 : h < S07.sidePath (S07.branchPath β) (cs a) t) :
    Bstate β (cs a) t p h = Bstate β (cs a') t p h' := by
  have F := G.F
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  set v := S07.branchPath β
  obtain ⟨c, hc1, hc2⟩ := exists_between h2
  have h3 : ∀ᶠ s in 𝓝[>] t, c < S07.sidePath v (cs a) s :=
    (right_tendsto v (cs a) t).eventually (lt_mem_nhds hc2)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 h3
  obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (lt_min hu L.1.1)
  set Q := Real.toNNReal q
  have hQH : Q < H := hq2.trans_le (min_le_right _ _)
  have hQu : Q < u := hq2.trans_le (min_le_left _ _)
  obtain ⟨p', hj⟩ := at_rat F hQH
  have hij : ∀ᶠ n in U, i n ≤ count (P n) Q :=
    (le_of_clock hq1 L.1.2.1 hj.2.1).mono fun n hn => hn.le
  have hkeep : ∀ᶠ n in U, ∀ m, i n ≤ m → m ≤ count (P n) Q →
      ((o n).height : ℤ) ≤ ht (b n) (r n).word a m := by
    refine forall_between fun m hm => ?_
    obtain ⟨t₁, p₁, A1, B1⟩ := exists_at_le hj (hm.mono fun n hn => hn.2.1)
    have B0 := at_before L.1 A1 (hm.mono fun n hn => hn.1)
    have hle : stateHeight v (cs a) t₁ p₁ ≤ h := by
      refine le_of_tendsto_of_tendsto (F.at_limit A1 a) L.2.2 ?_
      filter_upwards [hm] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast (not_le.1 hn.2.2).le) (hP n).le
    refine absurd hle (not_le.2 ?_)
    rcases B0 with B0 | ⟨rfl, B0⟩
    · have ht1 : t₁ ≤ Q := by rcases B1 with h | h; exacts [h.le, h.1.le]
      have hin : ∀ s, t < s → s ≤ t₁ → c < S07.sidePath v (cs a) s := fun s e1 e2 =>
        hsub ⟨e1, (e2.trans ht1).trans_lt hQu⟩
      cases p₁ with
      | true => simpa [stateHeight] using hc1.trans (hin t₁ B0 le_rfl)
      | false =>
        have : (𝓝[<] t₁).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, B0⟩
        refine hc1.trans_le ?_
        simp only [stateHeight, Bool.false_eq_true, ite_false]
        refine ge_of_tendsto (P183.tendsto_sideLeft v (cs a) t₁) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds B0)]
          with s e3 e4
        exact (hin s e4 (le_of_lt e3)).le
    · cases hp1 : p₁ with
      | true => simpa [stateHeight] using h2
      | false =>
        have : p = false := by
          by_contra h
          have := B0 (by simpa using h); simp [hp1] at this
        rwa [this] at h1
  obtain ⟨H', e1, e2⟩ := exists_between hQH
  refine same_later G L L' hv hj hij ?_ fun M M' hv => same_of_no_pinch F G.hb G.hr M M' hv
    (G.np q hQH)
  filter_upwards [hkeep, hij, L.2.1, G.hal H' e2, hj.2.1.eventually (gt_mem_nhds e1)]
    with n h3 h4 h5 h6 h7
  exact ⟨o n, keep (G.hr n) h4 (h6 _ h7.le) (by rw [h5.2]; exact h3)⟩

/-- At a jump the height which survives has the trunk position also before the jump. -/
lemma sink (F : FR U P b r β H l) (hb : LabelInput β) {I : ℕ → ℕ} {t : ℝ≥0}
    (hI : At U P H l I t false) (hJ : At U P H l (fun n => I n + 1) t true) (a : F14.Side)
    (h : S07.sidePath (S07.branchPath β) (cs a) t ≤ S07.sideLeft (S07.branchPath β) (cs a) t) :
    Bstate β (cs a) t false (S07.sidePath (S07.branchPath β) (cs a) t) =
      β.exploration.geometry.trunk t := by
  have h1 := F.at_limit hI a
  have h2 := F.at_limit hJ a
  have h3 := tip F hb hJ a
  simp only [stateHeight, Bool.false_eq_true, ite_true, ite_false] at h1 h2 h3
  have h4 := h1.min h2
  rw [min_eq_right h] at h4
  rw [← h3]
  refine pass F hb hI hJ (Eventually.of_forall fun n => Nat.le_succ _) a
    (P183.sidePath_nonneg F.reg _ _) h4 (Eventually.of_forall fun n m h5 h6 => ?_)
  rcases Nat.lt_or_ge (I n) m with h7 | h7
  · obtain rfl : m = I n + 1 := by omega
    exact min_le_right _ _
  · obtain rfl : m = I n := by omega
    exact min_le_left _ _

end CriticalFK.P187
