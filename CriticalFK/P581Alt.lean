import CriticalFK.P581Main

/-! P581: near a limit reading whose main record is singular, has a positive half, or has an exterior
margin zero, all late samples have the witness of Lemma 11.1 (i), (ii) (pp. 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- Observation, shells and assigned levels of a sampled point. -/
def obs (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) : S21.WitnessObservation c.moment :=
  actualWitness c (s p.1) p.2.1
def shells (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) : S21.Scales := S20.shellScales c (s p.1)
def probe (p : ℕ × Point c) : ℕ := p.2.2.toNat
def assigned (K : ℕ) (p : ℕ × Point c) : Finset ℕ := S21.assignedNat K 0 (probe p)

theorem near_levels (hs : S20.AdmissibleSequence c s) (K : ℕ) (x : PassageArray c.moment) :
    ∀ᶠ p in near c buffers s interval x, (shells s p).r (probe p) = rad s p ∧
      (shells s p).P (probe p) = unit s p ∧ ∀ j ∈ assigned K p,
        (⌈rad s p⌉₊ : ℝ) ≤ (shells s p).r (j+1) ∧
        2 * (shells s p).r j ≤ 2 * (c.shellRatio:ℝ)^K * rad s p ∧
        0 ≤ (shells s p).P (j+1) ∧ (shells s p).P j ≤ 2 * (c.shellRatio:ℝ)^K * unit s p :=
  near_ev (Q := fun n z => (shells s (n,z)).r (probe (n,z)) = rad s (n,z) ∧
      (shells s (n,z)).P (probe (n,z)) = unit s (n,z) ∧ ∀ j ∈ assigned K (n,z),
        (⌈rad s (n,z)⌉₊ : ℝ) ≤ (shells s (n,z)).r (j+1) ∧
        2 * (shells s (n,z)).r j ≤ 2 * (c.shellRatio:ℝ)^K * rad s (n,z) ∧
        0 ≤ (shells s (n,z)).P (j+1) ∧ (shells s (n,z)).P j ≤ 2 * (c.shellRatio:ℝ)^K * unit s (n,z))
    ((level_facts hs K).mono fun n h z hz => by
      obtain ⟨-,h1,h2,h3⟩ := h _ hz.1
      exact ⟨h1,h2,h3⟩) x

theorem wit_singular (hs : S20.AdmissibleSequence c s) (x : PassageArray c.moment) (a : Fin c.moment)
    (h : S20.SingularCore (x 0 a).main) (K : ℕ) (L α : ℝ) : ∀ᶠ p in near c buffers s interval x,
      S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p) .singular 0 := by
  filter_upwards [near_main (buffers := buffers) (interval := interval) hs x a
    (near_singular (h 0) (2 * (c.shellRatio:ℝ)^K)), near_levels hs K x] with p ⟨k,i,h1,h2⟩ ⟨_,_,h3⟩ j hj
  obtain ⟨h4,-,-,h5⟩ := h3 j hj
  refine ⟨k,i,h1.trans h4, by simp, ?_⟩
  rw [one_mul]
  have : |(((obs s p).main ((obs s p).base a + k) i : ℤ) : ℝ) - ((obs s p).main ((obs s p).base a) i : ℤ)| =
      |((labelPath p.2.1.1.main (p.2.1.2 a + k) i - labelPath p.2.1.1.main (p.2.1.2 a) i : ℤ) : ℝ)| := by
    push_cast; rfl
  rw [this]
  exact h5.trans h2.le

theorem outer_nat (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : (n:ℝ) * r ≤ S20.windowOuter n * r :=
  mul_le_mul_of_nonneg_right (by unfold S20.windowOuter; linarith) hr

theorem near_bit (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (x : PassageArray c.moment) (a : Fin c.moment) {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b) (K : ℕ) : ∀ᶠ p in near c buffers s interval x,
      ∀ j ∈ assigned K p, S21.PositiveBit (obs s p).main ((obs s p).base a) b
        ((shells s p).r (j+1)) (2 * (shells s p).r j) (1 * (shells s p).P (j+1)) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (2 * (c.shellRatio:ℝ)^K)
  obtain ⟨j₀,hj₀,M,-,h⟩ := near_half (interval := interval) hb hs x a hF hT one_pos le_rfl J
  filter_upwards [h, near_levels hs K x, rad_large (buffers := buffers) (interval := interval) hs 1 x]
    with p ⟨h1,_,h2⟩ ⟨_,_,h3⟩ h4 j hj
  obtain ⟨h5,h6,h7,-⟩ := h3 j hj
  have h0 : 0 ≤ rad s p := by linarith
  change S21.PositiveBit (labelPath p.2.1.1.main) (p.2.1.2 a) b _ _ _
  rw [← h1]
  refine positive_bit (lo := rad s p) (top := S20.windowOuter j₀ * rad s p)
    (fun m h8 h9 => (h2 m (by rwa [one_mul]) h9).1) h0 ((Nat.le_ceil _).trans h5) ?_ (by rwa [one_mul])
  have hJ' : (J:ℝ) ≤ j₀ := by exact_mod_cast hj₀
  exact h6.trans ((mul_le_mul_of_nonneg_right (hJ.trans hJ') h0).trans (outer_nat _ _ h0))

theorem wit_two (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (x : PassageArray c.moment) (a : Fin c.moment) {b b' : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b) (hT' : S20.TangentPositive (x 0 a).main b') (hne : b ≠ b')
    (K : ℕ) (L α : ℝ) : ∀ᶠ p in near c buffers s interval x,
      S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p) (.twoBits b b') 0 := by
  filter_upwards [near_bit (interval := interval) hb hs x a hF hT K,
    near_bit (interval := interval) hb hs x a hF hT' K] with p h1 h2
  exact ⟨hne, fun j hj => ⟨h1 j hj, h2 j hj⟩⟩

theorem near_zero_aperture (x : PassageArray c.moment) (a : Fin c.moment) (i : Fin 2) (past : Bool) :
    Tendsto (fun p : ℕ × Point c => apertureReading p.2.1.1 p.2.1.2 (rad s p) (unit s p) a i past)
      (near c buffers s interval x) (𝓝 ((x 0 a).aperture i past)) := by
  have h := near_aperture (buffers := buffers) (s := s) (interval := interval) x 0 a i past
  simpa [rad, unit] using h

theorem continuous_kind {d : ℕ} : Continuous (ApertureReading.kind (d := d)) :=
  (P574.apertureHomeo d).continuous.fst
theorem continuous_crossing {d : ℕ} : Continuous (ApertureReading.crossing (d := d)) :=
  (P574.apertureHomeo d).continuous.snd.fst
theorem continuous_margin {d : ℕ} (k : ℕ) : Continuous fun g : ApertureReading d => g.margin k :=
  (continuous_apply k).comp (P574.apertureHomeo d).continuous.snd.snd.fst

/-- The kind of the aperture is constant near a limit reading. -/
theorem near_kind (x : PassageArray c.moment) (a : Fin c.moment) (i : Fin 2) (past : Bool) :
    ∀ᶠ p in near c buffers s interval x,
      (apert p a i past (rad s p)).kind = ((x 0 a).aperture i past).kind := by
  have h := (continuous_kind.continuousAt.tendsto).comp
    (near_zero_aperture (buffers := buffers) (s := s) (interval := interval) x a i past)
  exact h.eventually ((isOpen_discrete {((x 0 a).aperture i past).kind}).mem_nhds rfl)

theorem margin_value (p : ℕ × Point c) (a : Fin c.moment) (i : Fin 2) (past : Bool) (r P : ℝ) (k : ℕ) :
    (apertureReading p.2.1.1 p.2.1.2 r P a i past).margin k =
      if (apert p a i past r).kind = .none then 0 else
      ⨅ (u : ℕ) (_ : u ≤ p.2.1.1.trace.steps.length ∧
          if past then (apert p a i past r).step ≤ u ∧ (u : ℝ) + (k+1)*r ≤ base p a
          else (base p a : ℝ) + (k+1)*r ≤ u ∧ u ≤ (apert p a i past r).step+1),
        ENNReal.ofReal (min |((p.2.1.1.trace.height u - p.2.1.1.trace.label (base p a) i : ℤ) : ℝ)|
          |((p.2.1.1.trace.label (base p a) i - p.2.1.1.trace.floor u : ℤ) : ℝ)| / P) := rfl

/-- Between the start and the crossing the label is inside; the crossing state is the only exception. -/
theorem apert_inside (T : SegmentTrace) {H : ℤ} {past : Bool} {u₀ u v : ℕ}
    (hk : (T.aperture H past u₀).kind ≠ .none) (hu : u ≤ T.steps.length)
    (h1 : if past then (T.aperture H past u₀).step ≤ u else u ≤ (T.aperture H past u₀).step+1)
    (h2 : if past then u ≤ v ∧ v ≤ u₀ else u₀ ≤ v ∧ v ≤ u) : T.Inside H v ∨ v = u := by
  cases past with
  | true =>
    simp only [ite_true] at h1 h2
    rcases P580.aperture_past_cases T (H := H) u₀ with h | ⟨-,-,-,h⟩ | ⟨-,-,-,-,h⟩
    · exact absurd h hk
    · exact Or.inl (h v h2.2)
    · by_cases hv : (T.aperture H true u₀).step < v
      · exact Or.inl (h v hv h2.2)
      · right; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h1 h2
    rcases P580.aperture_future_cases T (H := H) u₀ with h | ⟨-,-,-,h⟩ | ⟨-,-,-,-,h⟩
    · exact absurd h hk
    · exact Or.inl (h v h2.1 (by omega))
    · by_cases hv : v ≤ (T.aperture H false u₀).step
      · exact Or.inl (h v h2.1 hv)
      · right; omega

theorem wit_link (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (x : PassageArray c.moment) (a : Fin c.moment) {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b)
    (hk : ((x 0 a).aperture b.coordinate (!b.forward)).kind ≠ .none)
    (hm : ∀ k, ((x 0 a).aperture b.coordinate (!b.forward)).margin k = 0)
    (K : ℕ) {L : ℝ} (α : ℝ) : ∀ᶠ p in near c buffers s interval x, ∃ (j : Fin 2) (q : ℤ),
      S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p)
        (.nearLink b.coordinate j) q := by
  obtain ⟨k,hk1⟩ := exists_nat_ge (Real.exp (2*L) + 2)
  have ho : ∀ᶠ j in atTop, (x 0 a).main.oscillation j < ENNReal.ofReal 1 :=
    hF.2.eventually_lt_const (by simp)
  obtain ⟨j₀,hj₀⟩ := ho.exists
  obtain ⟨M,hM0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hF.1 0)
  have hM : (x 0 a).main.oscillation 0 < ENNReal.ofReal M := by simpa using hM0.1
  obtain ⟨j₁,hj₁,M₁,-,hhalf⟩ := near_half (interval := interval) hb hs x a hF hT
    (P580.inner_pos j₀) (P580.inner_le_one j₀) 1
  have hmar : ∀ᶠ p in near c buffers s interval x, (apertureReading p.2.1.1 p.2.1.2 (rad s p) (unit s p) a
      b.coordinate (!b.forward)).margin k < ENNReal.ofReal (1/2) := by
    refine (((continuous_margin k).continuousAt.tendsto).comp
      (near_zero_aperture (buffers := buffers) (s := s) (interval := interval) x a _ _)).eventually_lt_const ?_
    rw [hm k]; simp
  filter_upwards [near_main (buffers := buffers) (interval := interval) hs x a
      ((P580.near_osc hj₀).and (P580.near_osc hM)), hhalf, hmar, near_kind x a b.coordinate (!b.forward),
    near_placed (interval := interval) hb hs 0 (K := 2*(M:ℝ)+4) (by linarith [M.2]) x,
    near_levels hs K x, rad_large (buffers := buffers) (interval := interval) hs 1 x,
    unit_large (buffers := buffers) (interval := interval) hs 2 x,
    near_ev (Q := fun n z => z.1.1.main.1 = (s n).p) (Eventually.of_forall fun n z hz => hz.2.1) x]
    with p ⟨h1,h2⟩ ⟨h3,h3',h4⟩ h5 h6 h7 ⟨h8,h8',_⟩ h9 h10 h11
  have hr0 : 0 < rad s p := by linarith
  have hP0 : 0 < unit s p := by linarith
  have hkind : (apert p a b.coordinate (!b.forward) (rad s p)).kind ≠ .none := by rw [h6]; exact hk
  rw [margin_value, ite_eq_right hkind, iInf_lt_iff] at h5
  obtain ⟨u,h5⟩ := h5
  obtain ⟨⟨hul,hur⟩,h5⟩ := iInf_lt_iff.1 h5
  have h12 := (ENNReal.ofReal_lt_ofReal_iff'.1 h5).1
  rw [div_lt_iff₀ hP0] at h12
  have hul' : u ≤ p.2.1.1.main.word.length := by rw [← P580.main_length]; exact hul
  have hceil := Nat.ceil_lt_add_one hr0.le
  have hexp := Real.exp_pos (2*L)
  have htl : base p a < p.2.1.1.main.word.length := by
    have := h3'.right
    have h13 := mul_pos (zero_lt_one.trans_le (P580.outer_ge_one j₁)) hr0
    push_cast at this
    exact_mod_cast (by linarith : (base p a : ℝ) < p.2.1.1.main.word.length)
  have hfar : (⌈rad s p⌉₊ : ℝ) ≤ (k+1) * rad s p := by nlinarith
  have hsep : Real.exp (2*L) * rad s p < (k+1) * rad s p :=
    mul_lt_mul_of_pos_right (by linarith) hr0
  rw [← h3] at h1 h2
  have hRR : if b.forward then base p a + ⌈rad s p⌉₊ ≤ u else u + ⌈rad s p⌉₊ ≤ base p a := by
    cases hf : b.forward <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true] at hur ⊢
    · exact_mod_cast (by linarith [hur.2] : (u:ℝ) + ⌈rad s p⌉₊ ≤ base p a)
    · exact_mod_cast (by linarith [hur.1] : (base p a:ℝ) + ⌈rad s p⌉₊ ≤ u)
  have hlink : ∃ j, ∀ A ≥ unit s p, ∀ S < |(u:ℝ) - base p a|,
      S21.NearLink (labelPath p.2.1.1.main) (base p a) u b.coordinate j S A := by
    refine link p.2.1.1.main (t := base p a) (u := u) (R₀ := ⌈rad s p⌉₊) (P := unit s p) (M := M) b
      htl hul' hRR (fun v hv => ?_) h12 (fun m hmR => ?_) (fun m hmR i => ?_) h10 (h7 a).2.width
    · refine apert_inside p.2.1.1.trace hkind hul ?_ ?_
      · cases hf : b.forward <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true, ite_false,
          Bool.false_eq_true] at hur ⊢
        · exact hur.1
        · exact hur.2
      · cases hf : b.forward <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true, ite_false,
          Bool.false_eq_true] at hv ⊢ <;> omega
    · have hmR' : (m:ℝ) ≤ ⌈rad s p⌉₊ := by exact_mod_cast hmR
      by_cases hmi : S20.windowInner j₀ * rad s p ≤ m
      · have h14 := (h4 m hmi (by
          have : (1:ℝ) ≤ j₁ := by exact_mod_cast hj₁
          unfold S20.windowOuter; nlinarith)).1
        have : (0:ℝ) < P580.incr (labelPath p.2.1.1.main) (base p a) b m := by exact_mod_cast h14
        linarith
      · have h14 := h1 (S20.directionSign b.forward * m) (by
          have h15 : (m:ℤ) ≤ ⌈S20.windowInner j₀ * rad s p⌉ := by
            have h16 := (not_le.1 hmi).le.trans (Int.le_ceil _)
            exact_mod_cast h16
          rw [abs_mul]
          cases b.forward <;> simpa [S20.directionSign] using h15) b.coordinate
        have := (abs_lt.1 h14).1
        unfold P580.incr
        linarith
    · refine (h2 (S20.directionSign b.forward * m) ?_ i).le
      rw [inner_zero, one_mul]
      have h15 : (m:ℤ) ≤ ⌈rad s p⌉ := by
        rw [← Int.natCast_ceil_eq_ceil hr0.le]; exact_mod_cast hmR
      rw [abs_mul]
      cases b.forward <;> simpa [S20.directionSign] using h15
  obtain ⟨j,hj⟩ := hlink
  refine ⟨j,u,by omega,?_,?_⟩
  · have h13 : p.2.1.1.trace.steps.length ≤ F14.segmentBudget p.2.1.1.main.code.perimeter :=
      P574.trace_budget _
    have h14 : p.2.1.1.main.code.perimeter = p.2.1.1.main.1 :=
      (P587.code_facts p.2.1.1.main.disk.1 p.2.1.1.main.disk.2).2.1
    rw [h14, h11] at h13
    change ((u:ℤ):ℝ) ≤ (F14.segmentBudget (s p.1).p : ℝ)
    exact_mod_cast hul.trans h13
  · change S21.NearLink (labelPath p.2.1.1.main) (p.2.1.2 a) u b.coordinate j _ _
    rw [← h3, h8, h8']
    refine hj _ (le_mul_of_one_le_left hP0.le (Real.one_le_exp (Real.sqrt_nonneg _))) _ (hsep.trans_le ?_)
    cases hf : b.forward <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true] at hur
    · rw [abs_sub_comm]; exact (by linarith [hur.2] : _ ≤ (base p a : ℝ) - u).trans (le_abs_self _)
    · exact (by linarith [hur.1] : _ ≤ (u : ℝ) - base p a).trans (le_abs_self _)

end CriticalFK.P581
