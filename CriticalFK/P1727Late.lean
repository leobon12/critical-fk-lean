import CriticalFK.P1727Tail
import CriticalFK.P488Coupling
import CriticalFK.P483Uniform
import CriticalFK.P1230Rank

/-! P1727: words from fixed splits, coupled with the corner path along one subsequence: all late pieces are small. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1727
open F14 hiding Word
open S08
open P488 hiding stopWord_get measurable_stopWord sequence_spec sequences thicks_tendsto lateThick_tendsto lates_tendsto

variable {X : Type} [MeasurableSpace X]

theorem lates_tendsto {k : ℕ → ℕ} {b : ℕ → SideLengths} (hk : Tendsto k atTop atTop)
    {Q : Measure X} [IsProbabilityMeasure Q] {q : ℕ → X → Word} {v : X → S07.CornerPath} (hq : ∀ n, Measurable (q n)) (hvm : Measurable v)
    (hQ : ∀ n (S : Set Word), Q {x | q n x ∈ S} = law (b n) S)
    (ha : ∀ᵐ z ∂Q, Ends (v z) ∧ (∀ n, (runLengths (q n z).1 (q n z).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (q n z).1 (S48.asSequence (q n z).2)) (v z)) (l a c : ℕ) :
    Tendsto (fun n => Q {z | Quiet l a c (v z) ∧ Lates l a c (k n) (q n z)}) atTop (𝓝 0) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, -, hC⟩ := rebound
  have hl := ep_pos l
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- the level for the dip
  obtain ⟨δ, hδ1, hδ2, hδ⟩ : ∃ δ : ℝ, ENNReal.ofReal (C * (δ / ep l) ^ 2) ≤ η / 2 ∧ δ < ep l ∧ 0 < δ := by
    have h3 : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * (δ / ep l) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ => ENNReal.ofReal (C * (δ / ep l) ^ 2) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ep l := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)
    exact ((ENNReal.tendsto_nhds_zero.1 h3 _ hη2).and (h4.and self_mem_nhdsWithin)).exists
  let F1 : ℕ → Set X := fun n => {z | Quiet l a c (v z) ∧ ¬ Dips (k n) (tm (a + 1) c) δ (ep l) (q n z)}
  have hF1 : ∀ n, MeasurableSet (F1 n) := fun n => by
    exact (hvm (measurableSet_quiet l a c)).inter
      (hq n (MeasurableSet.of_discrete (s := {q : Word | ¬ Dips (k n) (tm (a + 1) c) δ (ep l) q})))
  have h4 : Tendsto (fun n => Q (F1 n)) atTop (𝓝 0) := by
    refine measure_tendsto_zero hF1 ?_
    filter_upwards [ha] with z ⟨g1, g2, g3⟩
    by_cases hz : Quiet l a c (v z)
    · exact (dips_eventually hk g2 g1 g3 (tm_lt a c) hz.1 hl hδ
        fun t ht ht' => (le_abs_self _).trans (hz.2.all ht ht')).mono fun n h h' => h'.2 h
    · exact .of_forall fun n h => hz h.1
  have h5 := (h4.add (thicks_tendsto hk b l)).add (lateThick_tendsto hk b l fun n => δ * k n)
  simp only [add_zero] at h5
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h5 _ hη2, hk.eventually_gt_atTop 1, large_scale hk hl 1] with n g1 g2 g3
  have g2' : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  have key : Q {z | Quiet l a c (v z) ∧ Lates l a c (k n) (q n z)} ≤
      Q (((F1 n ∪ {z | q n z ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}}) ∪
        {z | q n z ∈ {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (δ * k n) q ∧
          ¬ Rebound (δ * k n) (ep l * k n) q}}) ∪ {z | q n z ∈ {q | Rebound (δ * k n) (ep l * k n) q}}) := by
    refine measure_mono_ae ?_
    filter_upwards [ha] with z ⟨_, g5, _⟩ ⟨g6, i, p, g7, g8, g9⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have c1' : Dips (k n) (tm (a + 1) c) δ (ep l) (q n z) := by
      by_contra h; exact c1 ⟨g6, h⟩
    have c3' : ¬ LateThick ⌈ep l * k n⌉₊ (δ * k n) (q n z) := fun h => c3 ⟨g5 n, h, c4⟩
    have hK : (⌈ep l * k n⌉₊ : ℝ) ≤ 2 * (ep l * k n) := by
      have := (Nat.ceil_lt_add_one (a := ep l * k n) (by linarith)).le
      linarith
    exact absurd (late_small (g5 n) g2 c1' hK c4 c2 c3' i p g7 g8) (not_lt.2 g9)
  refine key.trans ((measure_union_le _ _).trans ?_)
  have h6 : Q {z | q n z ∈ {q | Rebound (δ * k n) (ep l * k n) q}} ≤ η / 2 := by
    rw [hQ]
    refine (hC _ _ (by positivity) (by positivity) _).trans (le_trans (le_of_eq ?_) hδ1)
    congr 3; field_simp
  have h7 := (measure_union_le (μ := Q) (F1 n ∪ {z | q n z ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}})
    {z | q n z ∈ {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (δ * k n) q ∧
      ¬ Rebound (δ * k n) (ep l * k n) q}}).trans (add_le_add (measure_union_le _ _) le_rfl)
  rw [hQ, hQ] at h7
  calc _ ≤ η / 2 + η / 2 := add_le_add (h7.trans g1) h6
    _ = η := ENNReal.add_halves η

/-- What the coupling gives at one sample. -/
def Coupled (k : ℕ → ℕ) (b : ℕ → SideLengths) (q : ℕ → Word) (v : S07.CornerPath) : Prop :=
  (∀ n, (q n).1 = b n ∧ (runLengths (q n).1 (q n).2).isSome) ∧ (∃ st, P1230.Near k q v st) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ c, runLengths (q n).1 (q n).2 = some c → (c.perimeter : ℝ) < ε * k n

/-- **Words and limit path at converging fixed splits**, with small late pieces. -/
theorem coupled {b : ℕ → SideLengths} {z : ℝ × ℝ} (hk : Tendsto (fun n => (b n).perimeter) atTop atTop) (h1 : 0 < z.1) (h2 : 0 < z.2)
    (hl : Tendsto (fun n => ((b n).left : ℝ) / (b n).perimeter) atTop (𝓝 z.1))
    (hr : Tendsto (fun n => ((b n).right : ℝ) / (b n).perimeter) atTop (𝓝 z.2)) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ (μ : Measure ((ℕ → PeelingSequence) × S07.CornerPath))
      (q : ℕ → (ℕ → PeelingSequence) × S07.CornerPath → Word), IsProbabilityMeasure μ ∧ (∀ n, Measurable (q n)) ∧
      (∀ n (S : Set Word), μ {x | q n x ∈ S} = law (b (ι n)) S) ∧ μ.map Prod.snd = S07.cornerLaw z ∧
      ∀ᵐ x ∂μ, Coupled (fun n => (b (ι n)).perimeter) (fun n => b (ι n)) (fun n => q n x) x.2 := by
  have := P163.countable_step
  have := P163.countable_lengths
  have hz : z ∈ F04.positiveQuadrant := ⟨h1, h2⟩
  have h2k : ∀ n, 2 ≤ (b n).perimeter := fun n => by unfold SideLengths.perimeter; omega
  obtain ⟨ι₀, hι, μ, hμ, hw, hv, hM⟩ := P483.local_coupling (fun n => ((b n).perimeter : ℝ)) b z
    ⟨fun n => Nat.one_lt_cast.2 (h2k n), tendsto_natCast_atTop_atTop.comp hk, h1, h2, hl, hr⟩
  set k₀ : ℕ → ℕ := fun n => (b (ι₀ n)).perimeter with hk₀
  have hk0 : Tendsto k₀ atTop atTop := hk.comp hι.tendsto_atTop
  let q : ℕ → (ℕ → PeelingSequence) × S07.CornerPath → Word := fun n x => (b (ι₀ n), S48.stopWord (x.1 n))
  have hp : ∀ n, Measurable fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  have hq : ∀ n, Measurable (q n) := fun n => measurable_const.prodMk (P488.measurable_stopWord.comp (hp n))
  have hQ : ∀ n (S : Set Word), μ {x | q n x ∈ S} = law (b (ι₀ n)) S := by
    intro n S
    have hS : MeasurableSet {s | (b (ι₀ n), S48.stopWord s) ∈ S} :=
      (measurable_const.prodMk P488.measurable_stopWord) (MeasurableSet.of_discrete (s := S))
    rw [law_apply, ← hw n, Measure.map_apply (hp n) hS]; rfl
  have hends : ∀ᵐ x ∂μ, Ends x.2 := by
    have h : ∀ᵐ v ∂S07.cornerLaw z, Ends v := by
      filter_upwards [(P149.L5_1_of.2 _ hz).2.1] with v hc using ⟨hc.1, hc.2.1, hc.2.2.1⟩
    rw [← hv] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hval : ∀ᵐ x ∂μ, ∀ n, (runLengths (q n x).1 (q n x).2).isSome := ae_all_iff.2 fun n => by
    have h := ae_iff.1 (valid (b (ι₀ n)))
    rw [← hQ n] at h
    exact ae_iff.2 h
  have hM' : ∀ᵐ x ∂μ, MarkedPreterminal (fun n => (k₀ n : ℝ)) (fun n => (q n x).1) (fun n => S48.asSequence (q n x).2) x.2 := by
    have hs : ∀ᵐ x ∂μ, ∀ n, S48.asSequence (S48.stopWord (x.1 n)) = x.1 n := ae_all_iff.2 fun n => by
      have h := P483.sequence_word (b (ι₀ n))
      rw [← hw n] at h
      exact ae_of_ae_map (hp n).aemeasurable h
    filter_upwards [hs, hM] with x e hx
    have : (fun n => S48.asSequence (q n x).2) = x.1 := funext e
    rw [this]; exact hx
  obtain ⟨σ, -, hσ⟩ := exists_steps k₀
  let φ : ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ → ℝ≥0∞ := fun y n => match y with
    | .inl l => μ {x | Thicks ⌈ep l * k₀ n⌉₊ (k₀ n ^ 2) (q n x)}
    | .inr y => μ {x | Quiet y.1 y.2.1 y.2.2 x.2 ∧ Lates y.1 y.2.1 y.2.2 (k₀ n) (q n x)}
  have hφ1 : ∀ y n, φ y n ≤ 1 := by rintro (l | y) n <;> exact prob_le_one
  have hφ0 : ∀ y, Tendsto (φ y) atTop (𝓝 0) := by
    rintro (l | y)
    · exact (thicks_tendsto hk0 (fun n => b (ι₀ n)) l).congr fun n => (hQ n _).symm
    · refine lates_tendsto hk0 hq measurable_snd hQ ?_ y.1 y.2.1 y.2.2
      filter_upwards [hends, hval, hM'] with x g1 g2 g3 using ⟨g1, g2, g3.1⟩
  let c : ℕ ≃ ℕ ⊕ (ℕ × ℕ × ℕ) := (Denumerable.eqv _).symm
  obtain ⟨r, hr, hsum⟩ := exists_summable_subseq (φ := fun i => φ (c i)) (fun i => hφ1 (c i)) fun i => hφ0 (c i)
  have hsum' : ∀ y, ∑' n, φ y (r n) ≠ ⊤ := fun y => by
    have h := hsum (c.symm y)
    rwa [c.apply_symm_apply] at h
  have hrt := hr.tendsto_atTop
  have hkr : Tendsto (fun n => k₀ (r n)) atTop atTop := hk0.comp hrt
  refine ⟨ι₀ ∘ r, hι.comp hr, μ, fun n => q (r n), hμ, fun n => hq _, fun n S => hQ _ S, hv, ?_⟩
  have a2 : ∀ᵐ x ∂μ, ∀ l, ∀ᶠ n in atTop, ¬ Thicks ⌈ep l * k₀ (r n)⌉₊ (k₀ (r n) ^ 2) (q (r n) x) :=
    ae_all_iff.2 fun l => ae_eventually_notMem (hsum' (.inl l))
  have a3 : ∀ᵐ x ∂μ, ∀ y : ℕ × ℕ × ℕ, ∀ᶠ n in atTop,
      ¬ (Quiet y.1 y.2.1 y.2.2 x.2 ∧ Lates y.1 y.2.1 y.2.2 (k₀ (r n)) (q (r n) x)) :=
    ae_all_iff.2 fun y => ae_eventually_notMem (hsum' (.inr y))
  filter_upwards [a2, a3, hends, hval, hM'] with x b2 b3 b4 b5 b6
  have hnear : ∀ m j, S07.jumpEnumeration x.2 m = some j → ∀ ε > 0, ∀ᶠ n in atTop,
      S48.JumpNear ε (k₀ (r n)) (q (r n) x).1 (q (r n) x).2 (σ (r n) m (q (r n) x, x.2)) x.2 j.1 j.2 :=
    fun m j hj ε hε => hrt.eventually (hσ (fun n => q n x) x.2 b6 m j hj ε hε)
  have hM2 := marked_sub (k := k₀) (q := fun n => q n x) hrt b6
  have hlate : ∀ ε : ℝ, 0 < ε → _ := fun ε hε => late_clause (k := fun n => k₀ (r n)) (q := fun n => q (r n) x)
    (σ := fun n m => σ (r n) m (q (r n) x, x.2)) hkr (fun n => b5 _) b4 hM2.1 hnear b2
    (fun l a b hq => (b3 (l, a, b)).mono fun n h h' => h ⟨hq, h'⟩) (ε := ε) hε
  refine ⟨fun n => ⟨rfl, b5 _⟩, ⟨fun j n => σ (r n) j (q (r n) x, x.2), hkr, .of_forall fun n => b5 _, hM2.1, fun i t a hj ε hε =>
    hnear i (t, a) hj ε hε, fun ε hε => ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hlate ε hε, hkr.eventually_gt_atTop 0] with n hn h0 e he hne
    have h0' : (0 : ℝ) < k₀ (r n) := by exact_mod_cast h0
    by_contra hc
    replace hc := (le_div_iff₀ h0').1 (not_lt.1 hc)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (b5 (r n))
    obtain ⟨p, hp'⟩ : ∃ p, (childPerimeters (q (r n) x).1 (q (r n) x).2)[e]? = some p :=
      ⟨_, children_step hc' (List.getElem?_eq_getElem he)⟩
    have hs : P909.sizeAt (q (r n) x) e = p := by unfold P909.sizeAt; rw [ite_eq_left he, hp']; rfl
    rw [hs] at hc
    obtain ⟨m, j, h3, h4, h5⟩ := hn e p hp' (by linarith)
    exact hne m (by rw [h3]; rfl) (by rw [P660.jumpSize_eq h3]; exact h4) h5
  · have hF := P1230.large_finite b4.2.1 (half_pos hε)
    have hlen : ∀ᶠ n in atTop, ∀ m ∈ {m | (S07.jumpEnumeration x.2 m).isSome ∧ ε / 2 ≤ S07.jumpSize x.2 m},
        σ (r n) m (q (r n) x, x.2) < (q (r n) x).2.length := by
      refine (eventually_all_finite hF).2 fun m hm => ?_
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hm.1
      exact (hnear m j hj 1 one_pos).mono fun n ⟨_, _, h3, _⟩ => (List.getElem?_eq_some_iff.1 h3).1
    filter_upwards [hlate (ε / 2) (half_pos hε), hlen] with n hn hlen c' hc'
    by_contra hcon
    have hp' : (childPerimeters (q (r n) x).1 (q (r n) x).2)[(q (r n) x).2.length]? = some c'.perimeter := by
      rw [children_eq hc']; simp
    have hcon' : ε * (k₀ (r n) : ℝ) ≤ c'.perimeter := not_lt.1 hcon
    obtain ⟨m, j, h3, h4, h5⟩ := hn _ _ hp' (by linarith)
    exact absurd h5 (hlen m ⟨by rw [h3]; rfl, by rw [P660.jumpSize_eq h3]; exact h4⟩).ne

end CriticalFK.P1727
