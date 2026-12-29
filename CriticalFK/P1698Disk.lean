import CriticalFK.P1698Reads
import CriticalFK.P1172Fine
import CriticalFK.P658Probability

/-! P1698: one disk: near to a limit fan, then near to all fans with nearly the same readings. The clause on the matching of loops is left out
in the conclusion (it is not needed for a placement, and lengths of loops are not continuous). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1698
open S48 I01 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- `P660.FullWith` without loops and areas. -/
def LiteWith (Φ : FanSpace T Z) (X : Extra Z) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ F : Frame x.1, joinedDisk x.1.2 = some F.cap ∧ (BoundaryNear ε F (Φ.rooted z []) ∧ FlagsNear ε ∅ F) ∧
    CallersNear Φ none d ε x F z ∧ X d ε x F z

/-- All estimates, for a disk which is large. -/
def Large (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) : Extra Z := fun d ε x F z => FineAt AllFine Φ s d ε x F z ∧ 1 / ε ≤ (x.1.1 : ℝ)

theorem large_coupled {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} (h : DiskCoupled Φ (FineAt AllFine Φ s)) : DiskCoupled Φ (Large Φ s) := by
  intro d ε hε
  filter_upwards [h d ε hε, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε)] with k ⟨Q, q1, q2, q3, q4⟩ hk
  refine ⟨Q, q1, q2, q3, (measure_mono_ae ?_).trans q4⟩
  have hper : ∀ᵐ v ∂Q, v.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable (q2.symm ▸ P658.fanLaw_perimeter k)
  filter_upwards [hper] with v hv hn hf
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := hf
  exact hn ⟨F, f1, f2, f3, f4, f5, by rw [hv]; exact hk⟩

/-- The estimates get weaker for a smaller modulus. -/
theorem fine_less {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere}
    {K : ℕ} {τ τ' s s' ε : ℝ} (h1 : s' ≤ s) (h2 : τ - s ≤ τ' - s') (h : AllFine k x c place K τ s ε) : AllFine k x c place K τ' s' ε := by
  obtain ⟨a1, a2, a3⟩ := h
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hT : 0 ≤ F05.peelingTime (K : ℝ) := by unfold F05.peelingTime; positivity
  have h3 := mul_le_mul_of_nonneg_right h1 hK
  have h4 := mul_le_mul_of_nonneg_right h1 hT
  exact ⟨fun l z e hz he lo hi hl => a1 l z e hz he lo hi (hl.trans h3),
    fun l r hl hst => a2 l r (hl.trans h4) fun i e hi hr he => (hst i e hi hr he).trans h3,
    fun l z hl hz => a3 l z ((mul_le_mul_of_nonneg_right h2 hT).trans hl) hz⟩

theorem finite_choice {A : Type} {S : Set A} (hS : S.Finite) {Q : A → ℝ → Prop} (hm : ∀ a δ δ', 0 < δ' → δ' ≤ δ → Q a δ → Q a δ')
    (h : ∀ a, ∃ δ > 0, Q a δ) : ∃ δ > 0, ∀ a ∈ S, Q a δ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => ha.elim⟩
  | insert _ _ ih =>
    rename_i a S _ _
    obtain ⟨δ, h1, h2⟩ := ih
    obtain ⟨δ', h3, h4⟩ := h a
    refine ⟨min δ δ', lt_min h1 h3, fun b hb => ?_⟩
    rcases hb with rfl | hb
    · exact hm _ _ _ (lt_min h1 h3) (min_le_right _ _) h4
    · exact hm _ _ _ (lt_min h1 h3) (min_le_left _ _) (h2 b hb)

/-- The conclusion of `caller_stable` for the number `δ`. -/
def CallerStable (Φ : FanSpace T Z) (l : Filter Z) (ε : ℝ) (a : List ℕ) (δ : ℝ) : Prop := ∀ᶠ q in l ×ˢ l, ∀ δ' > 0, δ' ≤ δ →
  ∀ (P unit : ℝ) (k : ℕ) (x : FiniteSample k) (place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (c : FanCaller (ST1.representative x.1.1))
    (p p' : Prop), 1 / δ' ≤ P → (p' → p) →
    CallerNear Φ δ' P unit 1 x place OnePoint.some c q.1 a p → CallerNear Φ ε P unit 1 x place OnePoint.some c q.2 a p'

/-- **One disk.** -/
theorem disk_stable {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {z₀ : Z} {l : Filter Z} (h : Reads Φ s z₀ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ q in l ×ˢ l, ∀ x : FanInput, (∃ d : ℕ, 1 / δ ≤ d ∧ ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ δ ∧ FullWith Φ (Large Φ s) d ε' x q.1) →
      ∃ d : ℕ, 1 / ε ≤ d ∧ ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ LiteWith Φ (Large Φ fun z a n => s z a n / 2) d ε' x q.2 := by
  let D := ⌈1 / ε⌉₊
  have hS : (P912.small D ε).Finite := P912.small_finite D ε
  have hN : {n : ℕ | (n : ℝ) < 1 / ε}.Finite := (finite_Iio (P912.top ε)).subset fun j hj => P912.lt_top_iff.2 hj
  obtain ⟨δ, hδ, h1⟩ := finite_choice hS (Q := fun a δ => CallerStable Φ l ε a δ)
    (fun a δ δ' _ hle H => H.mono fun q hq e he1 he2 => hq e he1 (he2.trans hle)) fun a => caller_stable h a hε
  have h2 : ∀ᶠ q in l ×ˢ l, ∀ a ∈ P912.small D ε, ∀ n ∈ {n : ℕ | (n : ℝ) < 1 / ε},
      s q.2 a n / 2 ≤ s q.1 a n ∧ (Φ.path q.1 a).1.toReal - s q.1 a n ≤ (Φ.path q.2 a).1.toReal - s q.2 a n / 2 := by
    refine (eventually_all_finite hS).2 fun a _ => (eventually_all_finite hN).2 fun n _ => ?_
    have hm := h.modPos a n
    filter_upwards [((h.modulus a n).comp tendsto_fst).eventually (lt_mem_nhds (show s z₀ a n * (7 / 8) < s z₀ a n by linarith)),
      ((h.modulus a n).comp tendsto_snd).eventually (gt_mem_nhds (show s z₀ a n < s z₀ a n * (9 / 8) by linarith)),
      pair_near (h.life a) (show 0 < s z₀ a n / 8 by positivity)] with q a1 a2 a3
    simp only [Function.comp_apply] at a1 a2
    rw [abs_lt] at a3
    constructor <;> linarith [a3.1, a3.2]
  have h3 : ∀ᶠ q in l ×ˢ l, ∀ t, dist (OnePoint.some ((Φ.rooted q.1 []).label t) : ST3.Sphere) (OnePoint.some ((Φ.rooted q.2 []).label t)) < ε / 2 := by
    have h4 := h.label (ε / 4) (by positivity)
    filter_upwards [h4.prod_mk h4] with q ⟨b1, b2⟩ t
    have b3 := b1 t
    have b4 := b2 t
    rw [dist_comm] at b4
    linarith [dist_triangle (OnePoint.some ((Φ.rooted q.1 []).label t) : ST3.Sphere) (OnePoint.some ((Φ.rooted z₀ []).label t)) (OnePoint.some ((Φ.rooted q.2 []).label t))]
  refine ⟨min δ (ε / 2), by positivity, ?_⟩
  filter_upwards [(eventually_all_finite hS).2 h1, h2, h3] with q u1 u2 u3 x ⟨d, hd, ε', e1, e2, F, f1, f2, _, f4, f5, f6⟩
  have e3 : ε' ≤ δ := e2.trans (min_le_left _ _)
  have e4 : ε' ≤ ε / 2 := e2.trans (min_le_right _ _)
  have e5 : ε' ≤ ε := by linarith
  have e6 : 1 / ε ≤ 1 / ε' := one_div_le_one_div_of_le e1 e5
  have hDd : D ≤ d := Nat.ceil_le.2 ((one_div_le_one_div_of_le (by positivity) ((min_le_right _ _).trans (by linarith))).trans hd)
  refine ⟨D, Nat.le_ceil _, ε, hε, le_rfl, F, f1, ⟨fun i b t ht p hp => ?_, fun t => ?_⟩, fun a ha hi => ?_, fun a ha hi n hn => ?_, e6.trans f6⟩
  · have b1 := f2.1 i b t ht p hp
    have b2 := u3 ((i : ℝ) / x.1.1)
    linarith [dist_triangle (F.place (spot F.cap t p)) (OnePoint.some ((Φ.rooted q.1 []).label ((i : ℝ) / x.1.1)))
      (OnePoint.some ((Φ.rooted q.2 []).label ((i : ℝ) / x.1.1)))]
  · exact Or.inl fun p p' hp hp' => ((f2.2.1 t).resolve_right InsideOne.empty p p' hp hp').trans_le e5
  · obtain ⟨c, hc, hn⟩ := f4 a (ha.trans hDd) fun i h => (hi i h).trans_le e6
    exact ⟨c, hc, u1 a ⟨ha, hi⟩ ε' e1 e3 _ _ _ _ _ _ _ _ f6 (fun h => h.trans_le hDd) hn⟩
  · obtain ⟨c, hc, hC⟩ := f5 a (ha.trans_le hDd) (fun i h => (hi i h).trans_le e6) n (hn.trans_le e6)
    obtain ⟨g1, g2⟩ := u2 a ⟨ha.le, hi⟩ n hn
    exact ⟨c, hc, fine_less g1 g2 hC⟩

end CriticalFK.P1698
