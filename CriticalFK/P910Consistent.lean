import CriticalFK.P910Sub
import CriticalFK.P910Good
import CriticalFK.P910Regular
import CriticalFK.P658Probability
import CriticalFK.P162Sanity
import CriticalFK.P487

/-! P910: consistency at all inner nodes, from the branch principle and the root bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem start_near {ε : ℝ} {k : ℕ} {b : S08.SideLengths} {w : List F14.Step} {v : S07.CornerPath} (h : PathNearLate ε k b w v) :
    |(b.left : ℝ) / k - (v.2.val 0).1| < ε ∧ |(b.right : ℝ) / k - (v.2.val 0).2| < ε := by
  obtain ⟨⟨t, -, -, -, l, h1, -⟩, -⟩ := h
  have h2 := (h1 0 zero_le).2
  have hl : l 0 = 0 := l.map_bot
  rw [hl, S08.sequencePath, P162.reference_start, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h2
  exact h2

/-- Almost surely every exploration starts away from the corners. -/
theorem start_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a, 0 < ((Φ.path z a).2.val 0).1 ∧ 0 < ((Φ.path z a).2.val 0).2 := by
  have h1 : ∀ᵐ ω ∂T.law, 0 < ((T.path ω).2.val 0).1 ∧ 0 < ((T.path ω).2.val 0).2 := by
    have hu := P660.unit_prob h.1
    have h2 : ∀ᵐ q ∂(unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))), q.2 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    rw [← h.2.1] at h2
    filter_upwards [ae_of_ae_map (P660.measurable_ask h.1).aemeasurable h2, h.1.2.2.2.2.2.2.2] with ω a1 a2
    have a3 : S07.perimeter (T.path ω) 0 = 1 := a2.2.2.2.2.2.2.2.1
    have a4 : 0 < ((T.path ω).2.val 0).1 ∧ ((T.path ω).2.val 0).1 < 1 := a1
    unfold S07.perimeter at a3
    exact ⟨a4.1, by linarith [a4.2]⟩
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((P660.node_law h a).ae_le h1)

theorem hit_mono (w : Window) (a : List ℕ) (m : ℕ) {S S' : Set Look} (h : S ⊆ S') : hit w a m S ⊆ hit w a m S' := by
  rintro x ⟨J, hJ, c, hc, hr, hs⟩
  exact ⟨J, hJ, c, hc, hr, h hs⟩

/-- The bad readouts at perimeters at least `K`. -/
def badFrom (K : ℕ) (κ : P487.Idx) (j : ℕ) : Set Look := {l | K ≤ l.1.1 ∧ l ∈ badLook κ ∩ balanced (1 / ((j : ℝ) + 1))}

theorem root_all (h : RootBound) (κ : P487.Idx) (j : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K, ∀ k w, fanLaw k (hit w [] 0 (badFrom K κ j)) ≤ η := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h κ (1 / ((j : ℝ) + 1)) η (by positivity) hη)
  refine ⟨K, fun k w => ?_⟩
  by_cases hk : K ≤ k
  · exact (measure_mono (hit_mono w [] 0 fun l hl => hl.2)).trans (hK k hk w)
  · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
    rintro x ⟨J, hJ, c, hc, -, h1, -⟩ hx
    have h2 : c.disk.filling = x.1 := root_filling hc
    have h3 : K ≤ c.disk.filling.1 := h1
    rw [h2] at h3
    exact hk (hx ▸ h3)

theorem sqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b * b)).mono fun _ hn => Nat.le_sqrt.2 hn

theorem sqrt_small {c : ℝ} (hc : 0 < c) : ∀ᶠ k : ℕ in atTop, (Nat.sqrt k : ℝ) ≤ c * k := by
  filter_upwards [sqrt_tendsto.eventually_ge_atTop ⌈1 / c⌉₊] with k hk
  have h1 : 1 / c ≤ Nat.sqrt k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : (Nat.sqrt k : ℝ) * Nat.sqrt k ≤ k := by exact_mod_cast Nat.sqrt_le k
  have h3 : 1 ≤ c * Nat.sqrt k := by rw [div_le_iff₀ hc] at h1; linarith
  have h4 : (0 : ℝ) ≤ Nat.sqrt k := Nat.cast_nonneg _
  nlinarith

theorem ConsistentRefine_of (hB : Branching) (hR : RootBound) : ConsistentRefine := by
  intro Ω Z _ _ _ _ T Φ hΦ W _ d k w Q X g hw hQ hraw
  have := hQ.1
  -- no bad event from some index on, along one subsequence
  obtain ⟨s, hs, hbad⟩ := P187.borel_cantelli (Q := Q) (ι := P487.Idx × ℕ × List ℕ)
    (B := fun κ n => X n ⁻¹' hit (w n) κ.2.2 κ.2.2.length (badFrom (Nat.sqrt (k n)) κ.1 κ.2.1)) (by
      rintro ⟨κ, j, a⟩
      refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
      obtain ⟨K, hK⟩ := root_all hR κ j hη
      filter_upwards [(sqrt_tendsto.comp hw.1).eventually_ge_atTop K] with n hn
      refine (Measure.le_map_apply (hQ.2.1 n).aemeasurable _).trans ?_
      rw [hQ.2.2.1 n]
      exact (measure_mono (hit_mono (S' := badFrom K κ j) _ _ _ fun l hl => ⟨le_trans hn hl.1, hl.2⟩)).trans (hB _ η hK (k n) (w n) a))
  refine ⟨s, hs, ?_⟩
  have hper : ∀ᵐ v ∂Q, ∀ n, (X n v).1.1 = k n := ae_all_iff.2 fun n => by
    have h1 := fanLaw_perimeter (k n)
    rw [← hQ.2.2.1 n] at h1
    exact ae_of_ae_map (hQ.2.1 n).aemeasurable h1
  have hfan : ∀ᵐ v ∂Q, Regular Φ (g v) ∧ ∀ a, 0 < ((Φ.path (g v) a).2.val 0).1 ∧ 0 < ((Φ.path (g v) a).2.val 0).2 := by
    have h1 := (FanRegular_of Ω Z T Φ hΦ).and (start_ae hΦ)
    rw [← hQ.2.2.2.2] at h1
    exact ae_of_ae_map hQ.2.2.2.1.aemeasurable h1
  filter_upwards [hbad, hraw, hper, hfan] with v v1 v2 v3 ⟨v4, v5⟩ a ha
  obtain ⟨A, a1, a2, a3⟩ := v2.2.2.2 a ha
  obtain ⟨B, e, b⟩ := nodeData_sub Φ (g v) A a3 hs
  have hr := back_strictMono hs A.offset
  refine ⟨B, e ▸ level_sub a1 hr.tendsto_atTop, e ▸ lateSmall_sub a2 hr.tendsto_atTop, b, e ▸ ?_⟩
  refine P487.level_consistent a1 hr fun κ => ?_
  -- the good event at the caller
  have hsz := v4.2.2.2.1
  set θ := (Φ.path (g v) a).2.val 0 with hθ
  obtain ⟨t1, t2⟩ : 0 < θ.1 ∧ 0 < θ.2 := v5 a
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min θ.1 θ.2 / 2 by positivity)
  have hP : ∀ᶠ N in atTop, ∀ J c, I01.joinedDisk (X N v).1.2 = some J → fanFrom J (X N v).2 (w N) a = some c →
      Robust J (X N v).2 (w N) a a.length ∧ Nat.sqrt (k N) ≤ c.disk.filling.1 ∧
        look (seeded J (X N v).2) c ∈ balanced (1 / ((j : ℝ) + 1)) := by
    have hε : 0 < min (Φ.size (g v) a / 2) (min θ.1 θ.2 / 2) := lt_min (half_pos (hsz a)) (by positivity)
    filter_upwards [robust_eventually v2.1 v2.2.1 hsz a (by omega) a.length, size_near v2.2.1 (a := a) (by omega) hε,
      hw.1.eventually (sqrt_small (half_pos (hsz a))), v2.1.eventually_gt_atTop 0] with N h1 h2 h3 h4 J c hJ hc
    obtain ⟨J', hJ', c', hc', h5, h6⟩ := h2
    obtain rfl := Option.some.inj (hJ.symm.trans hJ')
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    have h7 := start_near (h6 ha)
    have h4' : (0 : ℝ) < k N := by rw [← v3 N]; exact_mod_cast h4
    replace h5 : |(c.disk.filling.1 : ℝ) / k N - Φ.size (g v) a| < min (Φ.size (g v) a / 2) (min θ.1 θ.2 / 2) := by
      rw [← v3 N]; exact h5
    rw [abs_lt] at h5
    have h8 : Φ.size (g v) a / 2 * k N < c.disk.filling.1 := by
      rw [← lt_div_iff₀ h4']
      linarith [h5.1, min_le_left (Φ.size (g v) a / 2) (min θ.1 θ.2 / 2)]
    have h9 : (0 : ℝ) < c.disk.filling.1 := lt_trans (mul_pos (half_pos (hsz a)) h4') h8
    refine ⟨h1 J hJ, by exact_mod_cast h3.trans h8.le, ?_⟩
    have m1 := min_le_right (Φ.size (g v) a / 2) (min θ.1 θ.2 / 2)
    have m2 := min_le_left θ.1 θ.2
    have m3 := min_le_right θ.1 θ.2
    rw [abs_lt, abs_lt] at h7
    constructor
    · change 1 / ((j : ℝ) + 1) * (c.disk.filling.1 : ℝ) ≤ (callerSplit (seeded J (X N v).2) c).left
      rw [← le_div_iff₀ h9]
      linarith [h7.1.1]
    · change 1 / ((j : ℝ) + 1) * (c.disk.filling.1 : ℝ) ≤ (callerSplit (seeded J (X N v).2) c).right
      rw [← le_div_iff₀ h9]
      linarith [h7.2.1]
  filter_upwards [(tendsto_add_atTop_nat A.offset).eventually (v1 (κ, j, a)),
    (hs.tendsto_atTop.comp (tendsto_add_atTop_nat A.offset)).eventually hP] with n n1 n2
  have en : back s A.offset n + A.offset = s (n + A.offset) := back_eq hs A.offset n
  simp only [Function.comp_apply] at n2
  rw [← en] at n1 n2
  generalize back s A.offset n = m at n1 n2 ⊢
  obtain ⟨p1, p2, p3⟩ := n2 _ _ (A.chosen m) (A.reads m)
  have hx := a1.2.1 m
  refine not_bad hx fun hc => n1 ⟨A.cap m, A.chosen m, A.caller m, A.reads m, p1, p2, ?_, p3⟩
  have e1 : (A.level.x m).1.1 = (A.caller m).disk.filling.1 := (A.isReroot m).1
  refine ⟨(A.level.x m).1, A.reroot m, (A.level.x m).2, A.level.pieces m, A.isReroot m, ?_, ?_⟩
  · have hx' := hx
    rw [A.split m, A.word m] at hx'
    exact hx'
  · have hc' := hc
    rw [A.split m, A.word m, LevelData.size, e1] at hc'
    exact hc'

#print axioms ConsistentRefine_of
end CriticalFK.P910
