import CriticalFK.P2122Ring
import CriticalFK.P2123Size

/-! P2122: the reads of a ring converge. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2122
open I01 S08 P1192
open P865 (isRing reqs rings mem_rings ring_read ring_lengths adm_of firstAt_eq ring_jump)
open F14

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- **Rings.** -/
theorem ring_reads (h : IsBlockExtraction p F L) (hc : c.Separable) {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks} (H : Chart c x₀ P₀ m₀)
    {t r} (hr : requestAt c t = some r) (hg : isRing r = true) : Reads p c bound s t := by
  rcases (sure p c bound s).eq_or_neBot with hbot | hne
  · exact reads_bot hbot t
  have hS := scales_tend (bound := bound) (s := s) h hc
  have hR := (sure_iff p c bound s).2 (real_sure (bound := bound) (s := s) h hc)
  have hr' : (reqs c)[t]? = some r := hr
  obtain ⟨s0, hs0⟩ := ring_side H hr' hg
  let R := P2123.ringOf x₀ P₀ m₀ (reqs c) r.address t
  have ht0 : t ∈ rings (reqs c) r.address := mem_rings.2 ⟨r, hr', hg, rfl⟩
  have hRm : ∀ i ∈ R, ∃ r', (reqs c)[i]? = some r' ∧ isRing r' = true := fun i hi => by
    obtain ⟨r', a1, a2, -⟩ := mem_rings.1 (Finset.mem_filter.1 hi).1
    exact ⟨r', a1, a2⟩
  let J : ChartScales → ℝ := fun s => ∑ i ∈ R, coordinate c (.outer (chunkRank (reqs c) i)) s
  have hJ : Continuous J := continuous_finsetSum _ fun _ _ => coordinate_continuous c _
  -- the loss is at most one, the gain is the outer length less one or two
  have key : ∀ᶠ e in sure p c bound s, ∀ σ, (lossAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 ≤ 1) ∧
      (gainAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℝ) =
        if s0 = σ then max (J (finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2) * p.scale e.1 - 2) 0 else 0 := by
    filter_upwards [hR, index_tend.eventually (h.1.1.1.eventually_gt_atTop 0)] with e e1 e2
    have hx : c.Realized (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 := e1
    obtain ⟨p1, b1, f1, f0, f2, -, he, f3, f4⟩ := jump_event hx hr (ring_jump hg).1
    have hp1 : p1.first = (readMosaicPiece (p.finite e.1 e.2.1) (p.scale e.1) (reqs c) e.2.2 t r).first := by
      have q := P1118.piece_get f1
      rw [f0] at q; rw [q]
    rw [hp1] at he
    obtain ⟨_, b2, _, s1, runs, -, k1, -, -, -, k2, l1, l2, -⟩ := ring_read hg ((adm_of hx.1).valid t r hr')
    have l3 : 0 < runs.length := (Nat.zero_le _).trans_lt (l1.trans_le l2)
    cases he.symm.trans k1
    have hs := hs0 _ _ _ hx _ he
    obtain ⟨g1, -⟩ := ring_lengths (adm_of hx.1) ht0 (by rw [firstAt_eq hr']; exact he) k2
    change ∑ i ∈ P2123.ringOf _ _ _ (reqs c) r.address t, _ = _ at g1
    rw [P2123.ring_code H.nice.adm H.nice.sit H.dist H.real.1.1.2.2 (adm_of hx.1) hx.1.1.2.2 ht0] at g1
    have g2 : J (finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2) * p.scale e.1 = runs.length := by
      have g3 := congrArg (Int.cast : ℤ → ℝ) g1
      rw [Int.cast_natCast, Int.cast_sum] at g3
      rw [← g3]
      simp only [J]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨r', a1, a2⟩ := hRm i hi
      rw [P2123.outer_read a1 a2, div_mul_cancel₀ _ e2.ne']
    intro σ
    have h1 := f3 σ; have h2 := f4 σ
    rw [k2] at h1 h2 hs
    simp only [Step.side] at hs
    subst hs
    simp only [Step.side, Step.increment] at h1 h2
    rw [g2]
    by_cases q : s1 = σ
    · simp only [q, ite_true] at h1 h2 ⊢
      refine ⟨by omega, ?_⟩
      · have h3 : (((gainAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℕ) : ℤ) : ℝ) = ((max ((runs.length : ℤ) - 2) 0 : ℤ) : ℝ) := by
          rw [h2]
        push_cast at h3; exact h3
    · simp only [q, ite_false] at h1 h2 ⊢
      exact ⟨by omega, by exact_mod_cast h2⟩
  refine ⟨0, fun σ => if s0 = σ then max (J s) 0 else 0, fun σ => ⟨?_, ?_⟩⟩
  · refine squeeze_zero' ?_ ?_ (const_tend (c := c) (bound := bound) (s := s) h 1)
    · filter_upwards [index_tend.eventually (h.1.1.1.eventually_gt_atTop 0)] with e e2
      exact div_nonneg (Nat.cast_nonneg _) e2.le
    · filter_upwards [key, index_tend.eventually (h.1.1.1.eventually_gt_atTop 0)] with e e1 e2
      have : (lossAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℝ) ≤ 1 := by exact_mod_cast (e1 σ).1
      exact div_le_div_of_nonneg_right this e2.le
  · by_cases q : s0 = σ
    · simp only [q, ite_true]
      have := (((hJ.tendsto s).comp hS).sub (const_tend (c := c) (bound := bound) (s := s) h 2)).max (tendsto_const_nhds (x := (0:ℝ)))
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [key, index_tend.eventually (h.1.1.1.eventually_gt_atTop 0)] with e e1 e2
      simp only [scaled, Function.comp, (e1 σ).2, q, ite_true]
      rw [← max_div_div_right e2.le, zero_div]
      congr 1; field_simp
    · simp only [q, ite_false]
      refine tendsto_const_nhds.congr' (key.mono fun e e1 => ?_)
      simp only [scaled, (e1 σ).2, q, ite_false]; simp

end CriticalFK.P2122
