import CriticalFK.P1743Mesh
import CriticalFK.P546Plan
import CriticalFK.P546Loops
import CriticalFK.P546Near
import CriticalFK.P571Codes
import CriticalFK.P502Final

/-! P1743: `P546.Gap1`, small edges near compacts and closed attainability, at all offsets. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1743
open I01 S17

theorem portTest_loops (c₀ c₁ c : RegionCode) (k : ℕ) : (tests (P571.portTest c₀ c₁ c) k).loops = [] := by
  rw [tests, P571.portTest_code]
  simp [bufferedTest, loopRegions]

theorem reads_of {c₀ c₁ c : RegionCode} {k : ℕ} {f : ℝ → ST1.Sphere}
    (h0 : f 0 ∈ region c₀ (1 / ((k : ℝ) + 1))) (h1 : f 1 ∈ region c₁ (1 / ((k : ℝ) + 1)))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ region c (1 / ((k : ℝ) + 1))) :
    (tests (P571.portTest c₀ c₁ c) k).Reads f := by
  rw [P546.reads_iff (portTest_loops c₀ c₁ c k), tests, P571.portTest_code]
  refine ⟨fun i : Fin 2 => ((i : ℕ) : ℝ), fun i j hij => Nat.cast_lt.2 hij, ?_, ?_, ?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨by simp, by simpa [bufferedTest] using h0⟩
    · exact ⟨by simp, by simpa [bufferedTest] using h1⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · intro q hq
    have hq' : q ∈ ([] : List _) := by simpa [bufferedTest] using hq
    exact absurd hq' List.not_mem_nil

theorem of_reads {c₀ c₁ c : RegionCode} {k : ℕ} {f : ℝ → ST1.Sphere}
    (h : (tests (P571.portTest c₀ c₁ c) k).Reads f) :
    ∃ t₁ t₂ : unitInterval, t₁ < t₂ ∧ f t₁ ∈ region c₀ (1 / ((k : ℝ) + 1)) ∧
      f t₂ ∈ region c₁ (1 / ((k : ℝ) + 1)) ∧ ∀ t : unitInterval, f t ∈ region c (1 / ((k : ℝ) + 1)) := by
  rw [P546.reads_iff (portTest_loops c₀ c₁ c k), tests, P571.portTest_code] at h
  obtain ⟨v, hv, hp, hc, -⟩ := h
  have a0 := hp (0 : Fin 2)
  have a1 := hp (1 : Fin 2)
  exact ⟨⟨_, a0.1⟩, ⟨_, a1.1⟩, hv (show (0 : Fin 2) < 1 by decide), a0.2, a1.2, fun t => hc ⟨t, t.2, rfl⟩⟩

/-- A walk which visits two places in this order contains a walk of whole edges from near the first to near the second. -/
theorem trim {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} (hE : OrderedWalkLaws E)
    (hpu : E.PositiveUnits) {ω : Ω} {j : ℕ} {w : W j} (hw : E.available ω j w) {A B : Set O} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ a < E.edges ω j w, (range (E.draw ω j (E.part j w a (a + 1))) ∩ (A ∪ B)).Nonempty → ∀ s t : unitInterval,
      dist (E.draw ω j (E.part j w a (a + 1)) s) (E.draw ω j (E.part j w a (a + 1)) t) ≤ ε)
    {u v : unitInterval} (huv : u < v) (hu : E.draw ω j w u ∈ A) (hv : E.draw ω j w v ∈ B) :
    ∃ w' : W j, E.available ω j w' ∧ dist (E.draw ω j w' 0) (E.draw ω j w u) ≤ ε ∧
      dist (E.draw ω j w' 1) (E.draw ω j w v) ≤ ε ∧ range (E.draw ω j w') ⊆ range (E.draw ω j w) ∧
      E.cost ω j w' ≤ E.cost ω j w := by
  obtain ⟨-, -, hp, -⟩ := hE.1 ω j w hw
  obtain ⟨h0, h1⟩ := hE.2 ω j w hw
  rcases Nat.eq_zero_or_pos (E.edges ω j w) with hn | hn
  · refine ⟨w, hw, ?_, ?_, Subset.rfl, le_rfl⟩
    · rw [h0 hn u, dist_self]; exact hε
    · rw [h0 hn 1, h0 hn v, dist_self]; exact hε
  obtain ⟨t, ht, t0, t1, hvt, hr⟩ := h1 hn
  obtain ⟨a, ha⟩ := P546.mem_block t0 t1 u
  obtain ⟨b, hb⟩ := P546.mem_block t0 t1 v
  have hab : a.val ≤ b.val := by
    by_contra hc
    have h2 : t b.succ ≤ t a.castSucc := ht (Fin.le_def.2 (by simp; omega))
    exact absurd (huv.trans_le (hb.2.trans (h2.trans ha.1))) (lt_irrefl _)
  have key : ∀ (e : Fin (E.edges ω j w)) (s s' : unitInterval), s ∈ Icc (t e.castSucc) (t e.succ) →
      s' ∈ Icc (t e.castSucc) (t e.succ) → E.draw ω j w s' ∈ A ∪ B →
      dist (E.draw ω j w s) (E.draw ω j w s') ≤ ε := by
    intro e s s' hs hs' hm
    have h3 : range (E.draw ω j (E.part j w e.val (e.val + 1))) = E.draw ω j w '' Icc (t e.castSucc) (t e.succ) :=
      hr e.castSucc e.succ (Fin.castSucc_lt_succ).le
    obtain ⟨p, hp1⟩ : E.draw ω j w s ∈ range (E.draw ω j (E.part j w e.val (e.val + 1))) := h3 ▸ mem_image_of_mem _ hs
    have h4 : E.draw ω j w s' ∈ range (E.draw ω j (E.part j w e.val (e.val + 1))) := h3 ▸ mem_image_of_mem _ hs'
    obtain ⟨p', hp2⟩ := h4
    rw [← hp1, ← hp2]
    exact hA e.val e.2 ⟨_, ⟨p', rfl⟩, hp2 ▸ hm⟩ p p'
  obtain ⟨g1, g2, g3, g4, g5⟩ := hp a.val (b.val + 1) (by omega) b.2
  refine ⟨_, g1, ?_, ?_, g5, ?_⟩
  · rw [g3, show E.vertex ω j w a.val = _ from hvt a.castSucc]
    exact key a _ u ⟨le_rfl, ha.1.trans ha.2⟩ ha (Or.inl hu)
  · rw [g4, show E.vertex ω j w (b.val + 1) = _ from hvt b.succ]
    exact key b _ v ⟨hb.1.trans hb.2, le_rfl⟩ hb (Or.inr hv)
  · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (hpu j).le)
    rw [g2]
    exact_mod_cast (by omega : b.val + 1 - a.val ≤ E.edges ω j w)

/-- A walk which a two-port test reads inside the chart is available. -/
theorem available_of {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart} (hw : w.Valid x)
    (h : ∀ t : unitInterval, walkPoint x w t ∈ range (P502.chartEmbedding q)) : walkAvailable x w q :=
  ⟨hw, (P502.draws_iff x w q).2 ⟨(P502.walkPoint_continuous_iff x w).2
    ((P502.liftWalk_continuous x w hw).comp continuous_subtype_val), range_subset_iff.2 h⟩⟩

theorem attainable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ω : Ω} {ξ : ℝ} {i : ℤ}
    (hE : OrderedWalkLaws (x.passage ξ i)) (hpu : (x.passage ξ i).PositiveUnits)
    (hmesh : LocalEdgeMesh (x.passage ξ i) ω)
    (hlim : ∀ q k, Tendsto (fun j => (x.observations ξ i ω).value j q k) atTop
      (𝓝 (liminf (fun j => (x.observations ξ i ω).value j q k) atTop))) :
    ClosedAttainability (x.passage ξ i) ω := by
  intro K a b t hK ha hb hbud V hV hKV ε η hε hη
  let c := P502.chartEmbedding prototypeChart
  have hc : IsOpenEmbedding c := P502.chartEmbedding_open prototypeChart
  have hε2 : (0 : ℝ) < ε / 2 := by have : (0 : ℝ) < ε := hε; positivity
  obtain ⟨A, hA, haA, hAs⟩ := P546.exists_between_compact (isCompact_singleton (x := a))
    (Metric.isOpen_ball (x := a) (ε := (ε : ℝ) / 2)) (singleton_subset_iff.2 (Metric.mem_ball_self hε2))
  obtain ⟨B, hB, hbB, hBs⟩ := P546.exists_between_compact (isCompact_singleton (x := b))
    (Metric.isOpen_ball (x := b) (ε := (ε : ℝ) / 2)) (singleton_subset_iff.2 (Metric.mem_ball_self hε2))
  obtain ⟨c₀, k₀, h0, h0'⟩ := P571.exists_code (isCompact_singleton (x := c a))
    (hc.isOpenMap _ isOpen_interior) (singleton_subset_iff.2 (mem_image_of_mem c (haA rfl)))
  obtain ⟨c₁, k₁, h1, h1'⟩ := P571.exists_code (isCompact_singleton (x := c b))
    (hc.isOpenMap _ isOpen_interior) (singleton_subset_iff.2 (mem_image_of_mem c (hbB rfl)))
  obtain ⟨c₂, k₂, h2, h2'⟩ := P571.exists_code (hK.image hc.continuous) (hc.isOpenMap _ hV) (image_mono hKV)
  let k := max k₀ (max k₁ k₂)
  have hk0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  replace h0 := h0.trans (P571.region_mono c₀ hk0)
  replace h1 := h1.trans (P571.region_mono c₁ hk0)
  replace h2 := h2.trans (P571.region_mono c₂ hk0)
  replace h0' := h0' k (le_max_left _ _)
  replace h1' := h1' k ((le_max_left _ _).trans (le_max_right _ _))
  replace h2' := h2' k ((le_max_right _ _).trans (le_max_right _ _))
  let q := P571.portTest c₀ c₁ c₂
  have hη' : (η : ℝ≥0∞) ≠ 0 := by exact_mod_cast hη.ne'
  have hhalf : (t : ℝ≥0∞) < t + η / 2 :=
    ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.half_pos hη').ne'
  -- the limit value of the test is at most t + η/2
  have hle : liminf (fun j => (x.observations ξ i ω).value j q k) atTop ≤ t + η / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hlt := hbud.trans_lt hhalf
    unfold lowerProtectedBudget at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨r, w, ⟨hr, -, -, -, hav, hw0, hw1, hwV⟩, hlt⟩ := hlt
    have hfr := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have e1 := hr.tendsto_atTop.eventually ((hlim q k).eventually (lt_mem_nhds hcon))
    have e2 := (hc.continuous.tendsto a |>.comp hw0).eventually
      ((P571.region_open c₀ _).mem_nhds (h0 rfl))
    have e3 := (hc.continuous.tendsto b |>.comp hw1).eventually
      ((P571.region_open c₁ _).mem_nhds (h1 rfl))
    have e4 := hwV _ ((P571.region_open c₂ (1 / ((k : ℝ) + 1))).preimage hc.continuous)
      fun z hz => h2 (mem_image_of_mem c hz)
    obtain ⟨n, h5, h6, h7, h8, h9⟩ := (hfr.and_eventually (e1.and (e2.and (e3.and e4)))).exists
    have hav' : walkAvailable (x.finite i (r n) ω).2.1 (w n) prototypeChart := hav n
    have hread : (w n) ∈ (x.observations ξ i ω).test (r n) q k := by
      refine ⟨hav'.1, reads_of ?_ ?_ fun s hs => ?_⟩
      · have := draw_point hav' 0
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl] at this
        rw [← this]; exact h7
      · have := draw_point hav' 1
        rw [show ((1 : unitInterval) : ℝ) = 1 from rfl] at this
        rw [← this]; exact h8
      · rw [show walkPoint (x.finite i (r n) ω).2.1 (w n) s = _ from (draw_point hav' ⟨s, hs⟩).symm]
        exact h9 (mem_range_self _)
    have h10 : (x.observations ξ i ω).value (r n) q k ≤ (x.passage ξ i).cost ω (r n) (w n) :=
      iInf_le (fun w : (x.observations ξ i ω).test (r n) q k => (x.observations ξ i ω).cost (r n) q w.val) ⟨w n, hread⟩
    exact lt_irrefl _ (h6.trans (h10.trans_lt h5))
  have hlt : liminf (fun j => (x.observations ξ i ω).value j q k) atTop < t + η :=
    hle.trans_lt (ENNReal.add_lt_add_left ENNReal.coe_ne_top (ENNReal.half_lt_self hη' ENNReal.coe_ne_top))
  filter_upwards [(hlim q k).eventually (gt_mem_nhds hlt), hmesh (A ∪ B) (hA.union hB) (ε / 2) hε2] with j hj hm
  obtain ⟨⟨w, hwv, hwr⟩, hwc⟩ := iInf_lt_iff.1 hj
  obtain ⟨u, v, huv, hu, hv, hall⟩ := of_reads hwr
  have hav : walkAvailable (x.finite i j ω).2.1 w prototypeChart :=
    available_of hwv fun s => image_subset_range _ _ (h2' (hall s))
  have back : ∀ {S : Set prototypeChart.1} {s : unitInterval}, walkPoint (x.finite i j ω).2.1 w s ∈ c '' S →
      walkDraw (x.finite i j ω).2.1 w prototypeChart s ∈ S := by
    rintro S s ⟨z, hz, hzs⟩
    exact hc.injective (hzs.trans (draw_point hav s).symm) ▸ hz
  have huA := interior_subset (back (h0' hu))
  have hvB := interior_subset (back (h1' hv))
  obtain ⟨w', g1, g2, g3, g4, g5⟩ := trim hE hpu (ω := ω) (j := j) (w := w) hav hε2.le (hm w hav) huv huA hvB
  refine ⟨w', g1, ?_, ?_, g4.trans ?_, g5.trans hwc.le⟩
  · have := Metric.mem_ball.1 (hAs huA)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt g2 this).trans_eq (add_halves _))
  · have := Metric.mem_ball.1 (hBs hvB)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt g3 this).trans_eq (add_halves _))
  · rintro _ ⟨s, rfl⟩
    exact back (h2' (hall s))

theorem Gap1_of : CriticalFK.P546.Gap1 := by
  intro Ω _ x hx ξ
  have hE := fun i => (P546.splicing P502.PrimalReaders_of x ξ i).1
  have hae := hx.2.2.2.2.2.2.2.2.1
  have hlim := hx.2.2.2.2.2.2.2.2.2.2 ξ
  filter_upwards [hae, hlim] with ω h1 h2 i
  have hm := local_mesh (ξ := ξ) (hE i) (h1 i).2.2
  exact ⟨hm, attainable (hE i) (P546.units hx ξ i) hm (h2 i)⟩

end CriticalFK.P1743

#print axioms CriticalFK.P1743.Gap1_of
