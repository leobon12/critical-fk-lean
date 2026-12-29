import CriticalFK.P570Tests
import CriticalFK.P570Area
import CriticalFK.P520Walk
import CriticalFK.P369Budgets

/-! P570: the upper comparison is a statement about the limits of the countably many tested minimal costs. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- A curve of the chart, read on the sphere, with constant ends outside of [0,1]. -/
def read (q : WalkChart) (γ : C(unitInterval, q.1)) (s : ℝ) : ST1.Sphere :=
  P502.chartEmbedding q (IccExtend zero_le_one γ s)

theorem visits_congr {m : ℕ} {A B : ℕ → Set ST1.Sphere} {C : Set ST1.Sphere} {f g : ℝ → ST1.Sphere}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f s = g s) (hf : Visits m A B C f) : Visits m A B C g := by
  obtain ⟨v, h1, h2, h3, h4⟩ := hf
  refine ⟨v, h1, fun i hi => ⟨(h2 i hi).1, h _ (h2 i hi).1 ▸ (h2 i hi).2⟩, fun s hs => h s hs ▸ h3 s hs,
    fun i hi s hs => ?_⟩
  exact h s ⟨(h2 i hi.le).1.1.trans hs.1, hs.2.trans (h2 (i + 1) hi).1.2⟩ ▸ h4 i hi s hs

/-- An open instruction which says the same as a test. -/
theorem exists_instruction {q : WalkChart} {m : ℕ} {A B : ℕ → Set ST1.Sphere} {C : Set ST1.Sphere}
    (hA : ∀ i, IsOpen (A i)) (hB : ∀ i, IsOpen (B i)) (hC : IsOpen C) {γ : C(unitInterval, q.1)}
    (h : Visits m A B C (read q γ)) : ∃ p : S17.PortInstruction q.1, p.IsOpen ∧ S17.Follows p γ ∧
      ∀ γ', S17.Follows p γ' → Visits m A B C (read q γ') := by
  have he := (P502.chartEmbedding_open q).continuous
  let p : S17.PortInstruction q.1 := ⟨m + 2,
    fun i => if 1 ≤ i.val ∧ i.val ≤ m + 1 then P502.chartEmbedding q ⁻¹' A (i.val - 1) else univ,
    fun i => P502.chartEmbedding q ⁻¹' C ∩
      if 1 ≤ i.val ∧ i.val ≤ m then P502.chartEmbedding q ⁻¹' B (i.val - 1) else univ⟩
  have hp : p.IsOpen := by
    refine ⟨fun i => ?_, fun i => (hC.preimage he).inter ?_⟩
    · dsimp only [p]
      split_ifs
      exacts [(hA _).preimage he, isOpen_univ]
    · split_ifs
      exacts [(hB _).preimage he, isOpen_univ]
  refine ⟨p, hp, ?_, fun γ' h' => ?_⟩
  · obtain ⟨v, h1, h2, h3, h4⟩ := h
    let g : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ m + 1 then v (i - 1) else 1
    have g1 (i : ℕ) (a : 1 ≤ i) (b : i ≤ m + 1) : g i = v (i - 1) := by
      simp only [g, show i ≠ 0 by omega, b, ite_true, ite_false]
    have hg (i : ℕ) : g i ∈ Icc (0 : ℝ) 1 := by
      simp only [g]
      split_ifs with a b
      exacts [⟨le_rfl, zero_le_one⟩, (h2 _ (by omega)).1, ⟨zero_le_one, le_rfl⟩]
    have hgm (i j : ℕ) (hij : i ≤ j) : g i ≤ g j := by
      by_cases a : i = 0
      · rw [show g i = 0 by simp [g, a]]
        exact (hg j).1
      by_cases b : j ≤ m + 1
      · rw [g1 i (by omega) (by omega), g1 j (by omega) b]
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (step_lt h1 (show i - 1 < j - 1 by omega) (by omega)).le
      · rw [show g j = 1 by simp only [g, b, show j ≠ 0 by omega, ite_false]]
        exact (hg i).2
    have hr (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : read q γ s = P502.chartEmbedding q (γ ⟨s, hs⟩) := by
      rw [read, IccExtend_of_mem _ _ hs]
    refine ⟨fun i => ⟨g i.val, hg i.val⟩, fun i j hij => hgm _ _ hij, Subtype.ext (by simp [g]),
      Subtype.ext (by simp [g, p]), fun i => ?_, fun i s hs => ⟨?_, ?_⟩⟩
    · dsimp only [p]
      split_ifs with a
      · have := (h2 (i.val - 1) (by omega)).2
        rw [← g1 i.val a.1 a.2, hr _ (hg _)] at this
        exact this
      · trivial
    · have := h3 s s.2
      rwa [hr _ s.2] at this
    · split_ifs with a
      · have hs1 : g i.val ≤ s := hs.1
        have hs2 : (s : ℝ) ≤ g (i.val + 1) := hs.2
        rw [g1 _ a.1 (by omega)] at hs1
        rw [g1 _ (by omega) (by omega)] at hs2
        have := h4 (i.val - 1) (by omega) s ⟨hs1, by
          rwa [show i.val - 1 + 1 = i.val + 1 - 1 by omega]⟩
        rwa [hr _ s.2] at this
      · trivial
  · obtain ⟨v, h1, h2, h3⟩ := strict_visits hp h'
    obtain ⟨t, -, t0, t1, -, ht⟩ := h'
    refine ⟨fun i => v (i + 1), fun i hi => h1 (i + 1) (show i + 1 < m + 2 by omega), fun i hi => ?_,
      fun s hs => ?_, fun i hi s hs => ?_⟩
    · obtain ⟨a, b⟩ := h2 (i + 1) (show i + 1 < m + 2 + 1 by omega)
      dsimp only [p] at b
      rw [ite_eq_left (by constructor <;> omega)] at b
      exact ⟨a, b⟩
    · obtain ⟨i, hi⟩ := in_block (show 0 < p.segments from Nat.succ_pos _) t0 t1 ⟨s, hs⟩
      have := (ht i _ hi).1
      rw [read, IccExtend_of_mem _ _ hs]
      exact this
    · have := (h3 (i + 1) (show i + 1 < m + 2 by omega) s hs).2
      dsimp only at this
      rw [ite_eq_left (by constructor <;> omega)] at this
      exact this

variable {Ω : Type} [MeasurableSpace Ω]

theorem value_le {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {j q k : ℕ} {w : WalkCode}
    (h1 : w.Valid (x.finite i j ω).2.1) (h2 : (tests q k).Reads (walkPoint (x.finite i j ω).2.1 w)) :
    (x.observations ξ i ω).value j q k ≤ (x.passage ξ i).cost ω j w :=
  iInf_le (fun w : (x.observations ξ i ω).test j q k => (x.observations ξ i ω).cost j q w.val) ⟨w, h1, h2⟩

theorem lt_value {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {j q k : ℕ} {b : ℝ≥0∞}
    (h : (x.observations ξ i ω).value j q k < b) : ∃ w : WalkCode, w.Valid (x.finite i j ω).2.1 ∧
      (tests q k).Reads (walkPoint (x.finite i j ω).2.1 w) ∧ (x.passage ξ i).cost ω j w < b := by
  obtain ⟨⟨w, h1, h2⟩, h3⟩ := iInf_lt_iff.1 h
  exact ⟨w, h1, h2, h3⟩

theorem cost_mono {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) (ξ : ℝ) (i : ℤ) (ω : Ω) (j : ℕ)
    {w w' : WalkCode} (h : w'.steps.length ≤ w.steps.length) :
    (x.passage ξ i).cost ω j w' ≤ (x.passage ξ i).cost ω j w := by
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast h) ?_)
  exact mul_nonneg (hx j).le (Real.rpow_nonneg zero_le_two _)

/-- The drawing of an available walk is the walk. -/
theorem read_draw {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart} (h : walkAvailable x w q)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : read q (walkDraw x w q) s = walkPoint x w s := by
  rw [read, IccExtend_of_mem _ _ hs, P502.walkDraw_embedded, dite_eq_left h.2]

/-- A valid walk whose points stay in the chart is available. -/
theorem available_of {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart} (h : w.Valid x)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, walkPoint x w s ∈ range (P502.chartEmbedding q)) : walkAvailable x w q := by
  refine ⟨h, (P502.draws_iff x w q).2 ⟨(P502.walkPoint_continuous_iff x w).2
    ((P502.liftWalk_continuous x w h).comp continuous_subtype_val), ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  exact hr t t.2

/-- The upper comparison in terms of the limits v of the tested costs. -/
def UpperValues (q : WalkChart) (d : P02.Distance q.1) (C : ℝ≥0) (v : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (m : ℕ) (A B : ℕ → RegionCode) (D : RegionCode) (k : ℕ) (γ : C(unitInterval, q.1)),
    (∃ s t, γ s ≠ γ t) → P02.curveLength d γ < ∞ → (tests (visitTest m A B D) k).Accepts (read q γ) →
      v (visitTest m A B D) k ≤ (C : ℝ≥0∞) * P02.curveLength d γ

theorem upperAt_iff {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {i : ℤ} {ω : Ω}
    (hn : x.NormalizedComparison i ω) {v : ℕ → ℕ → ℝ≥0∞}
    (hv : ∀ q k, Tendsto (fun j => (x.observations ξ i ω).value j q k) atTop (𝓝 (v q k)))
    (d : P02.Distance prototypeChart.1) (C : ℝ≥0) :
    S17.UpperAt (x.passage ξ i) d C ω ↔ UpperValues prototypeChart d C v := by
  constructor
  · intro h m A B D k γ h1 h2 h3
    obtain ⟨p, hp, hpγ, hpv⟩ := exists_instruction (fun _ => P571.region_open _ _) (fun _ => P571.region_open _ _)
      (P571.region_open _ _) ((accepts_iff m A B D k _).1 h3)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    refine le_of_tendsto (hv _ k) ?_
    filter_upwards [h γ h1 h2 p (P368.strictly_of_follows hp hpγ) ε hε] with j ⟨w, hw1, hw2, hw3⟩
    refine (value_le hw1.1 ((reads_iff m A B D k _).2 ((accepts_iff m A B D k _).2 ?_))).trans hw3
    exact visits_congr (fun s hs => read_draw hw1 hs) (hpv _ hw2)
  · intro h γ h1 h2 p hp ε hε
    have hop := hp.1
    have hf := P368.follows_of_strictly hp
    have hm : 0 < p.segments := by
      rcases Nat.eq_zero_or_pos p.segments with h0 | h0
      · obtain ⟨t, -, t0, t1, -⟩ := hf
        have : (Fin.last p.segments) = 0 := Fin.ext h0
        rw [this, t0] at t1
        exact absurd (congrArg Subtype.val t1) (by norm_num)
      · exact h0
    obtain ⟨u, u1, u2, u3⟩ := strict_visits hop hf
    have hem := P502.chartEmbedding_open prototypeChart
    have hcont : Continuous (read prototypeChart γ) :=
      hem.continuous.comp (γ.continuous.Icc_extend')
    choose A hA hA' using fun l : Fin (p.segments + 1) => code_margin
      (isCompact_singleton (x := read prototypeChart γ (u l.val))) (hem.isOpenMap _ (hop.1 l))
      (singleton_subset_iff.2 ⟨_, (u2 l.val l.2).2, rfl⟩)
    choose B hB hB' using fun l : Fin p.segments => code_margin
      ((isCompact_Icc (a := u l.val) (b := u (l.val + 1))).image hcont) (hem.isOpenMap _ (hop.2 l))
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨_, u3 l.val l.2 s hs, rfl⟩)
    obtain ⟨D, hD, -⟩ := code_margin ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcont) isOpen_univ
      (subset_univ _)
    obtain ⟨k, hkA, hkB⟩ := ((eventually_all.2 hA').and (eventually_all.2 hB')).exists
    let A' : ℕ → RegionCode := fun l => if hl : l < p.segments + 1 then A ⟨l, hl⟩ else []
    let B' : ℕ → RegionCode := fun l => if hl : l < p.segments then B ⟨l, hl⟩ else []
    have eA (l : Fin (p.segments + 1)) : A' l.val = A l := by simp only [A', l.2, dite_true]
    have eB (l : Fin p.segments) : B' l.val = B l := by simp only [B', l.2, dite_true]
    have hs0 := (slack_pos k).le
    have hval := h p.segments A' B' D k γ h1 h2 ((accepts_iff _ A' B' D k _).2 ⟨u, u1,
      fun l hl => ⟨(u2 l (by omega)).1, ?_⟩, fun s hs => P571.region_mono _ hs0 (hD ⟨s, hs, rfl⟩),
      fun l hl s hs => ?_⟩)
    rotate_left
    · change _ ∈ region (A' l) (slack k)
      rw [show A' l = A ⟨l, by omega⟩ from eA ⟨l, by omega⟩]
      exact P571.region_mono _ hs0 (hA ⟨l, by omega⟩ rfl)
    · change _ ∈ region (B' l) (slack k)
      rw [show B' l = B ⟨l, hl⟩ from eB ⟨l, hl⟩]
      exact P571.region_mono _ hs0 (hB ⟨l, hl⟩ ⟨s, hs, rfl⟩)
    have hlt : v (visitTest p.segments A' B' D) k < (C : ℝ≥0∞) * P02.curveLength d γ + ε :=
      hval.trans_lt (ENNReal.lt_add_right (ENNReal.mul_lt_top ENNReal.coe_lt_top h2).ne
        (ENNReal.coe_ne_zero.2 hε.ne'))
    filter_upwards [(hv _ k).eventually (gt_mem_nhds hlt), fine_eventually hn (slack_pos k)] with j hj hfine
    obtain ⟨w, w1, w2, w3⟩ := lt_value hj
    obtain ⟨τ, τ1, τ2, -, τ4⟩ := (accepts_iff _ A' B' D k _).1 w2.1
    obtain ⟨w', a1, a2, σ, s1, s2, s3, s4, s5⟩ := subwalk w1 (slack_pos k) hfine hm
      (τ := fun l => τ l.val) (fun a b hab => (hab.eq_or_lt).elim (fun h => h ▸ le_rfl)
        fun h => (step_lt τ1 h (Nat.lt_succ_iff.1 b.2)).le) (fun l => (τ2 l.val (Nat.lt_succ_iff.1 l.2)).1)
    have s01 (l) : σ l ∈ Icc (0 : ℝ) 1 := ⟨s2 ▸ s1 (Fin.zero_le l), s3 ▸ s1 (Fin.le_last l)⟩
    have htube (l : Fin p.segments) (s : ℝ) (hs : s ∈ Icc (σ l.castSucc) (σ l.succ)) :
        walkPoint (x.finite i j ω).2.1 w' s ∈ P502.chartEmbedding prototypeChart '' p.tube l := by
      obtain ⟨t, ht, hd⟩ := s5 l s hs
      have : walkPoint (x.finite i j ω).2.1 w t ∈ region (B' l.val) (slack k) := τ4 l.val l.2 t ht
      rw [eB] at this
      exact hkB l _ this _ hd
    have hport (l : Fin (p.segments + 1)) :
        walkPoint (x.finite i j ω).2.1 w' (σ l) ∈ P502.chartEmbedding prototypeChart '' p.port l := by
      have : walkPoint (x.finite i j ω).2.1 w (τ l.val) ∈ region (A' l.val) (slack k) :=
        (τ2 l.val (Nat.lt_succ_iff.1 l.2)).2
      rw [eA] at this
      exact hkA l _ this _ (s4 l)
    have hav : walkAvailable (x.finite i j ω).2.1 w' prototypeChart := by
      refine available_of a1 fun s hs => ?_
      obtain ⟨l, hl⟩ := in_block hm (t := fun l => ⟨σ l, s01 l⟩) (Subtype.ext s2) (Subtype.ext s3) ⟨s, hs⟩
      exact image_subset_range _ _ (htube l s hl)
    have hdraw (s : unitInterval) : P502.chartEmbedding prototypeChart
        (walkDraw (x.finite i j ω).2.1 w' prototypeChart s) = walkPoint (x.finite i j ω).2.1 w' s := by
      rw [P502.walkDraw_embedded, dite_eq_left hav.2]
    refine ⟨w', hav, ⟨fun l => ⟨σ l, s01 l⟩, fun a b hab => s1 hab, Subtype.ext s2, Subtype.ext s3,
      fun l => ?_, fun l s hs => ?_⟩, (cost_mono hx ξ i ω j a2).trans w3.le⟩
    · obtain ⟨z, hz, he⟩ := hport l
      rw [← hdraw ⟨σ l, s01 l⟩] at he
      exact hem.injective he ▸ hz
    · obtain ⟨z, hz, he⟩ := htube l s hs
      rw [← hdraw s] at he
      exact hem.injective he ▸ hz

end CriticalFK.P570

#print axioms CriticalFK.P570.upperAt_iff
