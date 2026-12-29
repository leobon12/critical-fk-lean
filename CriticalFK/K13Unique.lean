import CriticalFK.K13Same

/-! K13, test (A), the part without measurability: **one exploration shows only one tree.** The visits of all addresses are determined by the
data (`tour_unique`), and tree and places of the cells by the visits (`realizes_unique`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

theorem circle_mem_closure {z : ℂ} (h : z ∈ S04.boundaryCircle) : z ∈ closure IGBlueprint.D := by
  have h1 : ‖z‖ = 1 := h
  have h2 : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := by
    change closure (Metric.ball (0 : ℂ) 1) = _
    exact closure_ball 0 one_ne_zero
  rw [h2, mem_closedBall_zero_iff]; exact h1.le

variable {σ : Slice}

theorem enters_unique {V W : Visit} {n : ℕ} {p u : Bool} {z : Sph} (hn : InjOn (quantum σ n).embed (closure IGBlueprint.D))
    (h : V.Enters σ n p u z) (h' : W.Enters σ n p u z) : V = W := by
  have ht : V.touch = W.touch :=
    hn (circle_mem_closure h.circle) (circle_mem_closure h'.circle) (h.touch.trans h'.touch.symm)
  cases V; cases W
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,-,-⟩ := h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,-,-⟩ := h'
  simp only at a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 ht
  subst a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 ht
  subst b7
  rfl

theorem names_unique {R : Set Sph} {p : Bool} {n m : ℕ} (h : Names σ R p n) (h' : Names σ R p m) : n = m := by
  rcases lt_trichotomy n m with hl | hl | hl
  · exact absurd h.1 (h'.2 n hl)
  · exact hl
  · exact absurd h'.1 (h.2 m hl)

theorem cut_unique {V : Visit} {i : ℕ} {j k : ℝ≥0 × S07.Side} (h : V.Cut σ i j) (h' : V.Cut σ i k) : j = k := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨g1,g2,g3⟩ := h'
  rcases lt_trichotomy (V.size σ j) (V.size σ k) with hl | hl | hl
  · exfalso
    have hs : {l | V.Later σ l ∧ V.size σ k < V.size σ l} ⊂ {l | V.Later σ l ∧ V.size σ j < V.size σ l} := by
      refine ⟨fun l hl' => ⟨hl'.1,hl.trans hl'.2⟩,fun hs => ?_⟩
      exact lt_irrefl _ (hs ⟨g1,hl⟩).2
    have hf : {l | V.Later σ l ∧ V.size σ k < V.size σ l}.Finite :=
      Set.finite_of_encard_eq_coe g2
    have := hf.encard_lt_encard hs
    rw [h2, g2] at this
    exact lt_irrefl _ this
  · exact g3 j h1 hl
  · exfalso
    have hs : {l | V.Later σ l ∧ V.size σ j < V.size σ l} ⊂ {l | V.Later σ l ∧ V.size σ k < V.size σ l} := by
      refine ⟨fun l hl' => ⟨hl'.1,hl.trans hl'.2⟩,fun hs => ?_⟩
      exact lt_irrefl _ (hs ⟨h1,hl⟩).2
    have hf : {l | V.Later σ l ∧ V.size σ j < V.size σ l}.Finite :=
      Set.finite_of_encard_eq_coe h2
    have := hf.encard_lt_encard hs
    rw [h2, g2] at this
    exact lt_irrefl _ this

/-- All charts which a tour uses are injective up to the rim. -/
def GoodCharts (σ : Slice) : Prop := ∀ n, Met σ n → InjOn (quantum σ n).embed (closure IGBlueprint.D)

theorem child_unique (hσ : GoodCharts σ) {V W W' : Visit} {j : ℝ≥0 × S07.Side} (h : Child σ V j W) (h' : Child σ V j W') : W = W' := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨c',hc',h'⟩ := h'
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  dsimp only at h h'
  split_ifs at h h' with h1 h2
  · obtain ⟨n,hn,he⟩ := h
    obtain ⟨m,hm,he'⟩ := h'
    obtain rfl := names_unique hn hm
    exact enters_unique (hσ n hn.1.1) he he'
  · exact h.trans h'.symm
  · obtain ⟨n,hn,he⟩ := h
    obtain ⟨m,hm,he'⟩ := h'
    obtain rfl := names_unique hn hm
    exact enters_unique (hσ n hn.1.1) he he'

/-- Every address is a root or a child. -/
theorem address_cases (P : S12.Address → Prop) (h0 : P []) (h1 : P [0]) (hk : ∀ a i, P a → P (kid a i)) : ∀ a, P a := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact h0
  | append_singleton a i ih =>
    by_cases ha : a = []
    · subst ha
      cases i with
      | zero => exact h1
      | succ i => exact hk [] i h0
    · have := hk a i ih
      rwa [kid, below', ite_eq_right ha] at this

/-- **The visits are determined by the exploration.** -/
theorem tour_unique {D : Data} (hD : GoodCharts D.1) {V W : S12.Address → Visit} (h : IsTour D V) (h' : IsTour D W) : V = W := by
  funext a
  refine address_cases (fun a => V a = W a) ?_ ?_ ?_ a
  · exact enters_unique (hD _ (h.roots true).1) h.blue h'.blue
  · exact enters_unique (hD _ (h.roots false).1) h.red h'.red
  · intro a i e
    obtain ⟨j,hj,hc⟩ := h.children a i
    obtain ⟨k,hk,hc'⟩ := h'.children a i
    rw [← e] at hk hc'
    obtain rfl := cut_unique hj hk
    exact child_unique hD hc hc'

/-- **The node is determined by its visit.** -/
theorem shows_unique {V : Visit} {a : S12.Address} {p p' : S12.PrimaryNode} (h : V.Shows σ a p) (h' : V.Shows σ a p') : p = p' := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := p
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := p'
  have e1 : p1 = q1 := h.birth.trans h'.birth.symm
  have e2 : (p2,p3) = (q2,q3) := h.sign.trans h'.sign.symm
  have e4 : p4 = q4 := h.source.trans h'.source.symm
  have e5 : p5 = q5 := h.life.trans h'.life.symm
  have e6 : p6 = q6 := h.area.trans h'.area.symm
  have e7 : p7 = q7 := by
    refine GMCTilings.CadlagPath.ext (funext fun t => ?_)
    ext k
    fin_cases k
    · exact (h.sides t).1.trans (h'.sides t).1.symm
    · exact (h.sides t).2.trans (h'.sides t).2.symm
  have e8 : p8 = q8 := funext fun i => (h.labels i).trans (h'.labels i).symm
  have e9 : p9 = q9 := funext fun i => (h.order i).trans (h'.order i).symm
  obtain ⟨e2,e3⟩ := Prod.mk.inj e2
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  rfl

/-- What `I01.viewOf .marks` shows of the tree: the tree with its labels, and the places of the cells in the chart `marks`. -/
def treePart (v : Input) : S12.PrimaryInput × (S12.Address → ℕ → Bool) :=
  (v.1,fun a i => decide (frame v.2.1.1.1 '' placed v a ∩ ballUnion i).Nonempty)

theorem treePart_eq (v : Input) : treePart v = (I01.viewOf .marks v).2 := rfl

/-- **One exploration shows only one tree**, with the same places in the chart `marks`. -/
theorem realizes_unique {v w : Input} {D : Data} (h : Realizes v D) (h' : Realizes w D) : treePart v = treePart w := by
  obtain ⟨-,-,hc,V,hV,hs⟩ := h
  obtain ⟨-,-,-,W,hW,hs'⟩ := h'
  obtain rfl : V = W := tour_unique (fun n hn => (hc n hn).2.1) hV hW
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun i => ?_)
  · obtain ⟨⟨p,hp,hp'⟩,-⟩ := hs a
    obtain ⟨⟨q,hq,hq'⟩,-⟩ := hs' a
    obtain rfl := shows_unique hp' hq'
    unfold nodeAt at hp hq
    change v.1 a = w.1 a
    cases h1 : v.1 a with
    | inl u => rw [h1] at hp; cases hp
    | inr r =>
      cases h2 : w.1 a with
      | inl u => rw [h2] at hq; cases hq
      | inr s => rw [h1] at hp; rw [h2] at hq; cases hp; cases hq; rfl
  · change decide (frame v.2.1.1.1 '' placed v a ∩ ballUnion i).Nonempty = decide (frame w.2.1.1.1 '' placed w a ∩ ballUnion i).Nonempty
    rw [(hs a).2.2, (hs' a).2.2]

end CriticalFK.K13
#print axioms CriticalFK.K13.realizes_unique
