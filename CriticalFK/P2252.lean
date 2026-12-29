import CriticalFK.P2252Outer
import CriticalFK.P2179Plan
import CriticalFK.P2082
import CriticalFK.P2148Rings

/-! P2252: **`P2179.Gap5`**: rings do not touch, and one ring is a simple loop. `side_path`: the limit of the part of a side of a ring between two numbers is the arc of the loop between the corresponding fractions (inner sides and the two central rims:
`P2232`; outer sides: `P2252Outer`). Then: two loops which meet are equal (`P2148.touch_one`), and the path is injective on the open interval (`P2082.ring_once`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2252
open I01 P598 P2067 P2114
open P1480 (turnTo)
open P2036 (nd)
open P1645 (ix)
open P1867 (Seen)
open P2179 (Sides size Ring ringRim Loops OuterAt)
open P2082 (Good loop)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

theorem kid_inj {a b : S12.Address} {i k : ℕ} (h : kid a i = kid b k) : a = b ∧ i = k := P2148.kid_two h

theorem own_side {g d : S12.Address} (h : Sides (surfaceInput y ω) g d) : P2137.Own (y.primary.limit ω).tree g := by
  rcases h with ⟨h, -⟩ | ⟨-, -, h, -⟩
  exacts [.inl h, .inr (.inr h)]

/-- A positive address which is no root is born. -/
theorem kid_ex (S : P1860.Fit y ω) {g : S12.Address} (h0 : g ≠ []) (h1 : g ≠ [0]) (hs : P1823.SignAt (surfaceInput y ω).1 g) :
    ∃ a i s τ, g = kid a i ∧ Kid (surfaceInput y ω) a i s τ true (perimOf (nd (surfaceInput y ω) g)) := by
  have F := P2066.facts_of S
  rcases P1311.address_cases g with rfl | rfl | ⟨a, i, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl h1
  obtain ⟨τ, t1, t2⟩ := F.tree.kid a i
  obtain ⟨k, hk⟩ := F.born_of t1 t2
  have e : kid a i = P873.child a i := P1860.kid_child a i
  obtain ⟨s, rfl⟩ : ∃ s, ix s = k := by fin_cases k; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
  refine ⟨a, i, s, τ, e.symm, hk, _, by rw [e]; exact F.node_at _, ?_, rfl⟩
  unfold P1823.SignAt at hs
  rw [F.tree.node] at hs
  exact hs

/-- **The part of a side of a ring between two numbers is an arc of its loop.** -/
theorem side_path (S : P1860.Fit y ω) (S' : Seen y.primary ω) (G : Good (surfaceInput y ω,D) V) {g d : S12.Address} (hs : Sides (surfaceInput y ω) g d) :
    ∃ t : Bool, ∀ u w : ℝ, 0 < u → u < w → w < size (surfaceInput y ω) g d →
      ringRim y ω g d u w = (fun r => ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d))) '' Icc u w := by
  have F := P2066.facts_of S
  have T := G.tour
  have hP := S.sam.fine.base.scale
  have hc : Continuous (ringPath (surfaceInput y ω) D V g) := P2148.ring_cont G (P2082.own_positive G (own_side hs))
  -- the general step
  have go : ∀ (t : Bool) (R : ℕ → ℕ → ℕ → Prop), (∀ j x ℓ, Ring y ω j g d x ℓ ↔ R j x ℓ) →
      (∀ r, 0 < r → r < size (surfaceInput y ω) g d → Near y ω R r (ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d)))) →
      (∀ u w : ℝ, 0 < u → w < size (surfaceInput y ω) g d → Filled y ω R u w) →
      ∃ t : Bool, ∀ u w : ℝ, 0 < u → u < w → w < size (surfaceInput y ω) g d →
        ringRim y ω g d u w = (fun r => ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d))) '' Icc u w := by
    intro t R hR h1 h2
    refine ⟨t, fun u w a1 a2 a3 => ?_⟩
    have hf : Continuous fun r => ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d)) := by
      refine hc.comp ?_
      unfold turnTo; split_ifs <;> fun_prop
    rw [← limit_arc hP hf a1.le a2 (fun r hr => h1 r (a1.trans_le hr.1) (hr.2.trans_lt a3)) (h2 u w a1 a3)]
    unfold P2179.ringRim
    simp only [hR]
  rcases hs with ⟨rfl, hd⟩ | ⟨g0, g1, g2, hd⟩
  · -- the central ring
    have e : size (surfaceInput y ω) [] d = perimOf (nd (surfaceInput y ω) d) := by simp [P2179.size]
    have hp := F.node_at d
    have hR : ∀ j x ℓ, Ring y ω j [] d x ℓ ↔ P2178.RimAt y ω j d x ℓ := fun j x ℓ => by simp [P2179.Ring]
    rcases hd with rfl | rfl
    · refine go false _ hR (fun r r0 r1 => ?_) fun u w a1 a2 => fill_rim S hp (e ▸ a2)
      have := near_rim (P2232.blue_sits (c := r / size (surfaceInput y ω) [] []) S S' T hp)
      rwa [← e, div_mul_cancel₀ _ (r0.trans r1).ne'] at this
    · refine go true _ hR (fun r r0 r1 => ?_) fun u w a1 a2 => fill_rim S hp (e ▸ a2)
      have := near_rim (P2232.red_sits (c := 1 - r / size (surfaceInput y ω) [] [0]) S S' T hp (by linarith [div_pos r0 (r0.trans r1)]))
      rwa [← e, sub_sub_cancel, div_mul_cancel₀ _ (r0.trans r1).ne'] at this
  · -- the ring of a child
    obtain ⟨a, i, s, τ, rfl, hK⟩ := kid_ex S g0 g1 g2
    have e : size (surfaceInput y ω) (kid a i) d = perimOf (nd (surfaceInput y ω) (kid a i)) := by simp [P2179.size, g0]
    have hp := F.node_at (kid a i)
    rw [e] at go ⊢
    set L := perimOf (nd (surfaceInput y ω) (kid a i)) with hL
    by_cases h : d = kid a i
    · have hR : ∀ j x ℓ, Ring y ω j (kid a i) d x ℓ ↔ P2178.RimAt y ω j (kid a i) x ℓ := fun j x ℓ => by simp [P2179.Ring, h]
      refine go (decide (s = .left)) _ hR (fun r r0 r1 => ?_) fun u w a1 a2 => fill_rim S hp a2
      have q0 : 0 < r / L := div_pos r0 (r0.trans r1)
      have q1 : r / L < 1 := (div_lt_one (r0.trans r1)).2 r1
      have q2 : r / L * L = r := div_mul_cancel₀ _ (r0.trans r1).ne'
      cases s with
      | left =>
        have := near_rim (P2232.whole_sits (c := 1 - r / L) S S' T hK (by linarith) (by linarith))
        simpa [onRing, turnTo, q2] using this
      | right =>
        have := near_rim (P2232.whole_sits (c := r / L) S S' T hK q0 q1)
        simpa [onRing, turnTo, q2] using this
    · have hR : ∀ j x ℓ, Ring y ω j (kid a i) d x ℓ ↔ OuterAt y ω j a i x ℓ := fun j x ℓ => by
        unfold P2179.Ring
        rw [ite_eq_right (by simp [g0, h])]
        constructor
        · rintro ⟨a', i', h1, h2⟩
          obtain ⟨rfl, rfl⟩ := kid_inj h1
          exact h2
        · exact fun h => ⟨a, i, rfl, h⟩
      obtain ⟨I, run, hI⟩ := birth_run S S' T hK
      refine go false _ hR (fun r r0 r1 => ?_) fun u w a1 a2 => fill_outer (k := ix s) (by cases s <;> rfl) run hI a1 a2
      have := near_outer S T run hI hc r
      simpa [turnTo] using this

theorem turn_open {t : Bool} {r m : ℝ} (h0 : 0 < r) (h1 : r < m) : turnTo t (r / m) ∈ Ioo (0 : ℝ) 1 := by
  have q0 : 0 < r / m := div_pos h0 (h0.trans h1)
  have q1 : r / m < 1 := (div_lt_one (h0.trans h1)).2 h1
  cases t <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

/-- **Loops which meet are equal**, also against the central ring. -/
theorem same_ring (G : Good (surfaceInput y ω,D) V) {g d g' d' : S12.Address} (h : Sides (surfaceInput y ω) g d) (h' : Sides (surfaceInput y ω) g' d') {z : ST1.Sphere} (h1 : z ∈ loop (surfaceInput y ω,D) (V g))
    (h2 : z ∈ loop (surfaceInput y ω,D) (V g')) : g = g' := by
  have p := P2082.own_positive G (own_side h)
  have p' := P2082.own_positive G (own_side h')
  have pr := P2082.own_positive G (d := [0]) (.inr (.inl rfl))
  have er : loop (surfaceInput y ω,D) (V []) = loop (surfaceInput y ω,D) (V [0]) := (P2082.root_loop G (.inl rfl)).trans (P2082.root_loop G (.inr rfl)).symm
  have ne : ∀ {g d : S12.Address}, Sides (surfaceInput y ω) g d → g ≠ [0] := by
    rintro g d (⟨rfl, -⟩ | ⟨-, h, -⟩)
    exacts [by simp, h]
  by_cases k : g = [] <;> by_cases k' : g' = []
  · rw [k, k']
  · subst k
    rw [er] at h1
    exact absurd (P2148.touch_one G pr p' h1 h2 (by simp [k'])).symm (ne h')
  · subst k'
    rw [er] at h2
    exact absurd (P2148.touch_one G p pr h1 h2 (by simp [k])) (ne h)
  · exact P2148.touch_one G p p' h1 h2 (by simp [k, k'])

/-- One sample. -/
theorem loops_at (S : P1860.Fit y ω) (S' : Seen y.primary ω) (G : Good (surfaceInput y ω,D) V) : Loops y ω := by
  intro g d g' d' hs hs' u w u' w' a1 a2 a3 b1 b2 b3 h
  obtain ⟨t, ht⟩ := side_path S S' G hs
  obtain ⟨t', ht'⟩ := side_path S S' G hs'
  have p := P2082.own_positive G (own_side hs)
  have p' := P2082.own_positive G (own_side hs')
  obtain rfl : g = g' := by
    have h1 := h
    rw [ht u w a1 a2 a3, ht' u' w' b1 b2 b3] at h1
    obtain ⟨r, -, hr⟩ := h1 (mem_image_of_mem _ (left_mem_Icc.2 a2.le))
    have k := P2082.ring_mem G p' (turnTo t' (r / size (surfaceInput y ω) g' d'))
    rw [show ringPath (surfaceInput y ω,D).1 (surfaceInput y ω,D).2 V g' (turnTo t' (r / size (surfaceInput y ω) g' d')) = _ from hr] at k
    exact same_ring G hs hs' (P2082.ring_mem G p _) k
  refine ⟨rfl, ?_⟩
  rintro rfl
  rw [ht u w a1 a2 a3, ht u' w' b1 b2 b3] at h
  have hm : 0 < size (surfaceInput y ω) g d := a1.trans (a2.trans a3)
  have key : ∀ r ∈ Icc u w, r ∈ Icc u' w' := fun r hr => by
    obtain ⟨r', hr', e⟩ := h (mem_image_of_mem _ hr)
    have q := P2082.ring_once G p _ (turn_open (t := t) (a1.trans_le hr.1) (hr.2.trans_lt a3)) _ (Ioo_subset_Icc_self (turn_open (t := t) (b1.trans_le hr'.1) (hr'.2.trans_lt b3))) e.symm
    have q : r / size (surfaceInput y ω) g d = r' / size (surfaceInput y ω) g d := by
      cases t <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] at q <;> linarith
    rwa [(div_left_inj' hm.ne').1 q]
  exact ⟨(key u (left_mem_Icc.2 a2.le)).1, (key w (right_mem_Icc.2 a2.le)).2⟩

/-- **The task**, `P2179.Gap5`. All hypotheses are named statements, the ones of `P2148.Gap14_of`. -/
theorem Gap5_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2179.Gap5 := by
  intro Ω _ _ y hy
  filter_upwards [P1860.fit_ae h1 h3 hy, P2082.good_ae ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy (P589.surface_explored hy)] with ω ⟨S, S'⟩ ⟨D, V, G⟩
  exact loops_at S S' G

end CriticalFK.P2252
#print axioms CriticalFK.P2252.Gap5_of
#check (CriticalFK.P2252.Gap5_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2179.Gap5)
