import CriticalFK.P2271Near
import CriticalFK.P2252
import CriticalFK.P2203Make

/-! P2271, part 5: **interfaces which follow one side of one ring.** `side_near` (from the proof of `P2252.side_path`): the places of the numbers of a side of a ring are the points of the loop; `near_follow`: hence the places of an interface which follows it;
`one_ring`: if one interface follows one side of one ring on all inner windows, then different numbers have different places. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open I01 P2067 P1548
open P598 (kid perimOf)
open P1480 (turnTo)
open P2036 (nd)
open P1645 (ix)
open P1867 (Seen)
open P2114 (onRing)
open P2178 (trace)
open P2153 (Block)
open P2179 (Sides size Ring OuterAt Follows spot low high)
open P2252 (Near Filled near_rim near_outer birth_run)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

theorem side_near (S : P1860.Fit y ω) (S' : Seen y.primary ω) (G : P2082.Good (surfaceInput y ω,D) V) {g d : S12.Address} (hs : Sides (surfaceInput y ω) g d) :
    ∃ t : Bool, (g ≠ [] → d ≠ g → t = false) ∧ ∀ r : ℝ, 0 < r → r < size (surfaceInput y ω) g d → Near y ω (fun j x ℓ => Ring y ω j g d x ℓ) r (ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d))) := by
  have F := P2066.facts_of S
  have T := G.tour
  have hc : Continuous (ringPath (surfaceInput y ω) D V g) := P2148.ring_cont G (P2082.own_positive G (P2252.own_side hs))
  have go : ∀ (R : ℕ → ℕ → ℕ → Prop), (∀ j x ℓ, Ring y ω j g d x ℓ ↔ R j x ℓ) → (fun j x ℓ => Ring y ω j g d x ℓ) = R := fun R h => by funext j x ℓ; exact propext (h j x ℓ)
  rcases hs with ⟨rfl, hd⟩ | ⟨g0, g1, g2, hd⟩
  · have e : size (surfaceInput y ω) [] d = perimOf (nd (surfaceInput y ω) d) := by simp [P2179.size]
    have hp := F.node_at d
    rw [go (fun j x ℓ => P2178.RimAt y ω j d x ℓ) fun j x ℓ => by simp [P2179.Ring]]
    rcases hd with rfl | rfl
    · refine ⟨false, fun _ _ => rfl, fun r r0 r1 => ?_⟩
      have := near_rim (P2232.blue_sits (c := r / size (surfaceInput y ω) [] []) S S' T hp)
      rwa [← e, div_mul_cancel₀ _ (r0.trans r1).ne'] at this
    · refine ⟨true, fun h => absurd rfl h, fun r r0 r1 => ?_⟩
      have := near_rim (P2232.red_sits (c := 1 - r / size (surfaceInput y ω) [] [0]) S S' T hp (by linarith [div_pos r0 (r0.trans r1)]))
      rwa [← e, sub_sub_cancel, div_mul_cancel₀ _ (r0.trans r1).ne'] at this
  · obtain ⟨a, i, s, τ, rfl, hK⟩ := P2252.kid_ex S g0 g1 g2
    have e : size (surfaceInput y ω) (kid a i) d = perimOf (nd (surfaceInput y ω) (kid a i)) := by simp [P2179.size, g0]
    have hp := F.node_at (kid a i)
    rw [e]
    set L := perimOf (nd (surfaceInput y ω) (kid a i)) with hL
    by_cases h : d = kid a i
    · rw [go (fun j x ℓ => P2178.RimAt y ω j (kid a i) x ℓ) fun j x ℓ => by simp [P2179.Ring, h]]
      refine ⟨decide (s = .left), fun _ k => absurd h k, fun r r0 r1 => ?_⟩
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
    · rw [go (fun j x ℓ => OuterAt y ω j a i x ℓ) fun j x ℓ => by
        unfold P2179.Ring
        rw [ite_eq_right (by simp [g0, h])]
        constructor
        · rintro ⟨a', i', h1, h2⟩
          obtain ⟨rfl, rfl⟩ := P2252.kid_inj h1
          exact h2
        · exact fun h => ⟨a, i, rfl, h⟩]
      obtain ⟨I, run, hI⟩ := birth_run S S' T hK
      refine ⟨false, fun _ _ => rfl, fun r r0 r1 => ?_⟩
      have := near_outer S T run hI hc r
      simpa [turnTo] using this

/-- **Places of an interface which follows a ring.** -/
theorem near_follow {b : Block Ω} (hP : Tendsto y.primary.scale atTop atTop) {q : BoundaryPort} {g d : S12.Address} {rev : Bool} {κ u w c : ℝ} (hF : Follows y b q g d rev κ u w) (h1 : u < c) (h2 : c < w) {z : ST1.Sphere}
    (hN : Near y b.ω (fun j x ℓ => Ring y b.ω j g d x ℓ) (spot rev κ c) z) : Near y b.ω (fun j n ℓ => (ℓ,n) ∈ b.face y q j) c z := by
  intro ε hε
  obtain ⟨δ, d0, d1⟩ := hN ε hε
  refine ⟨min (δ / 2) (min (c - u) (w - c)), lt_min (by positivity) (lt_min (by linarith) (by linarith)), ?_⟩
  filter_upwards [d1, hF.sound (δ / 3) (by positivity), hP.eventually_gt_atTop 0] with j k1 k2 k3 n ℓ hn hc p hp
  obtain ⟨m1, m2⟩ := lt_min_iff.1 hc
  obtain ⟨m2, m3⟩ := lt_min_iff.1 m2
  rw [abs_lt] at m1 m2 m3
  obtain ⟨x, x1, x2⟩ := k2 (ℓ,n) hn ((le_div_iff₀ k3).1 (by linarith)) ((div_le_iff₀ k3).1 (by linarith))
  refine k1 x ℓ x1 ?_ p hp
  have e : (x : ℝ) / y.primary.scale j - spot rev κ ((n : ℝ) / y.primary.scale j) = (x - spot rev (κ * y.primary.scale j) n) / y.primary.scale j := by
    unfold P2179.spot; split_ifs <;> field_simp
  have e1 : |(x : ℝ) / y.primary.scale j - spot rev κ ((n : ℝ) / y.primary.scale j)| ≤ δ / 3 := by
    rw [e, abs_div, abs_of_pos k3, div_le_iff₀ k3]; exact x2
  have e2 : |spot rev κ ((n : ℝ) / y.primary.scale j) - spot rev κ c| < δ / 2 := by
    unfold P2179.spot; rw [abs_lt]; split_ifs <;> constructor <;> linarith
  rw [abs_le] at e1; rw [abs_lt] at e2 ⊢
  constructor <;> linarith

/-- **An interface along one ring is simple.** -/
theorem one_ring {b : Block Ω} (S : P1860.Fit y b.ω) (S' : Seen y.primary b.ω) (G : P2082.Good (surfaceInput y b.ω,D) V) {q : BoundaryPort} {g d : S12.Address} {rev : Bool} {κ L : ℝ}
    (hF : ∀ u w, 0 < u → u < w → w < L → Follows y b q g d rev κ u w) :
    ∃ f : ℝ → ST1.Sphere, (∀ c, 0 < c → c < L → Near y b.ω (fun j n ℓ => (ℓ,n) ∈ b.face y q j) c (f c)) ∧ ∀ c c', 0 < c → c < c' → c' < L → f c ≠ f c' := by
  have hP := S.sam.fine.base.scale
  by_cases hL : 0 < L
  swap
  · exact ⟨fun _ => ringPath (surfaceInput y b.ω) D V [] 0, fun c h1 h2 => absurd (h1.trans h2) hL, fun c c' h1 h2 h3 => absurd (h1.trans (h2.trans h3)) hL⟩
  have sd := (hF (L / 3) (L / 2) (by linarith) (by linarith) (by linarith)).side
  obtain ⟨t, -, ht⟩ := side_near S S' G sd
  have hp := P2082.own_positive G (P2252.own_side sd)
  have rg : ∀ c, 0 < c → c < L → 0 < spot rev κ c ∧ spot rev κ c < size (surfaceInput y b.ω) g d := fun c h1 h2 => by
    have H := hF (c / 2) ((c + L) / 2) (by linarith) (by linarith) (by linarith)
    have a := H.pos; have b := H.lt
    unfold P2179.low at a; unfold P2179.high at b; unfold P2179.spot
    split_ifs at a b ⊢ <;> constructor <;> linarith
  refine ⟨fun c => ringPath (surfaceInput y b.ω) D V g (turnTo t (spot rev κ c / size (surfaceInput y b.ω) g d)), fun c h1 h2 => ?_, fun c c' h1 h2 h3 e => ?_⟩
  · exact near_follow hP (hF (c / 2) ((c + L) / 2) (by linarith) (by linarith) (by linarith)) (by linarith) (by linarith) (ht _ (rg c h1 h2).1 (rg c h1 h2).2)
  · obtain ⟨a1, a2⟩ := rg c h1 (h2.trans h3)
    obtain ⟨b1, b2⟩ := rg c' (h1.trans h2) h3
    have hm : 0 < size (surfaceInput y b.ω) g d := a1.trans a2
    have q := P2082.ring_once G hp _ (P2252.turn_open (t := t) a1 a2) _ (Ioo_subset_Icc_self (P2252.turn_open (t := t) b1 b2)) e
    have q : spot rev κ c / size (surfaceInput y b.ω) g d = spot rev κ c' / size (surfaceInput y b.ω) g d := by
      cases t <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] at q <;> linarith
    have q := (div_left_inj' hm.ne').1 q
    unfold P2179.spot at q
    split_ifs at q <;> linarith

end CriticalFK.P2271
