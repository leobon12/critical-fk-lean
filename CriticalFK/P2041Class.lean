import CriticalFK.P2041Bits
import CriticalFK.P2077Final

/-! P2041, part 8: **finitely many classes of callers with their breaks.** The classes of `P2077.crossing_classes` get four more colours: the code of the route to the target 0, whether this target is
in V, whether the caller is the red root, and the breaks at the first N targets in O (`Splits`), with one N for all callers which cross (`exists_bound`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open S11 P227
open K13 (Data)
open P1552 P1553
open P2006 (Live Meets SameWay Matched Few Based localTarget_iff lists_smaller)
open P2077 (Facts Marks smp loc Go loc_finite kk way_of same_inner same_outer key read_le Le Ord)
open P1991 (rimSet Good1)
open P2072 (Room)

/-- The exploration as a tour. -/
abbrev tr (w : Full) : P1832.Tour := (w.1.1,w.2)

theorem rim_frontier {w : Full} {n : ℕ} (R : Room (tr w)) (hn : K13.Met w.2.1 n) (G1 : Good1 (tr w) n) : rimSet w.2 n = frontier (P1862.region (tr w) n) := by
  have ho := P2072.region_open R.facts hn
  have hcl : closure (P1862.region (tr w) n) = (K13.quantum w.2.1 n).embed '' Metric.closedBall 0 1 := by
    refine Subset.antisymm (closure_minimal (image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall (0 : ℂ) 1).image G1.cont).isClosed) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image G1.cont
  rw [ho.frontier_eq, hcl]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz : ‖z‖ = 1 := hz
    refine ⟨⟨z,mem_closedBall_zero_iff.2 hz.le,rfl⟩,?_⟩
    rintro ⟨y,hy,e⟩
    have : y = z := G1.inj (Metric.ball_subset_closedBall hy) (mem_closedBall_zero_iff.2 hz.le) e
    subst this
    exact (mem_ball_zero_iff.1 hy).ne hz
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    refine ⟨z,?_,rfl⟩
    have h1 := mem_closedBall_zero_iff.1 hz
    exact le_antisymm h1 (not_lt.1 fun hh => h ⟨z,mem_ball_zero_iff.2 hh,rfl⟩)

theorem region_of {w w' : Full} {n m : ℕ} (R : Room (tr w)) (R' : Room (tr w')) (hn : K13.Met w.2.1 n) (hm : K13.Met w'.2.1 m) {O : Window}
    (h : restrictCaller (K13.caller w.2.1 n) O [] = restrictCaller (K13.caller w'.2.1 m) O []) :
    P1862.region (tr w) n ∩ onSphere O = P1862.region (tr w') m ∩ onSphere O := by
  have e : win (points (K13.caller w.2.1 n).node.domain ∩ points O) = win (points (K13.caller w'.2.1 m).node.domain ∩ points O) := congrArg CellPattern.domain h
  have e2 : interior (points (K13.caller w.2.1 n).node.domain ∩ points O) = interior (points (K13.caller w'.2.1 m).node.domain ∩ points O) := congrArg points e
  have o : ∀ N : Window, interior (points N ∩ points O) = points N ∩ points O := fun N => (N.isOpen.inter O.isOpen).interior_eq
  rw [o, o] at e2
  have key : ∀ {w w' : Full} {n m : ℕ}, Room (tr w) → Room (tr w') → K13.Met w.2.1 n → K13.Met w'.2.1 m →
      points (K13.caller w.2.1 n).node.domain ∩ points O ⊆ points (K13.caller w'.2.1 m).node.domain ∩ points O →
      P1862.region (tr w) n ∩ onSphere O ⊆ P1862.region (tr w') m ∩ onSphere O := by
    rintro w w' n m R R' hn hm hs _ ⟨h1,z,hz,rfl⟩
    exact ⟨(P2072.region_mem R'.facts hm).2 (hs ⟨(P2072.region_mem R.facts hn).1 h1,hz⟩).1,z,hz,rfl⟩
  exact (key R R' hn hm e2.subset).antisymm (key R' R hm hn e2.superset)

/-- The rim in O is seen in the picture. -/
theorem rim_of {w w' : Full} {n m : ℕ} (R : Room (tr w)) (R' : Room (tr w')) (hn : K13.Met w.2.1 n) (hm : K13.Met w'.2.1 m) (G1 : Good1 (tr w) n) (G2 : Good1 (tr w') m) {O : Window}
    (h : restrictCaller (K13.caller w.2.1 n) O [] = restrictCaller (K13.caller w'.2.1 m) O []) : rimSet w.2 n ∩ onSphere O = rimSet w'.2 m ∩ onSphere O := by
  have ho := P202.isOpen_onSphere O
  rw [rim_frontier R hn G1, rim_frontier R' hm G2, ← frontier_inter_open_inter ho, region_of R R' hn hm h, frontier_inter_open_inter ho]

/-- One caller has a bound. -/
theorem one_bound {w : Full} {n : ℕ} (G1 : Good1 (tr w) n) {P O : Window} {G : Set Sph} (B : Between P O G) :
    ∃ N, Caught (onSphere P) G (rimSet w.2 n ∩ onSphere O) (P598.localTarget w.2.1 n O) N :=
  exists_caught (e := (K13.quantum w.2.1 n).embed) (y := (P1862.marks (tr w) n).2.2) G1.cont G1.inj G1.rim.circle G1.rim.dense B.isOpen B.left (P202.isOpen_onSphere O) B.right
    (fun i hi => ⟨_,(localTarget_iff w.2 n O _ _).2 ⟨i,hi,rfl,rfl⟩⟩) (inter_subset_left.trans fun _ ⟨z,hz,e⟩ => ⟨z,hz,e⟩)

section
variable {O O₁ : Window} {ω : ℕ → Full} {e : ℕ → ℕ}

/-- **One bound for all callers which cross.** -/
theorem exists_bound {V' P : Window} {G : Set Sph} (hOV : points O ⊆ points V') (B : Between P O G) (room : ∀ t, Room (tr (ω t))) (good : ∀ t n, K13.Met (ω t).2.1 n → Good1 (tr (ω t)) n)
    (few : Few V' O₁ (ω (e 0)).2) (kn : ∀ s, K13.SameLocal V' O₁ (ω (e s)).2 (ω (e 0)).2) :
    ∃ N, ∀ s n, Go ω e V' O₁ s n → Caught (onSphere P) G (rimSet (ω (e s)).2 n ∩ onSphere O) (P598.localTarget (ω (e s)).2.1 n O) N := by
  have hfin := loc_finite few kn
  have h1 : ∀ c ∈ loc ω e V' '' {x | Go ω e V' O₁ x.1 x.2}, ∃ N, ∀ s n, Go ω e V' O₁ s n → loc ω e V' (s,n) = c →
      Caught (onSphere P) G (rimSet (ω (e s)).2 n ∩ onSphere O) (P598.localTarget (ω (e s)).2.1 n O) N := by
    rintro _ ⟨⟨t,m⟩,ht,rfl⟩
    change Go ω e V' O₁ t m at ht
    obtain ⟨N,hN⟩ := one_bound (good _ m ht.1) B
    refine ⟨N,fun s n hs hc => ?_⟩
    have r := rim_of (room (e s)) (room (e t)) hs.1 ht.1 (good _ _ hs.1) (good _ _ ht.1) (O := O) (P227.restrict_smaller (V := V') (V₁ := O) hOV (congrArg Prod.fst hc))
    have l : P598.localTarget (ω (e s)).2.1 n O = P598.localTarget (ω (e t)).2.1 m O := funext (lists_smaller hOV fun i => congrFun (congrArg (fun c => c.2.2) hc) i)
    rw [r, l]; exact hN
  choose! N hN using h1
  refine ⟨hfin.toFinset.sup N,fun s n hs => ?_⟩
  have hc : loc ω e V' (s,n) ∈ loc ω e V' '' {x | Go ω e V' O₁ x.1 x.2} := ⟨(s,n),hs,rfl⟩
  exact (hN _ hc s n hs rfl).mono (Finset.le_sup (f := N) (hfin.mem_toFinset.2 hc))
end

end CriticalFK.P2041
