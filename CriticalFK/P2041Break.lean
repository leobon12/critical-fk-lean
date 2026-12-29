import CriticalFK.P2041Pair
import CriticalFK.P2006Lists

/-! P2041, part 6: **breaks in two explorations.** `Cross`: what the class of a caller which leaves O₁ shows: its list of targets in O, the ways of the routes to them, a bound N as in `Caught`, and for every two of the first N targets in O whether there is a break where they are separated (`Splits`). `break_two`: then mates have their breaks at the same points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open K13 (Data)
open P1552 P1553
open P2006 (SameWay Entry localTarget_iff)
open P1991 (Down Passes rimSet)
open P2037 (Same)

/-- i is the target number p of the caller n among those in O. -/
def Num (O : Window) (D : Data) (n i p : ℕ) : Prop := aim D n i ∈ onSphere O ∧ Nat.count (fun l => aim D n l ∈ onSphere O) i = p

/-- Where the targets number p and q in O are separated, there is a break of the route to the second. -/
def Splits (O : Window) (D : Data) (n p q : ℕ) : Prop := ∃ i l, ∃ v : ℝ≥0, Num O D n i p ∧ Num O D n l q ∧ (v : ℝ≥0∞) < life D n l ∧ Leaves D n l v i ∧ Break D n l v

/-- The two callers show the same targets in O, the same ways to them, and the same breaks at the first N of them. -/
structure Cross (P G : Set Sph) (O : Window) (N : ℕ) (D : Data) (n : ℕ) (E : Data) (m : ℕ) : Prop where
  list : ∀ p, P598.localTarget D.1 n O p = P598.localTarget E.1 m O p
  way : ∀ i i', aim D n i ∈ onSphere O → aim D n i = aim E m i' → SameWay O D n i E m i'
  left : Caught P G (rimSet D n ∩ onSphere O) (P598.localTarget D.1 n O) N
  right : Caught P G (rimSet E m ∩ onSphere O) (P598.localTarget E.1 m O) N
  splits : ∀ p ≤ N, ∀ q ≤ N, Splits O D n p q ↔ Splits O E m p q

theorem Cross.symm {P G : Set Sph} {O : Window} {N : ℕ} {D E : Data} {n m : ℕ} (h : Cross P G O N D n E m) : Cross P G O N E m D n :=
  ⟨fun p => (h.list p).symm,fun i i' hi e => way_symm (h.way i' i (e ▸ hi) e.symm),h.right,h.left,fun p hp q hq => (h.splits p hp q hq).symm⟩

theorem num_partner {P G : Set Sph} {O : Window} {N : ℕ} {D E : Data} {n m : ℕ} (h : Cross P G O N D n E m) {i p : ℕ} (hi : Num O D n i p) :
    ∃ i', Num O E m i' p ∧ SameWay O D n i E m i' := by
  have h1 : P598.localTarget D.1 n O p = some (aim D n i) := (localTarget_iff D n O p _).2 ⟨i,hi.1,hi.2,rfl⟩
  rw [h.list] at h1
  obtain ⟨i',a,b,c⟩ := (localTarget_iff E m O p _).1 h1
  exact ⟨i',⟨a,b⟩,h.way i i' hi.1 c.symm⟩

theorem num_lt {O : Window} {D : Data} {n i l p q : ℕ} (hi : Num O D n i p) (hl : Num O D n l q) : i < l ↔ p < q := by
  rw [← hi.2, ← hl.2]
  constructor
  · intro h; exact Nat.count_strict_mono (p := fun l => aim D n l ∈ onSphere O) hi.1 h
  · intro h
    by_contra hh
    exact absurd (Nat.count_monotone _ (not_lt.1 hh)) (not_le.2 h)

variable {w w' : Full} {V V' : Visits} {P O : Window} {G : Set Sph} {n j m k i N : ℕ} {u r γ ρ : ℝ≥0}

/-- What is used of G. -/
structure Between (P O : Window) (G : Set Sph) : Prop where
  isOpen : IsOpen G
  left : closure (onSphere P) ⊆ G
  right : closure G ⊆ onSphere O

theorem met (H : One w V) (hn : Visited V n) : P1991.Good1 (w.1.1,w.2) n := by obtain ⟨a,rfl⟩ := hn; exact H.g1 _ (P1991.tour_met H.good.tour.1 a)

/-- **A piece with an outer target has a target of small number.** -/
theorem small (B : Between P O G) (H : One w V) (hn : Visited V n) (hC : Caught (onSphere P) G (rimSet w.2 n ∩ onSphere O) (P598.localTarget w.2.1 n O) N) {σ : S07.Side}
    (hx : track w.2 n j u ∈ onSphere P) (hd : Down w.2 n j σ u) (hp : Passes w.2 n j σ u i) (hi : aim w.2 n i ∉ onSphere O) :
    ∃ l p, p ≤ N ∧ Num O w.2 n l p ∧ Passes w.2 n j σ u l := by
  obtain ⟨K,h1,h2,h3,h4,h5,h6⟩ := arc_out (met H hn) hd hp B.isOpen (B.left (subset_closure hx)) fun h => hi (B.right (subset_closure h))
  obtain ⟨p,hp,z,hz,e⟩ := hC K (subset_inter h1 (h2.trans B.right)) h3 ⟨_,h4,hx⟩ h5
  obtain ⟨l,a,b,rfl⟩ := (localTarget_iff w.2 n O p z).1 e
  exact ⟨l,p,hp,⟨a,b⟩,h6 l hz⟩

/-- Among the targets which leave: all are in O, or one has a small number. -/
theorem small_leaves (B : Between P O G) (H : One w V) (hn : Visited V n) (hC : Caught (onSphere P) G (rimSet w.2 n ∩ onSphere O) (P598.localTarget w.2.1 n O) N)
    (hu : (u : ℝ≥0∞) < life w.2 n j) (hx : track w.2 n j u ∈ onSphere P) (hi : Leaves w.2 n j u i) (hO : aim w.2 n i ∉ onSphere O) :
    ∃ l p, p ≤ N ∧ Num O w.2 n l p ∧ Leaves w.2 n j u l := by
  obtain ⟨f,S⟩ := exists_sep (met H hn)
  change Sep w.2 n f at S
  obtain ⟨h1,h2⟩ := (leaves_iff H hn S hu).1 hi
  obtain ⟨σ,hd,hp⟩ := S.meet j i (Ne.symm h1)
  rw [S.comm, h2] at hd hp
  obtain ⟨l,p,a,b,c⟩ := small B H hn hC hx hd hp hO
  obtain ⟨c1,c2⟩ := S.pass hd c
  exact ⟨l,p,a,b,(leaves_iff H hn S hu).2 ⟨c1.symm,by rw [S.comm]; exact c2⟩⟩

/-- Among the targets which stay: all are in O, or one has a small number. -/
theorem small_stays (B : Between P O G) (H : One w V) (hn : Visited V n) (hC : Caught (onSphere P) G (rimSet w.2 n ∩ onSphere O) (P598.localTarget w.2.1 n O) N)
    (hu : (u : ℝ≥0∞) < life w.2 n j) (hx : track w.2 n j u ∈ onSphere P) (hi : Leaves w.2 n j u i) {h : ℕ} (hh : Beyond w.2 n j u h) (hO : aim w.2 n h ∉ onSphere O) :
    ∃ l p, p ≤ N ∧ Num O w.2 n l p ∧ Beyond w.2 n j u l := by
  obtain ⟨f,S⟩ := exists_sep (met H hn)
  change Sep w.2 n f at S
  obtain ⟨h1,h2⟩ := (leaves_iff H hn S hu).1 hi
  have hs := (beyond_iff H hn S hu).1 hh
  obtain ⟨h3,h4⟩ := S.cut h1 h2 hs
  obtain ⟨σ,hd,hp⟩ := S.meet i h h3
  rw [h4] at hd hp
  -- the point is the same on the route of i
  obtain ⟨σ',hd',hp'⟩ := S.meet j i h1.symm
  rw [S.comm, h2] at hd' hp'
  have e := (H.con.keep n hn j σ' u hd' i hp').2
  obtain ⟨l,p,a,b,c⟩ := small B H hn hC (e ▸ hx) hd hp hO
  obtain ⟨c1,c2⟩ := S.pass hd c
  refine ⟨l,p,a,b,(beyond_iff H hn S hu).2 ?_⟩
  by_cases hlj : l = j
  · exact .inl hlj
  refine .inr ?_
  rw [← c2, S.comm i l, S.comm l j]
  exact (S.comm i l ▸ S.later i l j c1 h1 hlj (c2.trans h2.symm)).trans_eq (S.comm l j)

/-- The break seen from one of the targets which stay. -/
theorem break_at (H : One w V) (hn : Visited V n) {b l : ℕ} (hu : (u : ℝ≥0∞) < life w.2 n j) (hb : Beyond w.2 n j u b) :
    (u : ℝ≥0∞) < life w.2 n b ∧ (Leaves w.2 n b u l ↔ Leaves w.2 n j u l) ∧ (Beyond w.2 n b u l ↔ Beyond w.2 n j u l) := by
  obtain ⟨f,S⟩ := exists_sep (met H hn)
  change Sep w.2 n f at S
  have hs := (beyond_iff H hn S hu).1 hb
  have hl : (u : ℝ≥0∞) < life w.2 n b := by
    rcases hs with e | e
    · rw [e]; exact hu
    · by_cases hbj : b = j
      · rw [hbj]; exact hu
      · exact lt_trans (by exact_mod_cast e) (S.life b j hbj)
  refine ⟨hl,?_,?_⟩
  · rw [leaves_iff H hn S hl, leaves_iff H hn S hu]
    exact ⟨fun ⟨a,c⟩ => S.cut a c (S.symm hs),fun ⟨a,c⟩ => S.cut a c hs⟩
  · rw [beyond_iff H hn S hl, beyond_iff H hn S hu]
    exact ⟨fun h => S.trans h hs,fun h => S.trans h (S.symm hs)⟩

/-- The break of a route is the break where two targets in O are separated. -/
theorem break_splits (H : One w V) (hn : Visited V n) {a b p q : ℕ} (hu : (u : ℝ≥0∞) < life w.2 n j) (ha : Leaves w.2 n j u a) (hb : Beyond w.2 n j u b)
    (hp : Num O w.2 n a p) (hq : Num O w.2 n b q) : Break w.2 n j u ↔ Splits O w.2 n p q := by
  have key : Break w.2 n b u ↔ Break w.2 n j u := exists_congr fun i => and_congr (break_at H hn hu hb).2.1
    (forall_congr' fun h => imp_congr (break_at H hn hu hb).2.2 Iff.rfl)
  constructor
  · intro h
    exact ⟨a,b,u,hp,hq,(break_at (l := 0) H hn hu hb).1,(break_at H hn hu hb).2.1.2 ha,key.2 h⟩
  · rintro ⟨a',b',v,hp',hq',h1,h2,h3⟩
    obtain rfl : a' = a := P2006.entry_one (x := aim w.2 n) hp'.1 hp.1 hp'.2 hp.2
    obtain rfl : b' = b := P2006.entry_one (x := aim w.2 n) hq'.1 hq.1 hq'.2 hq.2
    obtain ⟨f,S⟩ := exists_sep (met H hn)
    change Sep w.2 n f at S
    have e1 := (leaves_iff H hn S h1).1 h2
    have e2 := (leaves_iff H hn S (break_at (l := 0) H hn hu hb).1).1 ((break_at H hn hu hb).2.1.2 ha)
    obtain rfl : v = u := e1.2.symm.trans e2.2
    exact key.1 h3

/-- **Mates have their breaks at the same points**, one direction. -/
theorem break_one (B : Between P O G) (H : One w V) (H' : One w' V') (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (C : Cross (onSphere P) G O N w.2 n w'.2 m)
    (h : Break w.2 n j u) : Break w'.2 m k γ := by
  have hPO : onSphere P ⊆ onSphere O := subset_closure.trans (B.left.trans (subset_closure.trans B.right))
  have hn := M.mates.left
  have hm := M.mates.right
  have hu : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast M.lt) M.mates.alive
  have hγ : (γ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast M.lt') M.mates.alive'
  have M' := meet_symm M
  have C' := C.symm
  -- partners of targets in O
  have fL : ∀ {i p}, Num O w.2 n i p → Leaves w.2 n j u i → ∃ i', Num O w'.2 m i' p ∧ Leaves w'.2 m k γ i' := fun hi hl => by
    obtain ⟨i',a,b⟩ := num_partner C hi; exact ⟨i',a,(leaves_two H H' hPO M b).1 hl⟩
  have fB : ∀ {i p}, Num O w.2 n i p → Beyond w.2 n j u i → ∃ i', Num O w'.2 m i' p ∧ Beyond w'.2 m k γ i' := fun hi hl => by
    obtain ⟨i',a,b⟩ := num_partner C hi; exact ⟨i',a,(beyond_two H H' hPO M b).1 hl⟩
  have gL : ∀ {i p}, Num O w'.2 m i p → Leaves w'.2 m k γ i → ∃ i', Num O w.2 n i' p ∧ Leaves w.2 n j u i' := fun hi hl => by
    obtain ⟨i',a,b⟩ := num_partner C' hi; exact ⟨i',a,(leaves_two H' H hPO M' b).1 hl⟩
  have gB : ∀ {i p}, Num O w'.2 m i p → Beyond w'.2 m k γ i → ∃ i', Num O w.2 n i' p ∧ Beyond w.2 n j u i' := fun hi hl => by
    obtain ⟨i',a,b⟩ := num_partner C' hi; exact ⟨i',a,(beyond_two H' H hPO M' b).1 hl⟩
  have num : ∀ {D : Data} {n i : ℕ}, aim D n i ∈ onSphere O → ∃ p, Num O D n i p := fun h => ⟨_,h,rfl⟩
  obtain ⟨i,hi,hmin⟩ := id h
  have hxE : track w'.2 m k γ ∈ onSphere P := M'.inside
  by_cases hA : ∃ a p, p ≤ N ∧ Num O w.2 n a p ∧ Leaves w.2 n j u a
  · obtain ⟨a,p,hp,ha,hal⟩ := hA
    obtain ⟨a',ha',hal'⟩ := fL ha hal
    by_cases hB : ∃ b q, q ≤ N ∧ Num O w.2 n b q ∧ Beyond w.2 n j u b
    · obtain ⟨b,q,hq,hb,hbb⟩ := hB
      obtain ⟨b',hb',hbb'⟩ := fB hb hbb
      exact (break_splits H' hm hγ hal' hbb' ha' hb').2 ((C.splits p hp q hq).1 ((break_splits H hn hu hal hbb ha hb).1 h))
    · -- all which stay are in O, with large numbers
      refine ⟨a',hal',fun l hl => ?_⟩
      have hlO : aim w'.2 m l ∈ onSphere O := by
        by_contra hlO
        obtain ⟨b,q,h1,h2,h3⟩ := small_stays B H' hm C.right hγ hxE hal' hl hlO
        obtain ⟨b₀,h4,h5⟩ := gB h2 h3
        exact hB ⟨b₀,q,h1,h4,h5⟩
      obtain ⟨q,hq⟩ := num hlO
      obtain ⟨b₀,h4,h5⟩ := gB hq hl
      exact (num_lt ha' hq).2 (hp.trans_lt (not_le.1 fun hle => hB ⟨b₀,q,hle,h4,h5⟩))
  · -- all which leave are in O
    have hiO : aim w.2 n i ∈ onSphere O := by
      by_contra hiO
      obtain ⟨a,p,h1,h2,h3⟩ := small_leaves B H hn C.left hu M.inside hi hiO
      exact hA ⟨a,p,h1,h2,h3⟩
    obtain ⟨p,hp⟩ := num hiO
    have hpN : N < p := not_le.1 fun hle => hA ⟨i,p,hle,hp,hi⟩
    obtain ⟨i',hp',hi'⟩ := fL hp hi
    refine ⟨i',hi',fun l hl => ?_⟩
    have hlO : aim w'.2 m l ∈ onSphere O := by
      by_contra hlO
      obtain ⟨b,q,h1,h2,h3⟩ := small_stays B H' hm C.right hγ hxE hi' hl hlO
      obtain ⟨b₀,h4,h5⟩ := gB h2 h3
      have := (num_lt hp h4).1 (hmin b₀ h5)
      omega
    obtain ⟨q,hq⟩ := num hlO
    obtain ⟨b₀,h4,h5⟩ := gB hq hl
    exact (num_lt hp' hq).2 ((num_lt hp h4).1 (hmin b₀ h5))

/-- **Mates have their breaks at the same points.** -/
theorem break_two (B : Between P O G) (H : One w V) (H' : One w' V') (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (C : Cross (onSphere P) G O N w.2 n w'.2 m) :
    Break w.2 n j u ↔ Break w'.2 m k γ := ⟨break_one B H H' M C,break_one B H' H (meet_symm M) C.symm⟩

/-- The same if all routes go the same way in O. -/
theorem break_all (hPO : onSphere P ⊆ onSphere O) (H : One w V) (H' : One w' V') (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h : ∀ i, SameWay O w.2 n i w'.2 m i) :
    Break w.2 n j u ↔ Break w'.2 m k γ :=
  exists_congr fun i => and_congr (leaves_two H H' hPO M (h i)) (forall_congr' fun l => imp_congr (beyond_two H H' hPO M (h l)) Iff.rfl)

end CriticalFK.P2041
#print axioms CriticalFK.P2041.break_two
