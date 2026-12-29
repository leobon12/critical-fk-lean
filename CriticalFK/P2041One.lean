import CriticalFK.P2041Point
import CriticalFK.P2043Kept
import CriticalFK.P2058Defs

/-! P2041, part 2: **one exploration.** Separation times of the targets on the sphere (`Sep`), the goal of an address is the least target on its rim (`goal_least`), and when an address begins, in words of the
points which the routes visit (`start_iff`, `fresh_iff`): no time occurs in the criterion, so it can be compared between two explorations. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open K13 (Data)
open P1552 P1553
open P598 (kid)
open P1991 (Good1 Contacts Down Passes)
open P2037 (Same)
open P2058 (Once Single)

/-- What is used of one exploration. -/
structure One (w : Full) (V : Visits) : Prop where
  good : Good w V
  con : Contacts w V
  g1 : ∀ n, K13.Met w.2.1 n → Good1 (w.1.1,w.2) n
  once : Once w V

/-- The points which the route (n,j) visits before its end. -/
def route (D : Data) (n j : ℕ) : Set Sph := {z | ∃ q : ℝ≥0, (q : ℝ≥0∞) < life D n j ∧ track D n j q = z}

/-- Separation times on the sphere. -/
structure Sep (D : Data) (n : ℕ) (f : ℕ → ℕ → ℝ≥0) : Prop where
  agree : ∀ i j t, Agree D n i j t ↔ Same f t i j
  symm : ∀ {t i j}, Same f t i j → Same f t j i
  trans : ∀ {t i j k}, Same f t i j → Same f t j k → Same f t i k
  comm : ∀ i j, f i j = f j i
  pos : ∀ i j, i ≠ j → 0 < f i j
  life : ∀ i j, i ≠ j → (f i j : ℝ≥0∞) < life D n i
  meet : ∀ i j, i ≠ j → ∃ σ, Down D n i σ (f i j) ∧ Passes D n i σ (f i j) j
  pass : ∀ {i j σ t}, Down D n i σ t → Passes D n i σ t j → i ≠ j ∧ f i j = t
  later : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j = f i k → f i j < f j k

theorem exists_sep {r : P1832.Tour} {n : ℕ} (G : Good1 r n) : ∃ f, Sep r.2 n f := by
  obtain ⟨f,S⟩ := G.rim.split
  refine ⟨f,fun i j t => ⟨fun h => ?_,?_⟩,fun h => S.same_symm h,fun h h' => S.same_trans h h',S.symm,S.pos,S.life,fun j l hjl => ?_,fun {i j σ t} hd hp => ?_,S.later⟩
  · by_contra hs
    have hij : i ≠ j := fun e => hs (.inl e)
    have hle : f i j ≤ t := le_of_not_gt fun e => hs (.inr e)
    obtain ⟨σ,hσ⟩ := S.apart i j hij
    have h1 := (((h _ hle).2 σ).2 (S.pos i j hij)).2
    rw [P2037.piece_image, P2037.piece_image] at h1
    exact hσ ((G.inj.image_eq_image_iff ((S.inside _ _ _).trans Metric.ball_subset_closedBall) ((S.inside _ _ _).trans Metric.ball_subset_closedBall)).1 h1)
  · rintro (rfl | h)
    · exact agree_refl _ _ _ _
    · by_cases hij : i = j
      · subst hij; exact agree_refl _ _ _ _
      intro q hq
      obtain ⟨h1,h2⟩ := S.agree i j hij t h q hq
      refine ⟨congrArg (K13.quantum r.2.1 n).embed h1,fun σ => ⟨(h2 σ).1,fun h0 => ⟨((h2 σ).2 h0).1,?_⟩⟩⟩
      rw [P2037.piece_image, P2037.piece_image, ((h2 σ).2 h0).2]
  · obtain ⟨σ,h1,h2,h3⟩ := S.stay j l hjl
    exact ⟨σ,⟨h1.1,h1.2.1,h2⟩,by cases σ <;> exact h3⟩
  · exact S.of_stay i j (t,σ) ⟨hd.1,hd.2.1,hd.2.2.ne⟩ (by cases σ <;> exact hp)

section Sep
variable {D : Data} {n : ℕ} {f : ℕ → ℕ → ℝ≥0} (S : Sep D n f)
include S

/-- Who stays with j at the separation from i is separated from i at the same time. -/
theorem Sep.cut {i j h : ℕ} {u : ℝ≥0} (hij : i ≠ j) (hu : f i j = u) (hs : Same f u h j) : i ≠ h ∧ f i h = u := by
  have n1 : ¬Same f u i j := by rw [← hu]; exact P2037.not_same hij
  have hih : i ≠ h := fun e => n1 (e ▸ hs)
  refine ⟨hih,le_antisymm (not_lt.1 fun hlt => n1 (S.trans (.inr hlt) hs)) (not_lt.1 fun hlt => ?_)⟩
  have a1 : Same f (f i h) i j := .inr (hu ▸ hlt)
  exact P2037.not_same hih (S.trans a1 (S.symm (hs.mono hlt.le)))
end Sep

variable {w : Full} {V : Visits}

/-- **The new goal is the least target on the piece.** -/
theorem kid_least (h : Good w V) (a : S12.Address) (i : ℕ) (h0 : (V (kid a i)).start ≠ 0) : ∃ σ, (V (kid a i)).caller = (V a).caller ∧
    (V a).start < (V (kid a i)).start ∧ Down w.2 (V a).caller (V a).goal σ (V (kid a i)).start ∧ Passes w.2 (V a).caller (V a).goal σ (V (kid a i)).start (V (kid a i)).goal ∧
      ∀ l, Passes w.2 (V a).caller (V a).goal σ (V (kid a i)).start l → (V (kid a i)).goal ≤ l := by
  obtain ⟨⟨u,σ⟩,hj,c,-,hW⟩ := h.tour.1.children a i
  change (V (K13.kid a i)).start ≠ 0 at h0
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0
  · have hS : (V a).Stays w.2.1 (u,σ) (sInf {i | (V a).Stays w.2.1 (u,σ) i}) := Nat.sInf_mem (s := {i | (V a).Stays w.2.1 (u,σ) i}) h2
    refine ⟨σ,?_,?_,?_,?_,?_⟩
    all_goals change (V (K13.kid a i)) = _ at hW
    · show (V (K13.kid a i)).caller = _; rw [hW]
    · show _ < (V (K13.kid a i)).start; rw [hW]; exact hj.1.2
    · show Down _ _ _ _ (V (K13.kid a i)).start; rw [hW]
      exact ⟨hj.1.1.1,hj.1.1.2.1,lt_of_le_of_ne (not_lt.1 h1) hj.1.1.2.2⟩
    · show Passes _ _ _ _ (V (K13.kid a i)).start (V (K13.kid a i)).goal; rw [hW]
      cases σ <;> exact hS
    · intro l hl
      change Passes _ _ _ _ (V (K13.kid a i)).start l at hl
      show (V (K13.kid a i)).goal ≤ l
      rw [hW] at hl ⊢
      exact Nat.sInf_le (show (V a).Stays w.2.1 (u,σ) l by cases σ <;> exact hl)
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0

theorem start_goal (h : Good w V) (a : S12.Address) (h0 : (V a).start = 0) : (V a).goal = 0 := by
  revert h0
  refine K13.address_cases (fun a => (V a).start = 0 → (V a).goal = 0) (fun _ => h.tour.1.blue.goal) (fun _ => h.tour.1.red.goal) (fun a i _ h0 => ?_) a
  rcases P1855.kid_cases (r := (w.1.1,w.2)) h.tour.1 a i with k | k
  · exact k.2.1
  · obtain ⟨e,h1,-,h3,-⟩ := P2037.kid_run (r := (w.1.1,w.2)) h.tour.1 k.1
    exact absurd h0 (by rw [h3]; exact h1.1.1.1.ne')

variable (H : One w V)
include H

/-- **The goal of an address is the least target which is with it at its start.** -/
theorem goal_least (a : S12.Address) {f : ℕ → ℕ → ℝ≥0} (S : Sep w.2 (V a).caller f) {l : ℕ} (hl : Same f (V a).start l (V a).goal) : (V a).goal ≤ l := by
  suffices key : ∀ a, ∀ f l, Sep w.2 (V a).caller f → Same f (V a).start l (V a).goal → (V a).goal ≤ l from key a f l S hl
  refine K13.address_cases (fun a => ∀ f l, Sep w.2 (V a).caller f → Same f (V a).start l (V a).goal → (V a).goal ≤ l) ?_ ?_ (fun a i _ => ?_)
  · intro f l _ _; rw [H.good.tour.1.blue.goal]; exact Nat.zero_le _
  · intro f l _ _; rw [H.good.tour.1.red.goal]; exact Nat.zero_le _
  · intro f l S hl
    change (V (kid a i)).goal ≤ l
    change Sep w.2 (V (kid a i)).caller f at S
    change Same f (V (kid a i)).start l (V (kid a i)).goal at hl
    by_cases h0 : (V (kid a i)).start = 0
    · rw [start_goal H.good _ h0]; exact Nat.zero_le _
    obtain ⟨σ,e,-,hd,hp,hm⟩ := kid_least H.good a i h0
    rw [e] at S
    obtain ⟨g1,g2⟩ := S.pass hd hp
    obtain ⟨g3,g4⟩ := S.cut g1 g2 hl
    obtain ⟨σ',k1,k2⟩ := S.meet _ _ g3
    rw [g4] at k1 k2
    rw [P2043.down_side (H.g1 _ (P1991.tour_met H.good.tour.1 a)) k1 hd] at k2
    exact hm l k2

omit H in
/-- What covers a route at a time, by the separation times. -/
theorem covers_same {n j : ℕ} {u : ℝ≥0} {b : S12.Address} {f : ℕ → ℕ → ℝ≥0} (S : Sep w.2 n f) (hb : Covers w.2 V n j u b) : Same f u (V b).goal j := by
  obtain ⟨-,-,r,h1,-,-,h2⟩ := hb
  exact ((S.agree _ _ _).1 h2).mono h1.le

/-- **When an address begins**, by the separation times. -/
theorem start_sep {n j : ℕ} {u : ℝ≥0} {b : S12.Address} {f : ℕ → ℕ → ℝ≥0} (S : Sep w.2 n f) (hb : Covers w.2 V n j u b) (hu : 0 < u) :
    (V b).start = u ↔ ∃ i, (i ≠ j ∧ f i j = u) ∧ ∀ h, Same f u h j → i < h := by
  have hg := covers_same S hb
  obtain ⟨rfl,hs,-⟩ := hb
  constructor
  · intro e
    -- b is a child in the same caller
    have key : ∀ b, (V b).start ≠ 0 → ∃ a i, b = kid a i := fun b => by
      refine K13.address_cases (fun b => (V b).start ≠ 0 → ∃ a i, b = kid a i) (fun h => absurd H.good.tour.1.blue.start h) (fun h => absurd H.good.tour.1.red.start h)
        (fun a i _ _ => ⟨a,i,rfl⟩) b
    have h0 : (V b).start ≠ 0 := by rw [e]; exact hu.ne'
    obtain ⟨a,i,rfl⟩ := key b h0
    obtain ⟨σ,e1,e2,hd,hp,-⟩ := kid_least H.good a i h0
    rw [e] at hd hp e2
    rw [e1] at S
    obtain ⟨g1,g2⟩ := S.pass hd hp
    have hgj := S.symm hg
    obtain ⟨g3,g4⟩ := S.cut g1 g2 (S.symm hg)
    refine ⟨(V a).goal,⟨g3,g4⟩,fun l hl => ?_⟩
    obtain ⟨k1,k2⟩ := S.cut g3 g4 hl
    refine lt_of_le_of_ne (goal_least H a S (.inr ?_)) k1
    rw [S.comm, k2]; exact e2
  · rintro ⟨i,⟨h1,h2⟩,h3⟩
    by_contra hne
    have hlt := lt_of_le_of_ne hs hne
    have h4 := h3 _ hg
    obtain ⟨k1,k2⟩ := S.cut h1 h2 hg
    exact absurd (goal_least H b S (l := i) (.inr (by rw [k2]; exact hlt))) (not_le.2 h4)

/-- **When an address is the first one of its caller.** -/
theorem fresh_sep {n j : ℕ} {u : ℝ≥0} {b : S12.Address} {f : ℕ → ℕ → ℝ≥0} (S : Sep w.2 n f) (hb : Covers w.2 V n j u b) :
    (V b).start = 0 ↔ Same f u 0 j := by
  have hg := covers_same S hb
  obtain ⟨rfl,hs,-⟩ := id hb
  constructor
  · intro h; rwa [start_goal H.good b h] at hg
  · intro h
    by_contra h0
    have hg0 := goal_least H b S (l := 0) ((S.trans h (S.symm hg)).mono hs)
    have hb' : Covers w.2 V (V b).caller (V b).goal (V b).start b := by
      obtain ⟨-,-,r,k1,k2,-⟩ := hb
      exact ⟨rfl,le_rfl,r,hs.trans_lt k1,k2,k2,agree_refl _ _ _ _⟩
    obtain ⟨i,-,hi⟩ := (start_sep H S hb' (pos_iff_ne_zero.2 h0)).1 rfl
    have := hi _ (.inl rfl)
    omega

/-! ### In words of the points -/

/-- The route (n,h) has a point of the route (n,j) after the time u. -/
def Beyond (D : Data) (n j : ℕ) (u : ℝ≥0) (h : ℕ) : Prop := ∃ q > u, (q : ℝ≥0∞) < life D n j ∧ track D n j q ∈ route D n h

omit H in
theorem self_mem {D : Data} {n j : ℕ} {q : ℝ≥0} (hq : (q : ℝ≥0∞) < life D n j) : track D n j q ∈ route D n j := ⟨q,hq,rfl⟩

theorem mem_route {n j h : ℕ} {u : ℝ≥0} {f : ℕ → ℕ → ℝ≥0} (hn : Visited V n) (S : Sep w.2 n f) (hu : (u : ℝ≥0∞) < life w.2 n j) :
    track w.2 n j u ∈ route w.2 n h ↔ h = j ∨ u ≤ f h j := by
  constructor
  · rintro ⟨q,hq,e⟩
    obtain ⟨rfl,h1⟩ := H.once n hn h j q u hq hu e
    by_cases hj : h = j
    · exact .inl hj
    · refine .inr (le_of_forall_lt fun t ht => ?_)
      exact ((S.agree _ _ _).1 (h1 t ht)).resolve_left hj
  · rintro (rfl | hle)
    · exact self_mem hu
    · by_cases hj : h = j
      · subst hj; exact self_mem hu
      rcases hle.lt_or_eq with hlt | rfl
      · exact ⟨u,lt_trans (by exact_mod_cast hlt) (S.life h j hj),(((S.agree h j u).2 (.inr hlt)) u le_rfl).1⟩
      · obtain ⟨σ,hd,hp⟩ := S.meet j h (Ne.symm hj)
        rw [S.comm] at hd hp
        obtain ⟨k1,k2⟩ := H.con.keep n hn j σ _ hd h hp
        exact ⟨_,k1,k2⟩

theorem beyond_iff {n j h : ℕ} {u : ℝ≥0} {f : ℕ → ℕ → ℝ≥0} (hn : Visited V n) (S : Sep w.2 n f) (hu : (u : ℝ≥0∞) < life w.2 n j) :
    Beyond w.2 n j u h ↔ Same f u h j := by
  constructor
  · rintro ⟨q,h1,h2,h3⟩
    rcases (mem_route H hn S h2).1 h3 with h | h
    · exact .inl h
    · exact .inr (h1.trans_le h)
  · intro hs
    by_cases hj : h = j
    · subst hj
      obtain ⟨q,h1,h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hu
      exact ⟨q,by exact_mod_cast h1,h2,self_mem h2⟩
    · obtain ⟨q,h1,h2⟩ := exists_between (hs.resolve_left hj)
      have h3 : (q : ℝ≥0∞) < life w.2 n j := by
        have := S.life j h (Ne.symm hj)
        rw [S.comm] at this
        exact lt_trans (by exact_mod_cast h2) this
      exact ⟨q,h1,h3,(mem_route H hn S h3).2 (.inr h2.le)⟩

/-- i leaves the route (n,j) exactly at the time u. -/
def Leaves (D : Data) (n j : ℕ) (u : ℝ≥0) (i : ℕ) : Prop := track D n j u ∈ route D n i ∧ ¬Beyond D n j u i

theorem leaves_iff {n j i : ℕ} {u : ℝ≥0} {f : ℕ → ℕ → ℝ≥0} (hn : Visited V n) (S : Sep w.2 n f) (hu : (u : ℝ≥0∞) < life w.2 n j) :
    Leaves w.2 n j u i ↔ i ≠ j ∧ f i j = u := by
  unfold Leaves
  rw [mem_route H hn S hu, beyond_iff H hn S hu]
  unfold Same
  constructor
  · rintro ⟨h1,h2⟩
    push Not at h2
    exact ⟨h2.1,le_antisymm h2.2 (h1.resolve_left h2.1)⟩
  · rintro ⟨h1,h2⟩
    refine ⟨.inr h2.ge,?_⟩
    push Not; exact ⟨h1,h2.le⟩

/-- There is a break of the route (n,j) at the time u: a target leaves, smaller than all which stay. -/
def Break (D : Data) (n j : ℕ) (u : ℝ≥0) : Prop := ∃ i, Leaves D n j u i ∧ ∀ h, Beyond D n j u h → i < h

theorem start_iff {n j : ℕ} {u : ℝ≥0} {b : S12.Address} (hn : Visited V n) (hb : Covers w.2 V n j u b) (hu : 0 < u) : (V b).start = u ↔ Break w.2 n j u := by
  obtain ⟨a,rfl⟩ := id hn
  obtain ⟨f,S⟩ := exists_sep (H.g1 _ (P1991.tour_met H.good.tour.1 a))
  have hl : (u : ℝ≥0∞) < life w.2 (V a).caller j := by
    obtain ⟨-,-,r,h1,-,h2,-⟩ := hb; exact lt_trans (by exact_mod_cast h1) h2
  rw [start_sep H S hb hu]
  exact exists_congr fun i => and_congr (leaves_iff H hn S hl).symm (forall_congr' fun h => imp_congr (beyond_iff H hn S hl).symm Iff.rfl)

theorem fresh_iff {n j : ℕ} {u : ℝ≥0} {b : S12.Address} (hn : Visited V n) (hb : Covers w.2 V n j u b) : (V b).start = 0 ↔ Beyond w.2 n j u 0 := by
  obtain ⟨a,rfl⟩ := id hn
  obtain ⟨f,S⟩ := exists_sep (H.g1 _ (P1991.tour_met H.good.tour.1 a))
  have hl : (u : ℝ≥0∞) < life w.2 (V a).caller j := by
    obtain ⟨-,-,r,h1,-,h2,-⟩ := hb; exact lt_trans (by exact_mod_cast h1) h2
  rw [fresh_sep H S hb, beyond_iff H hn S hl]

end CriticalFK.P2041
#print axioms CriticalFK.P2041.start_iff
#print axioms CriticalFK.P2041.fresh_iff
