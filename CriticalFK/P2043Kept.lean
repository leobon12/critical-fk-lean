import CriticalFK.P2043Same
import CriticalFK.P1991Contacts

/-! P2043, part 8: **one typical exploration** satisfies `Solo`: sides are 0 after the end (`dead_of`), a target is on the rim of an address exactly if it lies on its closed cell (`kept_of`; the
separation times of the targets, `P2037.Split`, are an ultrametric), and all targets of a fresh caller lie on its cell (`whole_of`). Deterministic, from `P1991.Good1`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (nodeAt lifeOf sideOf core kid)
open P1991 (Good1 Contacts Down Passes)
open P2037 (Same)
open P1862 (marks filling br)

variable {w : Full} {V : Visits}

/-- A child which keeps the caller: the cut is a negative jump and the new goal stays on the piece. -/
theorem kid_go (h : Good w V) (a : S12.Address) (i : ℕ) (h0 : (V (kid a i)).start ≠ 0) :
    ∃ σ, (V a).Cut w.2.1 i ((V (kid a i)).start,σ) ∧ (V (kid a i)).caller = (V a).caller ∧
      Down w.2 (V a).caller (V a).goal σ (V (kid a i)).start ∧ Passes w.2 (V a).caller (V a).goal σ (V (kid a i)).start (V (kid a i)).goal := by
  obtain ⟨⟨u,σ⟩,hj,c,-,hW⟩ := h.tour.1.children a i
  change (V (K13.kid a i)).start ≠ 0 at h0
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0
  · have hS : (V a).Stays w.2.1 (u,σ) (sInf {i | (V a).Stays w.2.1 (u,σ) i}) := Nat.sInf_mem (s := {i | (V a).Stays w.2.1 (u,σ) i}) h2
    refine ⟨σ,?_,?_,?_,?_⟩
    all_goals change (V (K13.kid a i)) = _ at hW
    · show (V a).Cut w.2.1 i ((V (K13.kid a i)).start,σ); rw [hW]; exact hj
    · show (V (K13.kid a i)).caller = _; rw [hW]
    · show Down _ _ _ _ (V (K13.kid a i)).start; rw [hW]
      exact ⟨hj.1.1.1,hj.1.1.2.1,lt_of_le_of_ne (not_lt.1 h1) hj.1.1.2.2⟩
    · show Passes _ _ _ _ (V (K13.kid a i)).start (V (K13.kid a i)).goal; rw [hW]
      cases σ <;> exact hS
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0

theorem label_iff (h : Good w V) (hF : Finish w V) (a : S12.Address) (i : ℕ) :
    (V a).label w.2.1 i < 1 ↔ rimSpot w.2 (V a).caller (V a).goal (V a).start i ≠ none := by
  obtain ⟨p,-,hs⟩ := node_shows h.tour a
  rw [← offset_some hs, offset_eq hs hF, Option.isSome_iff_ne_none]

theorem good1_corner {r : P1832.Tour} {n : ℕ} (G : Good1 r n) (j : ℕ) : S07.CornerRegular (S07.branchPath (K13.branchOf r.2.1 n j)) := by
  obtain ⟨τ,S⟩ := G.rim.split; exact S.corner j

/-- Two negative jumps at one time are on one side. -/
theorem down_side {r : P1832.Tour} {n : ℕ} (G : Good1 r n) {j : ℕ} {σ σ' : S07.Side} {t : ℝ≥0} (h : Down r.2 n j σ t) (h' : Down r.2 n j σ' t) : σ = σ' := by
  have hc := (good1_corner G j).2.2.2.2.2.2 t
  have h1 : S07.sideJump (S07.branchPath (K13.branchOf r.2.1 n j)) σ t ≠ 0 := h.2.2.ne
  have h2 : S07.sideJump (S07.branchPath (K13.branchOf r.2.1 n j)) σ' t ≠ 0 := h'.2.2.ne
  cases σ <;> cases σ' <;> simp_all

/-- The separation times. -/
theorem exists_sep {r : P1832.Tour} {n : ℕ} (G : Good1 r n) : ∃ f : ℕ → ℕ → ℝ≥0,
    (∀ j l σ t, Down r.2 n j σ t → (Passes r.2 n j σ t l ↔ j ≠ l ∧ f j l = t)) ∧
    (∀ j l, j ≠ l → ∃ σ, Down r.2 n j σ (f j l) ∧ Passes r.2 n j σ (f j l) l) ∧
    (∀ {t i j}, Same f t i j → Same f t j i) ∧ (∀ {t i j k}, Same f t i j → Same f t j k → Same f t i k) := by
  obtain ⟨f,S⟩ := G.rim.split
  have ex : ∀ j l, j ≠ l → ∃ σ, Down r.2 n j σ (f j l) ∧ Passes r.2 n j σ (f j l) l := fun j l hjl => by
    obtain ⟨σ,h1,h2,h3⟩ := S.stay j l hjl
    exact ⟨σ,⟨h1.1,h1.2.1,h2⟩,by cases σ <;> exact h3⟩
  refine ⟨f,fun j l σ t hd => ⟨fun hp => ?_,?_⟩,ex,fun h => S.same_symm h,fun h h' => S.same_trans h h'⟩
  · exact S.of_stay j l (t,σ) ⟨hd.1,hd.2.1,hd.2.2.ne⟩ (by cases σ <;> exact hp)
  · rintro ⟨hjl,rfl⟩
    obtain ⟨σ',h1,h2⟩ := ex j l hjl
    rw [down_side G hd h1]; exact h2

/-- **Kept.** -/
theorem kept_of (h : Good w V) (hF : Finish w V) (G : ∀ n, K13.Met w.2.1 n → Good1 (w.1.1,w.2) n)
    (hW : ∀ a, (V a).start = 0 → ∀ i, aim w.2 (V a).caller i ∈ core .marks w.1.1 a) : Kept w V := by
  have C := P1991.contacts_of G h.tour
  have fresh : ∀ a, (V a).start = 0 → ∀ i, (V a).label w.2.1 i < 1 ↔ aim w.2 (V a).caller i ∈ core .marks w.1.1 a := fun a h0 i => by
    refine iff_of_true ?_ (hW a h0 i)
    rw [label_iff h hF, Ne, C.gone _ ⟨a,rfl⟩ _ _ (hF.starts a)]
    rintro ⟨t,ht,σ,hd,-⟩
    rw [h0] at ht
    exact absurd hd.1 (not_lt.2 ht)
  have key : ∀ a i, (V (kid a i)).start ≠ 0 → ∀ l, (V (kid a i)).label w.2.1 l < 1 ↔ aim w.2 (V (kid a i)).caller l ∈ core .marks w.1.1 (kid a i) := fun a i h0 l => by
    obtain ⟨σ,hc,e,hd,hp⟩ := kid_go h a i h0
    have hv : Visited V (V a).caller := ⟨a,rfl⟩
    rw [label_iff h hF, h.births.core _ _ _ _ hc, e, ← C.stays _ hv _ _ _ hd, Ne, C.gone _ hv _ _ (by have := hF.starts (kid a i); rwa [e] at this)]
    obtain ⟨f,h1,h2,h3,h4⟩ := exists_sep (G _ (P1991.tour_met h.tour.1 a))
    set u := (V (kid a i)).start
    set j := (V a).goal
    set g := (V (kid a i)).goal
    obtain ⟨hjg,hu⟩ := (h1 _ _ _ _ hd).1 hp
    have hns : ¬Same f u j g := by rw [← hu]; exact P2037.not_same hjg
    rw [h1 _ _ _ _ hd]
    -- not cut off from the new goal: not separated from it at the time u
    have hx : (¬∃ t ≤ u, ∃ σ, Down w.2 (V a).caller g σ t ∧ Passes w.2 (V a).caller g σ t l) ↔ Same f u g l := by
      constructor
      · intro hn
        by_cases hgl : g = l
        · exact .inl hgl
        · refine .inr (lt_of_not_ge fun hle => hn ?_)
          obtain ⟨σ',k1,k2⟩ := h2 g l hgl
          exact ⟨_,hle,σ',k1,k2⟩
      · rintro hs ⟨t,ht,σ',k1,k2⟩
        obtain ⟨k3,k4⟩ := (h1 _ _ _ _ k1).1 k2
        rcases hs with hs | hs
        · exact k3 hs
        · exact absurd (k4 ▸ ht) (not_le.2 hs)
    rw [hx]
    constructor
    · intro hs
      refine ⟨fun e' => hns (h3 (e' ▸ hs)),?_⟩
      refine le_antisymm (not_lt.1 fun hlt => hns (h4 (.inr hlt) (h3 hs))) (not_lt.1 fun hlt => ?_)
      have a1 : Same f (f j l) j g := .inr (hu ▸ hlt)
      have a2 := h4 a1 (hs.mono hlt.le)
      by_cases hjl : j = l
      · exact hns (h3 (hjl ▸ hs))
      · exact P2037.not_same hjl a2
    · rintro ⟨hjl,e'⟩
      by_contra hs
      -- both g and l leave j at the time u, on one side
      have hgl : g ≠ l := fun x => hs (.inl x)
      obtain ⟨τ,S⟩ := (G _ (P1991.tour_met h.tour.1 a)).rim.split
      have sep : ∀ {x y : ℕ} {t : ℝ≥0}, x ≠ y → f x y = t → τ x y = t := fun {x y t} hxy hf => by
        obtain ⟨σ',k1,k2⟩ := h2 x y hxy
        have := (S.of_stay x y (f x y,σ') ⟨k1.1,k1.2.1,k1.2.2.ne⟩ (by cases σ' <;> exact k2)).2
        exact this.trans hf
      have := S.later j g l hjg hjl hgl ((sep hjg hu).trans (sep hjl e').symm)
      rw [sep hjg hu, sep hgl rfl] at this
      exact hs (.inr this)
  refine K13.address_cases _ (fun i => fresh [] h.tour.1.blue.start i) (fun i => fresh [0] h.tour.1.red.start i) fun a i _ => ?_
  by_cases h0 : (V (kid a i)).start = 0
  · exact fresh _ h0
  · exact key a i h0

/-- **Whole.** -/
theorem whole_of (h : Good w V) (hE : ∀ n, K13.Met w.2.1 n → ∀ k, K13.target w.2.1 n k ∈ S04.boundaryCircle) :
    ∀ a, (V a).start = 0 → ∀ i, aim w.2 (V a).caller i ∈ core .marks w.1.1 a := by
  intro a h0 i
  have hp : (V a).part = Metric.ball 0 1 := by
    revert h0
    refine K13.address_cases (fun a => (V a).start = 0 → (V a).part = Metric.ball 0 1) (fun _ => h.tour.1.blue.part) (fun _ => h.tour.1.red.part) (fun a i _ h0 => ?_) a
    rcases P1855.kid_cases (r := (w.1.1,w.2)) h.tour.1 a i with k | k
    · exact k.2.2.2.1
    · have := (P2037.kid_run (r := (w.1.1,w.2)) h.tour.1 k.1)
      obtain ⟨e,h1,-,h3,-⟩ := this
      exact absurd h0 (by rw [h3]; exact h1.1.1.1.ne')
  have hc : core .marks w.1.1 a = closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) := (h.tour.2 a).2.1
  rw [hc, hp]
  refine image_closure_subset_closure_image (K13.quantum w.2.1 (V a).caller).continuous_embed ⟨K13.target w.2.1 (V a).caller i,?_,rfl⟩
  rw [closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.2 (le_of_eq (hE _ (P1991.tour_met h.tour.1 a) i))

/-- **Dead.** -/
theorem dead_of (h : Tour w V) (G : ∀ n, K13.Met w.2.1 n → Good1 (w.1.1,w.2) n) : Dead w := by
  intro a p hp k t ht
  obtain ⟨p₀,hp₀,hs⟩ := node_shows h a
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  have hc := (good1_corner (G _ (P1991.tour_met h.1 a)) (V a).goal).2.2.2.2.2.1 ((V a).start + t) (by
    have hl : lifeOf p₀ = _ := hs.life
    rw [hl] at ht
    rw [ENNReal.coe_add, add_comm]
    exact tsub_le_iff_right.1 ht)
  have h0 : ∀ σ, (V a).len w.2.1 σ ((V a).start + t) = 0 := fun σ => by
    have hc' : ((V a).path w.2.1).2.val ((V a).start + t) = 0 := hc
    unfold K13.Visit.len S07.sidePath
    rw [hc']; cases σ <;> rfl
  obtain ⟨s1,s2⟩ := hs.sides t
  fin_cases k
  · exact s1.trans (h0 _)
  · exact s2.trans (h0 _)

/-- **One typical exploration.** -/
theorem solo_of (h : Good w V) (hF : Finish w V) (G : ∀ n, K13.Met w.2.1 n → Good1 (w.1.1,w.2) n)
    (hE : ∀ n, K13.Met w.2.1 n → ∀ k, K13.target w.2.1 n k ∈ S04.boundaryCircle) : Solo w V :=
  ⟨dead_of h.tour G,kept_of h hF G (whole_of h hE),whole_of h hE⟩

end CriticalFK.P2043
#print axioms CriticalFK.P2043.solo_of
