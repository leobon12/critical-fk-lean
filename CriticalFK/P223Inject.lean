import CriticalFK.P223Nodes
import CriticalFK.P223Sweep

/-! P223: two nodes of sweeps with the same germ at a rim point. Deterministic part: components at the rim, prefixes,
and sets which no drawn layer meets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P223
open S10 P214

/-- Some component of the part of a window in a basic ball around a rim point touches the rim. -/
theorem exists_rtouch {E : Window} {i : ℕ} {y : ℂ} (hy : y ∈ frontier (points E)) (hyi : y ∈ (P201.bl i : Set ℂ)) :
    ∃ x, RTouch E (piece E i x) := by
  set G : Window := E ⊓ P201.bl i
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 (P201.bl i).isOpen y hyi
  rw [frontier, show interior (points E) = points E from E.isOpen.interior_eq] at hy
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.1 hy.1 r hr
  have hzB : z ∈ ball y r := by rw [mem_ball, dist_comm]; exact hzy
  have hzG : z ∈ (G : Set ℂ) := ⟨hz, hB hzB⟩
  set K : Set ℂ := connectedComponentIn (G : Set ℂ) z with hK
  have hKo : IsOpen K := G.isOpen.connectedComponentIn
  have hzK : z ∈ K := mem_connectedComponentIn hzG
  have hKG : K ⊆ (G : Set ℂ) := connectedComponentIn_subset _ _
  -- a rim point of the component inside the ball is a rim point of the window
  have key : ∀ p ∈ closure K, p ∉ K → p ∈ (P201.bl i : Set ℂ) → p ∉ points E := by
    intro p hp hpK hpi hpE
    have hpG : p ∈ (G : Set ℂ) := ⟨hpE, hpi⟩
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hp _ (G.isOpen.connectedComponentIn (x := p)) (mem_connectedComponentIn hpG)
    have h1 := connectedComponentIn_eq hq1
    have h2 := connectedComponentIn_eq hq2
    exact hpK (by rw [hK, h2, ← h1]; exact mem_connectedComponentIn hpG)
  obtain ⟨y', hy'B, hy'F⟩ : (ball y r ∩ frontier K).Nonempty :=
    ball_frontier (convex_ball y r).isPreconnected ⟨z, hzB, hzK⟩ ⟨y, mem_ball_self hr, fun h => hy.2 (hKG h).1⟩
  rw [frontier, hKo.interior_eq] at hy'F
  obtain ⟨x, hx⟩ := P202.denseRange_rationalPoint.exists_mem_open hKo ⟨z, hzK⟩
  have hpiece : (points (piece E i x) : Set ℂ) = K := by
    show connectedComponentIn (G : Set ℂ) (rationalPoint x) = K
    rw [hK, connectedComponentIn_eq hx]
  refine ⟨x, fun k => ?_⟩
  obtain ⟨r', hr', hB'⟩ := Metric.isOpen_iff.1 (P201.bl i).isOpen y' (hB hy'B)
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨p, hpK, hpy⟩ := Metric.mem_closure_iff.1 hy'F.1 (min (r' / 2) (1 / ((k : ℝ) + 1))) (lt_min (by linarith) hk)
  have hcl : IsClosed Kᶜ := hKo.isClosed_compl
  have hne : (Kᶜ).Nonempty := ⟨y', hy'F.2⟩
  obtain ⟨p', hp', hd⟩ := hcl.exists_infDist_eq_dist hne p
  set s := infDist p Kᶜ
  have hs : 0 < s := by
    rw [← hcl.notMem_iff_infDist_pos hne]; exact fun h => h hpK
  have hsy : s ≤ dist y' p := (infDist_le_dist_of_mem hy'F.2).trans (dist_comm _ _).le
  have hsub : ball p s ⊆ K := by
    have := ball_infDist_subset_compl (x := p) (s := Kᶜ); rwa [compl_compl] at this
  have hp'c : p' ∈ closure K := by
    refine closure_mono hsub ?_
    rw [closure_ball p hs.ne', mem_closedBall, dist_comm, ← hd]
  have hp'i : p' ∈ (P201.bl i : Set ℂ) := by
    refine hB' ?_
    have h1 := hpy.trans_le (min_le_left _ _)
    have h2 := dist_triangle p' p y'
    rw [mem_ball]
    rw [dist_comm p' p, ← hd, dist_comm p y'] at h2
    linarith
  have hp'E := key p' hp'c hp' hp'i
  obtain ⟨q, hq⟩ := P201.rat_dense (z := p) (show 0 < s / 10 by positivity)
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show s / 3 < s / 2 by linarith)
  refine ⟨q, ρ, by exact_mod_cast (show (0 : ℝ) < s / 3 by positivity).trans h1, ?_, ?_, ?_⟩
  · have := hpy.trans_le (min_le_right _ _); linarith
  · rw [hpiece]
    refine Subset.trans (fun u hu => ?_) hsub
    rw [mem_ball] at hu ⊢
    linarith [dist_triangle u (rationalPoint q) p]
  · intro h
    refine hp'E (h ?_)
    rw [mem_closedBall]
    have h3 := dist_triangle p' p (rationalPoint q)
    rw [dist_comm p' p, ← hd, dist_comm p] at h3
    linarith

theorem bad_of {E : Window} {A : Layer} {i j : ℕ} {y : ℂ} (hy : y ∈ frontier (points E)) (hyi : y ∈ (P201.bl i : Set ℂ))
    {D : Set ℂ} (hD : D ⊆ points (cell E A j)) (hO : points E ∩ (P201.bl i : Set ℂ) ⊆ D) (hj : CellIndex E A j) :
    (E, A) ∈ bad := by
  obtain ⟨x, hx⟩ := exists_rtouch hy hyi
  refine ⟨i, x, j, hx, hj, fun z hz => hD (hO ?_)⟩
  exact (P201.cmp_le (E ⊓ P201.bl i) x hz :)

/-- The rim point belongs to the rim of every window with the same germ. -/
theorem frontier_germ {D E : Window} {i : ℕ} {y : ℂ} (hO : points D ∩ (P201.bl i : Set ℂ) = points E ∩ (P201.bl i : Set ℂ))
    (hy : y ∈ frontier (points D)) (hyi : y ∈ (P201.bl i : Set ℂ)) : y ∈ frontier (points E) := by
  rw [frontier, show interior (points D) = points D from D.isOpen.interior_eq] at hy
  rw [frontier, show interior (points E) = points E from E.isOpen.interior_eq]
  refine ⟨mem_closure_iff.2 fun o ho hyo => ?_, fun h => hy.2 (hO.symm.subset ⟨h, hyi⟩).1⟩
  obtain ⟨z, hz, hzD⟩ := mem_closure_iff.1 hy.1 _ (ho.inter (P201.bl i).isOpen) ⟨hyo, hyi⟩
  exact ⟨z, hz.1, (hO.subset ⟨hzD, hz.2⟩).1⟩

/-! ### Descendants -/

variable {c : ℝ}

theorem fold_domain_le (a : List ℕ) : ∀ N : HalfNode, (a.foldl (nextHalf c) N).domain ≤ N.domain := by
  induction a with
  | nil => intro N; exact le_rfl
  | cons i a ih => intro N; exact (ih _).trans (P202.cell_le' _ _ _)

theorem fold_child {N : HalfNode} {i : ℕ} {a : List ℕ} (h : ((i :: a).foldl (nextHalf c) N).present = true) :
    Live N ∧ CellIndex N.domain (lay N) i := by
  have h1 : (nextHalf c N i).present = true := foldl_present c a _ h
  have h2 := of_decide_eq_true h1
  exact ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩

/-- Present descendants with a common point are comparable. -/
theorem fold_prefix : ∀ (a b : List ℕ) (N : HalfNode), (a.foldl (nextHalf c) N).present = true →
    (b.foldl (nextHalf c) N).present = true → ∀ z, z ∈ points (a.foldl (nextHalf c) N).domain →
      z ∈ points (b.foldl (nextHalf c) N).domain → a <+: b ∨ b <+: a := by
  intro a
  induction a with
  | nil => intro b N _ _ z _ _; exact Or.inl List.nil_prefix
  | cons i a ih =>
    intro b N ha hb z hza hzb
    cases b with
    | nil => exact Or.inr List.nil_prefix
    | cons j b =>
      have h1 : z ∈ points (cell N.domain (lay N) i) := fold_domain_le a (nextHalf c N i) hza
      have h2 : z ∈ points (cell N.domain (lay N) j) := fold_domain_le b (nextHalf c N j) hzb
      obtain rfl := P202.cell_unique h1 h2
      exact (ih b (nextHalf c N i) ha hb z hza hzb).imp
        (fun h => (List.prefix_cons_inj i).2 h) fun h => (List.prefix_cons_inj i).2 h

/-- A connected set in the window which no layer of a live node meets stays in every node it meets. -/
theorem fold_conn {X : Set ℂ} (hX : IsPreconnected X) : ∀ (a : List ℕ) (N : HalfNode),
    (a.foldl (nextHalf c) N).present = true → X ⊆ points N.domain →
    (∀ b : List ℕ, Live (b.foldl (nextHalf c) N) → Disjoint X (lay (b.foldl (nextHalf c) N)).trace) →
    (X ∩ points (a.foldl (nextHalf c) N).domain).Nonempty → X ⊆ points (a.foldl (nextHalf c) N).domain := by
  intro a
  induction a with
  | nil => intro N _ h _ _; exact h
  | cons i a ih =>
    intro N ha hN hd hne
    obtain ⟨hl, hi⟩ := fold_child ha
    refine ih (nextHalf c N i) ha ?_ (fun b hb => hd (i :: b) hb) hne
    obtain ⟨z, hzX, hz⟩ := hne
    have hz1 : z ∈ points (cell N.domain (lay N) i) := fold_domain_le a (nextHalf c N i) hz
    show X ⊆ points (cell N.domain (lay N) i)
    rw [P202.points_cell hi] at hz1 ⊢
    rw [connectedComponentIn_eq hz1]
    exact hX.subset_connectedComponentIn hzX fun x hx => ⟨hN hx, disjoint_left.1 (hd [] hl) hx⟩

variable {V : Window} {m : ℝ} {T : Fld V}

/-- What the almost sure statement gives for a node. -/
theorem no_bad (hT : ∀ n, T ∉ ev bad c n V m) {a : List ℕ} (ha : Live (from' c V m T a)) :
    ((from' c V m T a).domain, lay (from' c V m T a)) ∉ bad := fun h => hT a.length ⟨a, rfl, ha, h⟩

theorem from_append (a b : List ℕ) : from' c V m T (a ++ b) = b.foldl (nextHalf c) (from' c V m T a) := by
  simp only [from', List.foldl_append]

/-- **One sweep**: the germ at a rim point determines the address. -/
theorem prefix_eq (hT : ∀ n, T ∉ ev bad c n V m) {a b : List ℕ} (hb : (from' c V m T b).present = true) {i : ℕ} {y : ℂ}
    (hO : points (from' c V m T a).domain ∩ (P201.bl i : Set ℂ) = points (from' c V m T b).domain ∩ (P201.bl i : Set ℂ))
    (hy : y ∈ frontier (points (from' c V m T a).domain)) (hyi : y ∈ (P201.bl i : Set ℂ)) (h : a <+: b) : a = b := by
  obtain ⟨r, rfl⟩ := h
  cases r with
  | nil => simp
  | cons j r =>
    exfalso
    rw [from_append] at hb hO
    obtain ⟨hl, hj⟩ := fold_child hb
    exact no_bad hT hl (bad_of (i := i) hy hyi (fold_domain_le r (nextHalf c (from' c V m T a) j))
      (fun z hz => (hO.subset hz).1) hj)

theorem germ_nonempty {D : Window} {i : ℕ} {y : ℂ} (hy : y ∈ frontier (points D)) (hyi : y ∈ (P201.bl i : Set ℂ)) :
    ∃ z, z ∈ points D ∧ z ∈ (P201.bl i : Set ℂ) := by
  obtain ⟨z, hz, hzD⟩ := mem_closure_iff.1 hy.1 _ (P201.bl i).isOpen hyi
  exact ⟨z, hzD, hz⟩

theorem same_sweep (hT : ∀ n, T ∉ ev bad c n V m) {a b : List ℕ} (ha : (from' c V m T a).present = true)
    (hb : (from' c V m T b).present = true) {i : ℕ} {y : ℂ}
    (hO : points (from' c V m T a).domain ∩ (P201.bl i : Set ℂ) = points (from' c V m T b).domain ∩ (P201.bl i : Set ℂ))
    (hy : y ∈ frontier (points (from' c V m T a).domain)) (hyi : y ∈ (P201.bl i : Set ℂ)) : a = b := by
  obtain ⟨z, hz, hzi⟩ := germ_nonempty hy hyi
  rcases fold_prefix a b _ ha hb z hz (hO.subset ⟨hz, hzi⟩).1 with h | h
  · exact prefix_eq hT hb hO hy hyi h
  · exact (prefix_eq hT ha hO.symm (frontier_germ hO hy hyi) hyi h).symm

/-- **Two sweeps**, the second in a window which the layers of the first do not meet. -/
theorem two_sweeps (hT : ∀ n, T ∉ ev bad c n V m) {c₂ m₂ : ℝ} {V₂ : Window} {T₂ : Fld V₂}
    (hT₂ : ∀ n, T₂ ∉ ev bad c₂ n V₂ m₂) (hV : V₂ ≤ V) (hc : IsPreconnected (points V₂))
    (hd : ∀ b, Live (from' c V m T b) → Disjoint (points V₂) (lay (from' c V m T b)).trace) {a b : List ℕ}
    (ha : (from' c V m T a).present = true) (hb : (from' c₂ V₂ m₂ T₂ b).present = true) {i : ℕ} {y : ℂ}
    (hO : points (from' c V m T a).domain ∩ (P201.bl i : Set ℂ) =
      points (from' c₂ V₂ m₂ T₂ b).domain ∩ (P201.bl i : Set ℂ))
    (hy : y ∈ frontier (points (from' c V m T a).domain)) (hyi : y ∈ (P201.bl i : Set ℂ)) (hf : b = [] → a = []) :
    False := by
  obtain ⟨z, hz, hzi⟩ := germ_nonempty hy hyi
  have h2 : points (from' c₂ V₂ m₂ T₂ b).domain ⊆ points V₂ := from_domain_le _ _ _ _ _
  have hz2 := h2 (hO.subset ⟨hz, hzi⟩).1
  have hX : points V₂ ⊆ points (from' c V m T a).domain := fold_conn hc a _ ha hV hd ⟨z, hz2, hz⟩
  by_cases hl : Live (from' c V m T a)
  · -- the smaller window is in one cell
    have h3 := hd a hl
    obtain ⟨j, hj⟩ := P202.exists_cell (V := (from' c V m T a).domain) (A := lay (from' c V m T a))
      ⟨hz, disjoint_left.1 h3 hz2⟩
    have hi := P202.index_of_mem hj
    refine no_bad hT hl (bad_of (i := i) hy hyi (D := points V₂) ?_ (fun x hx => h2 (hO.subset hx).1) hi)
    rw [P202.points_cell hi] at hj ⊢
    rw [connectedComponentIn_eq hj]
    exact hc.subset_connectedComponentIn hz2 fun x hx => ⟨hX hx, disjoint_left.1 h3 hx⟩
  · -- a terminal node
    have hane : a ≠ [] := fun h => hl (by rw [h]; exact ⟨rfl, rfl⟩)
    cases b with
    | nil => exact hane (hf rfl)
    | cons j r =>
      obtain ⟨hl2, hj⟩ := fold_child hb
      have hO2 : points (from' c V m T a).domain ∩ (P201.bl i : Set ℂ) = points V₂ ∩ (P201.bl i : Set ℂ) :=
        Subset.antisymm (fun x hx => ⟨h2 (hO.subset hx).1, hx.2⟩) fun x hx => ⟨hX hx.1, hx.2⟩
      exact no_bad (a := []) hT₂ hl2 (bad_of (i := i) (frontier_germ hO2 hy hyi) hyi
        (fold_domain_le r (nextHalf c₂ (from' c₂ V₂ m₂ T₂ []) j))
        (fun x hx => (hO.subset (hO2.symm.subset hx)).1) hj)

end CriticalFK.P223
