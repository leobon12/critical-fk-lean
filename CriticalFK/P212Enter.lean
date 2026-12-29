import CriticalFK.P212Found
import CriticalFK.P212Local
import CriticalFK.P212Tours

/-! P212: a piece off the found set of one line which another line of the fan enters reaches an arc of the circle. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal
namespace CriticalFK.P212
open S10 P211

/-- The deterministic content of `LoopTours` for one line `q` to `y` and its exploration `β`. -/
structure Tour (c : ℝ) (h : Fld dWin) (y : ℂ) (g : S05.Geometry) (β : ℝ≥0 → ℂ) (q : Curve) : Prop where
  cont : Continuous β
  lim : Tendsto β atTop (𝓝 y)
  line : q.trace = insert (pt y) (pt '' (β '' (inExcursion g)ᶜ))
  loop : ∀ n a b, g.excursion n = some (a, b) →
    S05.IsLoopTour β a b ∧ Disjoint (β '' Ioo a b) (β '' Icc 0 a) ∧
    ∃ k ∈ metLoops dWin (fullLayer dWin c h) q.trace, frontier (points (cell dWin (fullLayer dWin c h) k)) = β '' Icc a b
  all : ∀ k ∈ metLoops dWin (fullLayer dWin c h) q.trace, ∃ n a b, g.excursion n = some (a, b) ∧
    frontier (points (cell dWin (fullLayer dWin c h) k)) = β '' Icc a b

variable {c : ℝ} {h : Fld dWin} {y : ℂ} {g : S05.Geometry} {β : ℝ≥0 → ℂ} {q : Curve}

/-- Images of closed sets of times are closed with the target. -/
theorem Tour.closed (T : Tour c h y g β q) {S : Set ℝ≥0} (hS : IsClosed S) : IsClosed (insert y (β '' S)) := by
  have h1 : Tendsto (fun s : S => β s) (cocompact S) (𝓝 y) := by
    have h2 : Tendsto (Subtype.val : S → ℝ≥0) (cocompact S) (cocompact ℝ≥0) :=
      hS.isClosedEmbedding_subtypeVal.tendsto_cocompact
    have h3 : cocompact ℝ≥0 ≤ atTop := cocompact_le_atTop
    exact (T.lim.mono_left h3).comp h2
  have h4 := h1.isCompact_insert_range_of_cocompact (T.cont.comp continuous_subtype_val)
  have h5 : range (fun s : S => β s) = β '' S := by ext z; simp
  exact (h5 ▸ h4).isClosed

/-- The found set is the range of the exploration. -/
theorem Tour.found (T : Tour c h y g β q) : found c h q = insert y (range β) := by
  apply Subset.antisymm
  · rintro z (hz | hz)
    · have hz' : pt z ∈ q.trace := hz
      rw [T.line] at hz'
      rcases hz' with e | ⟨_, ⟨t, -, rfl⟩, e⟩
      · exact Or.inl (inj_pt e)
      · exact Or.inr ⟨t, inj_pt e⟩
    · obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨m, a, b, -, e⟩ := T.all n hn
      rw [e] at hz
      exact Or.inr (image_subset_range _ _ hz)
  · rintro z (rfl | ⟨t, rfl⟩)
    · exact Or.inl (by show pt z ∈ q.trace; rw [T.line]; exact Or.inl rfl)
    · by_cases ht : t ∈ inExcursion g
      · obtain ⟨n, a, b, hn, hab⟩ := ht
        obtain ⟨-, -, k, hk, e⟩ := T.loop n a b hn
        exact Or.inr (mem_iUnion₂.2 ⟨k, hk, e ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab)⟩)
      · exact Or.inl (by show pt (β t) ∈ q.trace; rw [T.line]; exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ht)))

theorem Tour.found_closed (T : Tour c h y g β q) : IsClosed (P212.found c h q) := by
  rw [T.found, ← image_univ]; exact T.closed isClosed_univ

/-- Off the line the found set is locally one rim. -/
theorem Tour.near (T : Tour c h y g β q) (H : Loops c h) {n : ℕ}
    (hn : n ∈ metLoops dWin (fullLayer dWin c h) q.trace) {v : ℂ}
    (hv : v ∈ frontier (points (cell dWin (fullLayer dWin c h) n))) (hq : pt v ∉ q.trace) :
    ∃ O : Set ℂ, IsOpen O ∧ v ∈ O ∧ O ∩ P212.found c h q ⊆ frontier (points (cell dWin (fullLayer dWin c h) n)) := by
  set I : Set ℝ≥0 := {s | ∃ m a b, g.excursion m = some (a, b) ∧ s ∈ Ioo a b ∧
    frontier (points (cell dWin (fullLayer dWin c h) n)) = β '' Icc a b} with hI
  have hIo : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨m, a, b, h1, h2, h3⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds h2) fun t ht => ⟨m, a, b, h1, ht, h3⟩
  refine ⟨(insert y (β '' Iᶜ))ᶜ, (T.closed hIo.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact hq (by rw [T.line]; exact Or.inl rfl)
    · by_cases ht : s ∈ inExcursion g
      · obtain ⟨m, a, b, h1, h2⟩ := ht
        obtain ⟨-, -, k, hk, e⟩ := T.loop m a b h1
        have hk1 : β s ∈ frontier (points (cell dWin (fullLayer dWin c h) k)) := e ▸ mem_image_of_mem _ (Ioo_subset_Icc_self h2)
        have hkn : k = n := by
          by_contra hne
          exact disjoint_left.1 (H.dis k n hk.1 hn.1 hne) (frontier_subset_closure hk1) (frontier_subset_closure hv)
        subst hkn
        exact hs ⟨m, a, b, h1, h2, e⟩
      · exact hq (by rw [T.line]; exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ht)))
  · rintro z ⟨hz, hzf⟩
    rw [T.found] at hzf
    rcases hzf with rfl | ⟨s, rfl⟩
    · exact absurd (Or.inl rfl) hz
    · by_cases hs : s ∈ I
      · obtain ⟨m, a, b, h1, h2, h3⟩ := hs
        rw [h3]; exact mem_image_of_mem _ (Ioo_subset_Icc_self h2)
      · exact absurd (Or.inr ⟨s, hs, rfl⟩) hz

theorem cell_fr_off {n : ℕ} {z : ℂ} (hz : z ∈ points (cell dWin (fullLayer dWin c h) n)) :
    z ∉ frontier (points (cell dWin (fullLayer dWin c h) n)) := fun k => k.2 (by
  rwa [cell_int])

/-- The inside of a loop is off every found set. -/
theorem cell_free (hq : OnLayer c h q) (H : Loops c h) {n : ℕ} (hn : CellIndex dWin (fullLayer dWin c h) n) :
    points (cell dWin (fullLayer dWin c h) n) ⊆ D \ P212.found c h q := by
  intro z hz
  have hzD := H.ins n hn (subset_closure hz)
  refine ⟨hzD, ?_⟩
  rintro (k | k)
  · exact (P214.cell_subset _ _ _ hz).2 (hq.2 z hzD k)
  · obtain ⟨m, hm, k⟩ := mem_iUnion₂.1 k
    by_cases e : n = m
    · subst e; exact cell_fr_off hz k
    · exact disjoint_left.1 (H.dis n m hn hm.1 e) (subset_closure hz) (frontier_subset_closure k)

/-- The rim of a loop which `q` meets is a Jordan curve. -/
theorem Tour.jordan (T : Tour c h y g β q) {n : ℕ} (hn : n ∈ metLoops dWin (fullLayer dWin c h) q.trace) (H : Loops c h) :
    ∃ e : ℂ ≃ₜ ℂ, e '' sphere 0 1 = frontier (points (cell dWin (fullLayer dWin c h) n)) ∧
      e '' ball 0 1 = points (cell dWin (fullLayer dWin c h) n) := by
  obtain ⟨m, a, b, h1, h2⟩ := T.all n hn
  refine jordan_homeo (cell dWin (fullLayer dWin c h) n).isOpen (P211.cell_preconn _ _ _) ⟨_, cell_nonempty hn.1⟩
    ((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset (subset_closure.trans (H.ins n hn.1))) ?_
  rw [h2]
  exact tour_jordan T.cont (T.loop m a b h1).1

/-- **A piece which another line enters reaches an open part of the circle.** -/
theorem Tour.enter (T : Tour c h y g β q) (H : Loops c h) {p : Curve} (hp : OnLayer c h p) (hq : OnLayer c h q)
    (hs : TargetSeparation dWin p q) (hi : p.Simple) {y' : ℂ} (hy' : ‖y'‖ = 1) (hf : p.finish = pt y')
    {z₀ : ℂ} (hne : ¬ Disjoint (piece (P212.found c h q) z₀) (P212.found c h p)) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ r > 0, ball v r ∩ D ⊆ piece (P212.found c h q) z₀ := by
  set U := piece (P212.found c h q) z₀ with hU
  have hFc := T.found_closed
  have hUo : IsOpen U := (isOpen_ball.sdiff hFc).connectedComponentIn
  have hUD : U ⊆ D \ P212.found c h q := piece_sub _ _
  have grow : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ D \ P212.found c h q → (C ∩ U).Nonempty → C ⊆ U := by
    rintro C hC hCs ⟨x, hx, hxU⟩
    rw [hU, piece, connectedComponentIn_eq hxU]
    exact hC.subset_connectedComponentIn hx hCs
  obtain ⟨z, hzU, hzp⟩ := not_disjoint_iff.1 hne
  -- a point of the line itself
  obtain ⟨w₀, hw₀U, hw₀p⟩ : ∃ w ∈ U, pt w ∈ p.trace := by
    rcases hzp with k | k
    · exact ⟨z, hzU, k⟩
    · obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 k
      have hnq : n ∉ metLoops dWin (fullLayer dWin c h) q.trace := fun k =>
        (hUD hzU).2 (Or.inr (mem_iUnion₂.2 ⟨n, k, hzn⟩))
      obtain ⟨hn1, _, ⟨w, hw, rfl⟩, hwp⟩ := hn
      exact ⟨w, grow (P211.cell_preconn _ _ _).closure (loop_free hq H hn1 hnq) ⟨z, frontier_subset_closure hzn, hzU⟩
        (frontier_subset_closure hw), hwp⟩
  obtain ⟨t₀, ht₀, e₀⟩ := hw₀p
  have hrun := Lib.N17_2Window.continuous_run p
  have hUb : IsCompact (closure U) :=
    ((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset (hUD.trans sdiff_subset)).isCompact_closure
  -- the last visit
  have hTc : IsCompact (Icc t₀ 1 ∩ p.run ⁻¹' (pt '' closure U)) :=
    isCompact_Icc.inter_right ((hUb.image cont_pt).isClosed.preimage hrun)
  obtain ⟨t₁, ⟨ht₁, v, hv, ev⟩, hmax⟩ := hTc.exists_isGreatest
    ⟨t₀, ⟨le_rfl, ht₀.2⟩, w₀, subset_closure hw₀U, e₀.symm⟩
  have hvq : pt v ∉ q.trace := by
    rw [ev]
    refine tail_off hp.1 hs hi ht₀.1 ht₁.1 ht₁.2 ?_
    rw [e₀]; exact fun k => (hUD hw₀U).2 (Or.inl k)
  have hvn : ‖v‖ ≤ 1 := norm_le_of_mem hp.1 (by rw [ev]; exact ⟨t₁, ⟨ht₀.1.trans ht₁.1, ht₁.2⟩, rfl⟩)
  -- off the found set the disk near `v` belongs to the piece
  have hoff : v ∉ P212.found c h q → ∃ r > 0, ball v r ∩ D ⊆ U := by
    intro hvF
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hFc.isOpen_compl v hvF
    refine ⟨r, hr, grow ((convex_ball v r).inter (convex_ball 0 1)).isPreconnected (fun x hx => ⟨hx.2, hb hx.1⟩) ?_⟩
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff.1 hv _ isOpen_ball (mem_ball_self hr)
    exact ⟨x, ⟨hx, (hUD hxU).1⟩, hxU⟩
  rcases hvn.lt_or_eq with hlt | heq
  swap
  · refine ⟨v, heq, hoff ?_⟩
    rintro (k | k)
    · exact hvq k
    · obtain ⟨n, hn, k⟩ := mem_iUnion₂.1 k
      have := mem_ball_zero_iff.1 (H.ins n hn.1 (frontier_subset_closure k))
      linarith
  exfalso
  have hvD : v ∈ D := mem_ball_zero_iff.2 hlt
  have ht₁1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁.2 ?_
    rintro rfl
    have : v = y' := inj_pt (ev.trans hf)
    rw [this, hy'] at hlt; exact lt_irrefl _ hlt
  have hlater : ∀ O : Set ℂ, IsOpen O → v ∈ O → ∃ t, t₁ < t ∧ t ≤ 1 ∧ p.run t ∈ pt '' O := by
    intro O hO hvO
    have h1 : p.run ⁻¹' (pt '' O) ∈ 𝓝 t₁ := hrun.continuousAt.preimage_mem_nhds
      ((P103.pt_emb.isOpenMap _ hO).mem_nhds ⟨v, hvO, ev⟩)
    obtain ⟨t, ht, ht'⟩ := (((eventually_nhdsWithin_of_eventually_nhds h1).and
      (Ioo_mem_nhdsGT ht₁1)).exists : ∃ t, t ∈ p.run ⁻¹' (pt '' O) ∧ t ∈ Ioo t₁ 1)
    exact ⟨t, ht'.1, ht'.2.le, ht⟩
  have hno : ∀ t, t₁ < t → t ≤ 1 → p.run t ∉ pt '' closure U := fun t h1 h2 h3 =>
    absurd (hmax ⟨⟨ht₁.1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  have hvF : v ∈ P212.found c h q := by
    by_contra k
    obtain ⟨r, hr, hb⟩ := hoff k
    obtain ⟨t, h1, h2, h3⟩ := hlater (ball v r ∩ D) (isOpen_ball.inter isOpen_ball) ⟨mem_ball_self hr, hvD⟩
    exact hno t h1 h2 (image_mono (hb.trans subset_closure) h3)
  obtain ⟨n, hn, hvn'⟩ := mem_iUnion₂.1 (hvF.resolve_left hvq)
  obtain ⟨O, hO, hvO, hOF⟩ := T.near H hn hvn' hvq
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter (isOpen_ball : IsOpen (ball (0 : ℂ) 1))) v ⟨hvO, hvD⟩
  obtain ⟨e, he1, he2⟩ := T.jordan hn H
  obtain ⟨O', hO', E, hE, hEb, hEd, hEo, hEc⟩ := outside_near e he1 he2 hvn' hε
  obtain ⟨O₁, hO₁s, hO₁, hvO₁⟩ := _root_.mem_nhds_iff.1 hO'
  -- the piece is not the inside of the loop
  have hUn : Disjoint U (points (cell dWin (fullLayer dWin c h) n)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    have hsub : U ⊆ points (cell dWin (fullLayer dWin c h) n) := by
      intro w hw
      by_contra k
      obtain ⟨u, hu, hu'⟩ := meets_frontier (piece_conn (P212.found c h q) z₀)
        (cell dWin (fullLayer dWin c h) n).isOpen ⟨x, hx, hx'⟩ ⟨w, hw, k⟩
      exact (hUD hu).2 (Or.inr (mem_iUnion₂.2 ⟨n, hn, hu'⟩))
    exact (P214.cell_subset _ _ _ (hsub hw₀U)).2 (hp.2 w₀ (hUD hw₀U).1 ⟨t₀, ht₀, e₀⟩)
  have hEU : E ⊆ U := by
    refine grow hE (fun x hx => ⟨(hb (hEb hx)).2, fun k =>
      disjoint_left.1 hEd hx (Or.inr (hOF ⟨(hb (hEb hx)).1, k⟩))⟩) ?_
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff.1 hv _ hO₁ hvO₁
    refine ⟨x, hEo ⟨hO₁s hx, ?_⟩, hxU⟩
    rintro (k | k)
    · exact disjoint_left.1 hUn hxU k
    · exact (hUD hxU).2 (Or.inr (mem_iUnion₂.2 ⟨n, hn, k⟩))
  obtain ⟨t, h1, h2, w, hw, ew⟩ := hlater (O₁ ∩ ball v ε) (hO₁.inter isOpen_ball) ⟨hvO₁, mem_ball_self hε⟩
  refine hno t h1 h2 ⟨w, ?_, ew⟩
  by_cases k : w ∈ points (cell dWin (fullLayer dWin c h) n) ∪ frontier (points (cell dWin (fullLayer dWin c h) n))
  · rcases k with k | k
    · refine absurd (hp.2 w (hb hw.2).2 ?_) (P214.cell_subset _ _ _ k).2
      rw [ew]; exact ⟨t, ⟨ht₀.1.trans (ht₁.1.trans h1.le), h2⟩, rfl⟩
    · exact closure_mono hEU (hEc ⟨hO₁s hw.1, k⟩)
  · exact subset_closure (hEU (hEo ⟨hO₁s hw.1, k⟩))

end CriticalFK.P212
