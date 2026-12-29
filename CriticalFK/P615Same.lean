import CriticalFK.P615Unique
import CriticalFK.P30Box
import IGBlueprint.Lib.N79_1Cut

/-! P615, charts 5: a ring chart is unique. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49

theorem isCompact_cring (r : ℝ) : IsCompact (cring r) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  simpa using hz.2

theorem mem_edge {r : ℝ} (r1 : r < 1) {z : ℂ} : z ∈ ring r ∪ S04.boundaryCircle ↔ r < ‖z‖ ∧ ‖z‖ ≤ 1 := by
  rw [ring_union_circle r1]; rfl

theorem edge_sub {r : ℝ} (r1 : r < 1) : ring r ∪ S04.boundaryCircle ⊆ cring r := fun z hz => by
  rw [mem_edge r1] at hz; exact ⟨hz.1.le, hz.2⟩

theorem ring_connected {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : IsConnected (ring r) :=
  Lib.N30_1InteriorSlit.isConnected_round_collar r0 r1

theorem out_of_edge {r s : ℝ} (r1 : r < 1) {g : ℂ → ℂ} (gc : ContinuousOn g (ring r ∪ S04.boundaryCircle))
    (ge : ∀ z ∈ S04.boundaryCircle, g z ∈ S04.boundaryCircle) (_gm : MapsTo g (ring r) (ring s)) : Out r g := by
  intro ε hε
  set t := (r + 1) / 2 with ht
  have ht1 : r < t := by linarith
  have ht2 : t < 1 := by linarith
  have hsub : cring t ⊆ ring r ∪ S04.boundaryCircle := fun z hz => (mem_edge r1).2 ⟨ht1.trans_le hz.1, hz.2⟩
  have hK : IsCompact (cring t ∩ {z | ‖g z‖ ≤ 1 - ε}) := by
    have := (gc.mono hsub).norm.preimage_isClosed_of_isClosed (isCompact_cring t).isClosed (isClosed_Iic (a := 1 - ε))
    exact (isCompact_cring t).of_isClosed_subset this inter_subset_left
  rcases (cring t ∩ {z | ‖g z‖ ≤ 1 - ε}).eq_empty_or_nonempty with he | hne
  · refine ⟨t, ht2, fun z hz h => ?_⟩
    by_contra hcon
    exact (he ▸ (⟨⟨h.le, hz.2.le⟩, not_lt.1 hcon⟩ : z ∈ cring t ∩ {z | ‖g z‖ ≤ 1 - ε}) : z ∈ (∅ : Set ℂ))
  · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hw1 : ‖w‖ < 1 := by
      refine lt_of_le_of_ne hw.1.2 fun h => ?_
      have h1 : ‖g w‖ = 1 := ge w h
      have h2 : ‖g w‖ ≤ 1 - ε := hw.2
      linarith
    refine ⟨max t ‖w‖, max_lt ht2 hw1, fun z hz h => ?_⟩
    by_contra hcon
    have := hmax (⟨⟨((le_max_left _ _).trans_lt h).le, hz.2.le⟩, not_lt.1 hcon⟩ : z ∈ cring t ∩ {z | ‖g z‖ ≤ 1 - ε})
    exact absurd ((le_max_right _ _).trans_lt h) (not_lt.2 this)

/-- The inverse of a map which keeps the outer end keeps it too. -/
theorem out_inv {r s : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (_s0 : 0 ≤ s) (_s1 : s < 1) {g k : ℂ → ℂ} (gc : ContinuousOn g (ring r))
    (gm : MapsTo g (ring r) (ring s)) (go : Out r g) (kc : ContinuousOn k (ring s)) (_km : MapsTo k (ring s) (ring r))
    (kg : ∀ z ∈ ring r, k (g z) = z) (gk : ∀ z ∈ ring s, g (k z) = z) : Out s k := by
  intro ε hε
  set t := max ((r + 1) / 2) (1 - ε) with ht
  have t1 : t < 1 := max_lt (by linarith) (by linarith)
  have tr : r < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hCs : sphere (0 : ℂ) t ⊆ ring r := fun z hz => by
    have : ‖z‖ = t := by simpa using hz
    exact ⟨by rw [this]; exact tr, by rw [this]; exact t1⟩
  have t0 : 0 ≤ t := r0.trans tr.le
  obtain ⟨w, hw, hmax⟩ := ((isCompact_sphere (0 : ℂ) t).image_of_continuousOn (gc.mono hCs)).exists_isMaxOn
    (((isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 t0).nonempty).image g)
    continuous_norm.continuousOn
  have hw1 : w ∈ ring s := by obtain ⟨y, hy, rfl⟩ := hw; exact gm (hCs hy)
  set τ := ‖w‖ with hτ
  have hsub : ring τ ⊆ ring s := fun z hz => ⟨hw1.1.trans hz.1, hz.2⟩
  have hS := ((ring_connected (norm_nonneg w) hw1.2).isPreconnected.image k (kc.mono hsub)).image _ continuous_norm.continuousOn
  have hn : t ∉ norm '' (k '' ring τ) := by
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    have h1 : g (k z) ∈ g '' sphere 0 t := mem_image_of_mem g (by simpa using e)
    rw [gk z (hsub hz)] at h1
    exact absurd (hmax h1) (not_le.2 hz.1)
  obtain ⟨ρ, hρ1, hρ⟩ := go (1 - τ) (by linarith [hw1.2])
  obtain ⟨v, hv1, hv2⟩ : ∃ v : ℂ, max ρ t < ‖v‖ ∧ ‖v‖ < 1 := by
    obtain ⟨x, h1, h2⟩ := exists_between (max_lt hρ1 t1)
    exact ⟨x, by rw [Complex.norm_real, Real.norm_of_nonneg (t0.trans ((le_max_right _ _).trans h1.le))]; exact ⟨h1, h2⟩⟩
  have hvr : v ∈ ring r := ⟨tr.trans ((le_max_right _ _).trans_lt hv1), hv2⟩
  have hgv := hρ v hvr ((le_max_left _ _).trans_lt hv1)
  rw [sub_sub_cancel] at hgv
  refine ⟨τ, hw1.2, fun z hz h => (le_max_right _ _).trans_lt (?_ : t < ‖k z‖)⟩
  by_contra hcon
  refine hn (hS.ordConnected.out (mem_image_of_mem _ (mem_image_of_mem _ (⟨h, hz.2⟩ : z ∈ ring τ)))
    (mem_image_of_mem _ (mem_image_of_mem _ (⟨hgv, (gm hvr).2⟩ : g v ∈ ring τ))) ⟨not_lt.1 hcon, ?_⟩)
  rw [kg v hvr]; exact ((le_max_right _ _).trans_lt hv1).le

/-- **Uniqueness**: a ring chart which is a homeomorphism of the closed ring is the only ring chart. -/
theorem chart_unique {r s : ℝ} {U L : Set ℂ} {p : ℂ} {a b : ℂ → ℂ} (h : RingChart s U L p a)
    (hc : ContinuousOn a (cring s)) (hi : InjOn a (cring s)) (h' : RingChart r U L p b) :
    r = s ∧ EqOn b a (ring r ∪ S04.boundaryCircle) := by
  obtain ⟨r0, r1⟩ := h'.radius
  obtain ⟨s0, s1⟩ := h.radius
  set A := ring r ∪ S04.boundaryCircle with hA
  set g : ℂ → ℂ := fun z => Function.invFunOn a (cring s) (b z) with hg
  have hinv : ∀ w ∈ cring s, Function.invFunOn a (cring s) (a w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  have g1 : ∀ z ∈ ring r, g z ∈ ring s ∧ a (g z) = b z := fun z hz => by
    have : b z ∈ a '' ring s := by rw [h.image, ← h'.image]; exact mem_image_of_mem b hz
    obtain ⟨w, hw, e⟩ := this
    have : g z = w := by show Function.invFunOn a (cring s) (b z) = w; rw [← e]; exact hinv w (edge_sub s1 (Or.inl hw))
    rw [this]; exact ⟨hw, e⟩
  have g2 : ∀ z ∈ S04.boundaryCircle, g z ∈ S04.boundaryCircle ∧ a (g z) = b z := fun z hz => by
    have : b z ∈ a '' S04.boundaryCircle := by rw [h.edge, ← h'.edge]; exact mem_image_of_mem b hz
    obtain ⟨w, hw, e⟩ := this
    have : g z = w := by show Function.invFunOn a (cring s) (b z) = w; rw [← e]; exact hinv w (edge_sub s1 (Or.inr hw))
    rw [this]; exact ⟨hw, e⟩
  have gA : ∀ z ∈ A, a (g z) = b z := fun z hz => hz.elim (fun h => (g1 z h).2) fun h => (g2 z h).2
  have gc : ContinuousOn g A := (P30.continuousOn_inv_compact (isCompact_cring s) hc hi).comp h'.cont (by
    rintro z (hz | hz)
    · exact ⟨g z, edge_sub s1 (Or.inl (g1 z hz).1), (g1 z hz).2⟩
    · exact ⟨g z, edge_sub s1 (Or.inr (g2 z hz).1), (g2 z hz).2⟩)
  have gm : MapsTo g (ring r) (ring s) := fun z hz => (g1 z hz).1
  -- the inverse
  have ai : InjOn a (ring s) := h.inj.mono subset_union_left
  have bi : InjOn b (ring r) := h'.inj.mono subset_union_left
  set k : ℂ → ℂ := fun z => Function.invFunOn b (ring r) (a z) with hk
  have k1 : ∀ z ∈ ring s, k z ∈ ring r ∧ b (k z) = a z := fun z hz => by
    have : a z ∈ b '' ring r := by rw [h'.image, ← h.image]; exact mem_image_of_mem a hz
    obtain ⟨w, hw, e⟩ := this
    have : k z = w := by show Function.invFunOn b (ring r) (a z) = w; rw [← e]; exact bi.leftInvOn_invFunOn hw
    rw [this]; exact ⟨hw, e⟩
  have kg : ∀ z ∈ ring r, k (g z) = z := fun z hz => bi (k1 _ (gm hz)).1 hz (by rw [(k1 _ (gm hz)).2, (g1 z hz).2])
  have gk : ∀ z ∈ ring s, g (k z) = z := fun z hz => ai (gm (k1 z hz).1) hz (by rw [(g1 _ (k1 z hz).1).2, (k1 z hz).2])
  have kd : DifferentiableOn ℂ k (ring s) := by
    refine (Lib.N79_1Cut.isOpen_image_and_inverse (isOpen_ring r) h'.hol bi).2.comp h.hol fun z hz => ?_
    rw [h'.image, ← h.image]; exact mem_image_of_mem a hz
  have gd : DifferentiableOn ℂ g (ring r) := by
    have h1 := (Lib.N79_1Cut.isOpen_image_and_inverse (isOpen_ring s) h.hol ai).2.comp h'.hol fun z hz => by
      rw [h.image, ← h'.image]; exact mem_image_of_mem b hz
    refine h1.congr fun z hz => ?_
    show g z = Function.invFunOn a (ring s) (b z)
    rw [← (g1 z hz).2]; exact (ai.leftInvOn_invFunOn (gm hz)).symm
  have go : Out r g := out_of_edge r1 gc (fun z hz => (g2 z hz).1) gm
  have ko : Out s k := out_inv r0 r1 s0 s1 gd.continuousOn gm go kd.continuousOn (fun z hz => (k1 z hz).1) kg gk
  have km : MapsTo k (ring s) (ring r) := fun z hz => (k1 z hz).1
  -- the rotation
  obtain ⟨hrs, c, hcn, hcg⟩ : r = s ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun z => c * z) (ring r) := by
    rcases eq_or_lt_of_le r0 with e | r0'
    · rcases eq_or_lt_of_le s0 with e' | s0'
      · refine ⟨e.symm.trans e', ?_⟩
        rw [← e] at gd gm go km kg ⊢
        rw [← e'] at gm kd km ko
        exact rot_zero gd gm go kd km ko kg
      · rw [← e] at gd gm go
        exact (grow_zero s0' gd gm go).elim
    · rcases eq_or_lt_of_le s0 with e' | s0'
      · rw [← e'] at kd km ko
        exact (grow_zero r0' kd km ko).elim
      · have h1 := grow_pos r0' r1 s0' gd gm go
        have h2 := grow_pos s0' s1 r0' kd km ko
        have e := le_antisymm h2.1 h1.1
        exact ⟨e, h1.2 e.symm⟩
  refine ⟨hrs, ?_⟩
  have hcl : A ⊆ closure (ring r) := by
    rintro z (hz | hz)
    · exact subset_closure hz
    · have hz1 : ‖z‖ = 1 := hz
      have hct : Continuous fun e : ℝ => ((1 - e : ℝ) : ℂ) * z := by fun_prop
      have ht := (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [sub_zero, Complex.ofReal_one, one_mul] at ht
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 r1)] with e he
      have h1 : ‖((1 - e : ℝ) : ℂ) * z‖ = 1 - e := by
        rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [he.2])]
      exact ⟨by rw [h1]; linarith [he.2], by rw [h1]; linarith [he.1]⟩
  have hgA : EqOn g (fun z => c * z) A := hcg.of_subset_closure gc (by fun_prop) subset_union_left hcl
  have m1 : (1 : ℂ) ∈ S04.boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp
  have hc1 : c = 1 := by
    have h1 := hgA (Or.inr m1)
    simp only [mul_one] at h1
    have h2 := (g2 1 m1)
    rw [← h1]
    refine h.inj (Or.inr h2.1) (Or.inr m1) ?_
    rw [h2.2, h'.root, h.root]
  intro z hz
  rw [← gA z hz, hgA hz]
  show a (c * z) = a z
  rw [hc1, one_mul]

end CriticalFK.P615
