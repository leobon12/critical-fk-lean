import CriticalFK.P472Order

/-! P472, part 28: the boundary points of the state after a loop, on the side of the loop, run through the loop backwards. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace CriticalFK.P472
open S05 S44 P112
open P106 (Gen drv dom)
open P114 (sg tch tgt pp Aff)

/-- The boundary of a chart is constant on no interval. -/
theorem Cht.not_const {U : Set ℂ} {F : ℂ → ℂ} (h : Cht U F) {t : ℂ} (ht : ‖t‖ = 1) {a b : ℝ} (hab : a < b) (p : ℂ) :
    ∃ x ∈ Ioo a b, F (pp t x) ≠ p := by
  by_contra k
  push Not at k
  have hne : ∀ z ∈ QuantumZipper.Hbar, z + Complex.I ≠ 0 := fun z hz e => by
    have h1 := congrArg Complex.im e
    have h2 : 0 ≤ z.im := hz
    simp at h1; linarith
  have hc : ContinuousOn (fun z => t * S04.cayley z) QuantumZipper.Hbar := by
    refine continuousOn_const.mul ?_
    unfold S04.cayley
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const) hne
  have hd : DifferentiableOn ℂ (fun z => t * S04.cayley z) QuantumZipper.H := by
    unfold S04.cayley
    exact ((differentiableOn_id.sub (differentiableOn_const _)).div (differentiableOn_id.add (differentiableOn_const _))
      fun z hz => hne z (QuantumZipper.H_subset_Hbar hz)).const_mul t
  have hm : MapsTo (fun z => t * S04.cayley z) QuantumZipper.H (ball 0 1) := fun z hz => by
    have := P106.cayley_bij.mapsTo hz
    rw [mem_ball_zero_iff] at this ⊢
    rwa [norm_mul, ht, one_mul]
  have hmc : MapsTo (fun z => t * S04.cayley z) QuantumZipper.Hbar (closedBall 0 1) := by
    have h1 := (hm.mono_right ball_subset_closedBall).closure_of_continuousOn (by rwa [InteractingSLE.closure_H])
    rwa [InteractingSLE.closure_H, isClosed_closedBall.closure_eq] at h1
  refine IGBlueprint.Lib.N4_5ZB.not_const_on_interval (F := fun z => F (t * S04.cayley z)) (h.cont.comp hc hmc) (h.diff.comp hd hm)
    (h.bij.injOn.comp (fun z hz w hw e => P106.cayley_bij.injOn hz hw (mul_left_cancel₀ (P114.t_ne ht) e)) hm) hab (p := p) k

/-- A closed excursion of the curve. -/
structure Hang (d : MarkedD) (g : Geometry) (a β : ℝ≥0) : Prop where
  lt : a < β
  closed : parentTrace d g a = parentTrace d g β
  once : InjOn (parentTrace d g) (Ico a β)
  new : ∀ t ∈ Ioo a β, ∀ r ≤ a, parentTrace d g r ≠ parentTrace d g t
  ball : ∀ t ∈ Icc a β, ‖parentTrace d g t‖ < 1

variable {d : MarkedD} {g : Geometry} {a β : ℝ≥0}

theorem Hang.same (H : Hang d g a β) {t r : ℝ≥0} (ht : t ∈ Ioo a β) (hr : r ≤ β) (e : parentTrace d g r = parentTrace d g t) : r = t := by
  rcases le_or_gt r a with h1 | h1
  · exact absurd e (H.new t ht r h1)
  · rcases hr.lt_or_eq with h2 | rfl
    · exact H.once ⟨h1.le, h2⟩ ⟨ht.1.le, ht.2⟩ e
    · rw [← H.closed] at e; exact absurd e (H.new t ht a le_rfl)

/-- The boundary value of the state at the point `y` of the side `i`. -/
def ps (d : MarkedD) (g : Geometry) (s : ℝ≥0) (A B : ℝ) (i : Bool) (y : ℝ) : ℂ := tch d g s (pp (tgt d g s) (A * (sg i * y) + B))

theorem trace_cont (hd : Marks d) (hg : Gen g) : Continuous (parentTrace d g) := by
  have : parentTrace d g = fun s => P114.Ma d (g.full s) := funext fun s => P114.ma_trace hd hg.tame s
  rw [this]
  exact continuous_iff_continuousAt.2 fun s => ((P114.ma_diff hd (hg.tame.2 s)).continuousAt.comp hg.tame.1.continuousAt)

theorem ps_cont (hd : Marks d) (hg : Gen g) (s : ℝ≥0) (A B : ℝ) (i : Bool) : Continuous (ps d g s A B i) := by
  have ht := (P114.tgt_spec hd hg.tame hg.full0 s).1
  have h1 : Continuous fun y : ℝ => pp (tgt d g s) (A * (sg i * y) + B) := (P114.pp_cont _).comp (by fun_prop)
  exact continuousOn_univ.1 ((P114.tch_cht hd hg.tame hg.full0 s).cont.comp h1.continuousOn fun y _ =>
    mem_closedBall_zero_iff.2 (P114.pp_norm ht _).le)

theorem ps_moves (hd : Marks d) (hg : Gen g) (s : ℝ≥0) {A B : ℝ} (hA : 0 < A) (i : Bool) {u v : ℝ} (huv : u < v) (p : ℂ) :
    ∃ y ∈ Ioo u v, ps d g s A B i y ≠ p := by
  have ht := (P114.tgt_spec hd hg.tame hg.full0 s).1
  have hch := P114.tch_cht hd hg.tame hg.full0 s
  have hA0 := hA.ne'
  cases i
  · obtain ⟨x, hx, k⟩ := Cht.not_const hch ht (show A * u + B < A * v + B by nlinarith) p
    refine ⟨(x - B) / A, ⟨by rw [lt_div_iff₀ hA]; linarith [hx.1], by rw [div_lt_iff₀ hA]; linarith [hx.2]⟩, ?_⟩
    have e : A * (sg false * ((x - B) / A)) + B = x := by simp only [sg]; simp; field_simp; ring
    unfold ps; rwa [e]
  · obtain ⟨x, hx, k⟩ := Cht.not_const hch ht (show A * (-v) + B < A * (-u) + B by nlinarith) p
    refine ⟨(B - x) / A, ⟨by rw [lt_div_iff₀ hA]; linarith [hx.2], by rw [div_lt_iff₀ hA]; linarith [hx.1]⟩, ?_⟩
    have e : A * (sg true * ((B - x) / A)) + B = x := by simp only [sg]; simp; field_simp; ring
    unfold ps; rwa [e]

/-- **The dichotomy in the disk.** -/
theorem ps_split (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (hs : s ≤ β) {A B : ℝ} (hA : Aff d g β A B) (i : Bool) {y : ℝ} (hy : 0 < y) :
    ps d g β A B i y ∈ parentTrace d g '' Icc s β ∨ ∀ y' ≥ y, ‖ps d g β A B i y'‖ = 1 ∨ ∃ r ≤ s, parentTrace d g r = ps d g β A B i y' := by
  have e : ∀ y, ps d g β A B i y = P114.Ma d (bv g β (sg i * y)) := fun y => P114.tch_real hd hg hA _
  rcases split_line hd hg hs i hy with ⟨r, hr, h⟩ | h
  · left; rw [e, ← h, ← P114.ma_trace hd hg.tame]; exact mem_image_of_mem _ hr
  · right
    intro y' hy'
    obtain ⟨z, hz⟩ := h y' hy'
    obtain ⟨A', B', hA'⟩ := P114.exists_aff hd hg s
    have h1 := P114.tch_real hd hg hA' z
    rw [e, hz]
    change _ = P114.Ma d (bv g s z) at h1
    rw [← h1]
    exact tch_edge hd hg s (P114.pp_norm (P114.tgt_spec hd hg.tame hg.full0 s).1 _)

variable {A B : ℝ} {i : Bool} {y y' : ℝ} {t : ℝ≥0}

/-- Points behind a point of the loop are earlier. -/
theorem Hang.behind (H : Hang d g a β) (hd : Marks d) (hg : Gen g) (hA : Aff d g β A B) (hy : 0 < y) (ht : t ∈ Ioo a β)
    (e : ps d g β A B i y = parentTrace d g t) (hyy : y ≤ y') {s : ℝ≥0} (hs : s ∈ Ioo t β) :
    ‖ps d g β A B i y'‖ = 1 ∨ ∃ r ≤ s, parentTrace d g r = ps d g β A B i y' := by
  rcases ps_split hd hg hs.2.le hA i hy with ⟨r, hr, h⟩ | h
  · rw [e] at h
    exact absurd (H.same ht hr.2 h) (hs.1.trans_le hr.1).ne'
  · exact h y' hyy

theorem Hang.earlier (H : Hang d g a β) (hd : Marks d) (hg : Gen g) (hA : Aff d g β A B) (hy : 0 < y) (ht : t ∈ Ioo a β)
    (e : ps d g β A B i y = parentTrace d g t) (hyy : y ≤ y') {t' : ℝ≥0} (ht' : t' ∈ Ioo a β) (e' : ps d g β A B i y' = parentTrace d g t') : t' ≤ t := by
  by_contra k
  obtain ⟨s, h1, h2⟩ := exists_between (not_le.1 k)
  rcases H.behind hd hg hA hy ht e hyy ⟨h1, h2.trans ht'.2⟩ with h | ⟨r, hr, h⟩
  · rw [e'] at h; exact absurd h (H.ball t' (Ioo_subset_Icc_self ht')).ne
  · rw [e'] at h
    exact absurd (H.same ht' ((hr.trans h2.le).trans ht'.2.le) h) (hr.trans_lt h2).ne

/-- Points in front of a point of the loop are later. -/
theorem Hang.front (H : Hang d g a β) (hd : Marks d) (hg : Gen g) (hA : Aff d g β A B) (hy : 0 < y) (ht : t ∈ Ioo a β)
    (e : ps d g β A B i y' = parentTrace d g t) (hyy : y ≤ y') : ∃ r ∈ Icc t β, parentTrace d g r = ps d g β A B i y := by
  have key : ∀ s ∈ Ioo a t, ∃ r ∈ Icc s β, parentTrace d g r = ps d g β A B i y := fun s hs => by
    rcases ps_split hd hg (hs.2.trans ht.2).le hA i hy with h | h
    · exact h
    · rcases h y' hyy with h | ⟨r, hr, h⟩
      · rw [e] at h; exact absurd h (H.ball t (Ioo_subset_Icc_self ht)).ne
      · rw [e] at h
        exact absurd (H.same ht ((hr.trans hs.2.le).trans ht.2.le) h) (hr.trans_lt hs.2).ne
  obtain ⟨s, h1, h2⟩ := exists_between ht.1
  obtain ⟨r, hr, h⟩ := key s ⟨h1, h2⟩
  rcases le_or_gt t r with h3 | h3
  · exact ⟨r, ⟨h3, hr.2⟩, h⟩
  · obtain ⟨s', h4, h5⟩ := exists_between h3
    obtain ⟨r', hr', h'⟩ := key s' ⟨(h1.trans_le hr.1).trans h4, h5⟩
    have hr0 : r ∈ Ioo a β := ⟨h1.trans_le hr.1, h3.trans ht.2⟩
    exact absurd (H.same hr0 hr'.2 (h'.trans h.symm)) (h4.trans_le hr'.1).ne'

/-- **The points of the loop on the side form an interval which begins at the tip.** -/
theorem Hang.down (H : Hang d g a β) (hd : Marks d) (hg : Gen g) (hA : Aff d g β A B) (hy : 0 < y) (ht : t ∈ Ioo a β)
    (e : ps d g β A B i y' = parentTrace d g t) (hyy : y ≤ y') : ∃ r ∈ Ico t β, parentTrace d g r = ps d g β A B i y := by
  obtain ⟨r, hr, h⟩ := H.front hd hg hA hy ht e hyy
  rcases hr.2.lt_or_eq with h1 | rfl
  · exact ⟨r, ⟨hr.1, h1⟩, h⟩
  exfalso
  obtain ⟨x, hx, k⟩ := ps_moves hd hg r (B := B) hA.pos i hy (parentTrace d g r)
  obtain ⟨t₃, ht3, e3⟩ := H.front hd hg hA hx.1 ht e (hx.2.le.trans hyy)
  have h3 : t₃ < r := lt_of_le_of_ne ht3.2 fun h => k (by rw [← e3, h])
  have h3' : t₃ ∈ Ioo a r := ⟨ht.1.trans_le ht3.1, h3⟩
  obtain ⟨s, h4, h5⟩ := exists_between h3
  have hc := trace_cont hd hg
  set K := parentTrace d g '' Icc t s with hK
  have hKc : IsClosed K := (isCompact_Icc.image hc).isClosed
  have hsub : ps d g r A B i '' Icc x y' ⊆ K ∪ {parentTrace d g r} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, eu⟩ := H.front hd hg hA (hx.1.trans_le hz.1) ht e hz.2
    rcases hu.2.lt_or_eq with h6 | h6
    · refine Or.inl ⟨u, ⟨hu.1, ?_⟩, eu⟩
      have hu' : u ∈ Ioo a r := ⟨ht.1.trans_le hu.1, h6⟩
      exact (H.earlier hd hg hA hx.1 h3' e3.symm hz.1 hu' eu.symm).trans h4.le
    · exact Or.inr (by rw [← eu, h6]; rfl)
  have hdis : Disjoint K {parentTrace d g r} := by
    rw [disjoint_singleton_right]
    rintro ⟨u, hu, eu⟩
    rw [← H.closed] at eu
    exact H.new u ⟨ht.1.trans_le hu.1, hu.2.trans_lt h5⟩ a le_rfl eu.symm
  have hpre : IsPreconnected (ps d g r A B i '' Icc x y') := isPreconnected_Icc.image _ (ps_cont hd hg r A B i).continuousOn
  have h7 := (isPreconnected_iff_subset_of_disjoint_closed.1 hpre) K {parentTrace d g r} hKc isClosed_singleton hsub
    (by rw [hdis.inter_eq, inter_empty])
  have hxy' : x ≤ y' := hx.2.le.trans hyy
  rcases h7 with h7 | h7
  · exact disjoint_left.1 hdis (h7 ⟨y, ⟨hx.2.le, hyy⟩, rfl⟩) (by rw [← h]; rfl)
  · exact k (h7 ⟨x, ⟨le_rfl, hxy'⟩, rfl⟩)

end CriticalFK.P472
