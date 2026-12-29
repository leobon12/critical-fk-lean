import CriticalFK.P569Transfer
import CriticalFK.P373Limit
import CriticalFK.P546Clauses
import CriticalFK.P502Final

/-! P569: a walk which meets a disk is cut at the vertices next to its first and last visit. The two outer pieces of a
sequence of walks give two certificates, of total cost at most the old one, which stay outside the disk. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01 P570

/-- First and last time at which a continuous function which starts and ends above R is at most R. -/
theorem first_last {f : unitInterval → ℝ} (hf : Continuous f) {R : ℝ} (h0 : R < f 0) (h1 : R < f 1)
    (h : ∃ u, f u ≤ R) : ∃ s s', s ≤ s' ∧ f s = R ∧ f s' = R ∧ (∀ u ≤ s, R ≤ f u) ∧ ∀ u, s' ≤ u → R ≤ f u := by
  have hc : IsCompact {u | f u ≤ R} := (isClosed_le hf continuous_const).isCompact
  obtain ⟨s, hs, hs'⟩ := hc.exists_isLeast h
  obtain ⟨e, he, he'⟩ := hc.exists_isGreatest h
  have a1 : ∀ u < s, R < f u := fun u hu => by
    by_contra h2; exact absurd (hs' (not_lt.1 h2)) (not_le.2 hu)
  have a2 : ∀ u, e < u → R < f u := fun u hu => by
    by_contra h2; exact absurd (he' (not_lt.1 h2)) (not_le.2 hu)
  have b1 : f s = R := by
    refine le_antisymm hs (not_lt.1 fun hlt => ?_)
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' (show (0:unitInterval) ≤ s from s.2.1) hf.continuousOn ⟨hlt.le, h0.le⟩
    rcases hu.2.lt_or_eq with h3 | h3
    · exact absurd hu' (a1 u h3).ne'
    · rw [h3] at hu'; exact absurd hu' hlt.ne
  have b2 : f e = R := by
    refine le_antisymm he (not_lt.1 fun hlt => ?_)
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (show e ≤ (1:unitInterval) from e.2.2) hf.continuousOn ⟨hlt.le, h1.le⟩
    rcases hu.1.lt_or_eq with h3 | h3
    · exact absurd hu' (a2 u h3).ne'
    · rw [← h3] at hu'; exact absurd hu' hlt.ne
  refine ⟨s, e, hs' he, b1, b2, fun u hu => ?_, fun u hu => ?_⟩
  · rcases hu.lt_or_eq with h | rfl
    exacts [(a1 u h).le, b1.ge]
  · rcases hu.lt_or_eq with h | rfl
    exacts [(a2 u h).le, b2.ge]

theorem cut_vertices {Ω : Type} {O : Window} {W : ℕ → Type} {E : S17.PassageData Ω O W} {ω : Ω} {j : ℕ} {w : W j}
    (hE : S17.OrderedWalkLaws E) (hw : E.available ω j w) {ε : ℝ}
    (hm : ∀ a < E.edges ω j w, ∀ s t : unitInterval,
      dist (E.draw ω j (E.part j w a (a + 1)) s) (E.draw ω j (E.part j w a (a + 1)) t) ≤ ε)
    {c : ℂ} {R : ℝ} (h0 : R < dist (E.draw ω j w 0).1 c) (h1 : R < dist (E.draw ω j w 1).1 c)
    (h : ∃ u, dist (E.draw ω j w u).1 c ≤ R) :
    ∃ a b, a ≤ b ∧ b ≤ E.edges ω j w ∧ |dist (E.vertex ω j w a).1 c - R| ≤ ε ∧
      |dist (E.vertex ω j w b).1 c - R| ≤ ε ∧
      (∀ z ∈ range (E.draw ω j (E.part j w 0 a)), R ≤ dist z.1 c) ∧
      ∀ z ∈ range (E.draw ω j (E.part j w b (E.edges ω j w))), R ≤ dist z.1 c := by
  classical
  have hf : Continuous fun u => dist (E.draw ω j w u).1 c :=
    (continuous_subtype_val.comp (E.draw ω j w).continuous).dist continuous_const
  obtain ⟨s, s', hss, e1, e2, o1, o2⟩ := first_last hf h0 h1 h
  have hpos : 0 < E.edges ω j w := by
    refine Nat.pos_of_ne_zero fun h2 => ?_
    have := (hE.2 ω j w hw).1 h2 s
    simp only [this] at e1
    exact h0.ne' e1
  obtain ⟨t, tm, t0, t1, tv, tr⟩ := (hE.2 ω j w hw).2 hpos
  -- the edge which contains a time
  have edge (r : unitInterval) (hr : dist (E.draw ω j w r).1 c = R) (i : ℕ) (hi : i < (E.edges ω j w))
      (h2 : t ⟨i, by omega⟩ ≤ r) (h3 : r ≤ t ⟨i + 1, by omega⟩) (e : Fin ((E.edges ω j w) + 1)) (he : e.val = i ∨ e.val = i + 1) :
      |dist (E.vertex ω j w e).1 c - R| ≤ ε := by
    have hle : (⟨i, by omega⟩ : Fin ((E.edges ω j w) + 1)) ≤ ⟨i + 1, by omega⟩ := by simp [Fin.le_def]
    have hrg := tr ⟨i, by omega⟩ ⟨i + 1, by omega⟩ hle
    have m1 : E.draw ω j w r ∈ range (E.draw ω j (E.part j w i (i + 1))) := hrg ▸ ⟨r, ⟨h2, h3⟩, rfl⟩
    have m2 : E.vertex ω j w e ∈ range (E.draw ω j (E.part j w i (i + 1))) := by
      rw [tv e]
      refine hrg ▸ ⟨t e, ?_, rfl⟩
      rcases he with he | he
      · have : e = ⟨i, by omega⟩ := Fin.ext he
        rw [this]; exact ⟨le_rfl, tm hle⟩
      · have : e = ⟨i + 1, by omega⟩ := Fin.ext he
        rw [this]; exact ⟨tm hle, le_rfl⟩
    obtain ⟨u, hu⟩ := m1
    obtain ⟨v, hv⟩ := m2
    have h4 := hm i hi v u
    rw [hu, hv] at h4
    rw [← hr]
    exact (abs_dist_sub_le _ _ _).trans h4
  let P : ℕ → Prop := fun i => ∃ h : i < (E.edges ω j w) + 1, t ⟨i, h⟩ ≤ s
  have P0 : P 0 := ⟨by omega, by rw [show (⟨0, by omega⟩ : Fin ((E.edges ω j w)+1)) = 0 from rfl, t0]; exact s.2.1⟩
  have hsn : s ≠ 1 := fun h2 => by rw [h2] at e1; exact h1.ne' e1
  have hs0 : s' ≠ 0 := fun h2 => by rw [h2] at e2; exact h0.ne' e2
  obtain ⟨a, ha⟩ : ∃ a, a = Nat.findGreatest P (E.edges ω j w) := ⟨_, rfl⟩
  have a1 : P a := ha ▸ Nat.findGreatest_spec (Nat.zero_le (E.edges ω j w)) P0
  have a2 : a ≤ (E.edges ω j w) := ha ▸ Nat.findGreatest_le (E.edges ω j w)
  have a3 : a < (E.edges ω j w) := by
    refine a2.lt_of_ne fun h2 => ?_
    obtain ⟨h3, h4⟩ := a1
    rw [show (⟨a, h3⟩ : Fin ((E.edges ω j w)+1)) = Fin.last (E.edges ω j w) from Fin.ext h2, t1] at h4
    exact hsn (le_antisymm s.2.2 h4)
  have a4 : s ≤ t ⟨a + 1, by omega⟩ := by
    by_contra h2
    have : a + 1 ≤ a := by
      conv_rhs => rw [ha]
      exact Nat.le_findGreatest (by omega) ⟨by omega, (not_le.1 h2).le⟩
    omega
  let Q : ℕ → Prop := fun i => ∃ h : i < (E.edges ω j w) + 1, s' ≤ t ⟨i, h⟩
  have hQ : ∃ i, Q i := ⟨(E.edges ω j w), by omega, by
    rw [show (⟨(E.edges ω j w), by omega⟩ : Fin ((E.edges ω j w)+1)) = Fin.last (E.edges ω j w) from rfl, t1]; exact s'.2.2⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.find hQ := ⟨_, rfl⟩
  have b1 : Q b := hb ▸ Nat.find_spec hQ
  obtain ⟨b2, b3⟩ := b1
  have b4 : 0 < b := by
    refine Nat.pos_of_ne_zero fun h2 => ?_
    rw [show (⟨b, b2⟩ : Fin ((E.edges ω j w)+1)) = 0 from Fin.ext h2, t0] at b3
    exact hs0 (le_antisymm b3 s'.2.1)
  have b5 : t ⟨b - 1, by omega⟩ ≤ s' := by
    by_contra h2
    exact Nat.find_min hQ (m := b - 1) (by omega) ⟨by omega, (not_le.1 h2).le⟩
  obtain ⟨a5, a6⟩ := a1
  have va : |dist (E.vertex ω j w a).1 c - R| ≤ ε :=
    edge s e1 a a3 a6 a4 ⟨a, a5⟩ (Or.inl rfl)
  have vb : |dist (E.vertex ω j w b).1 c - R| ≤ ε :=
    edge s' e2 (b - 1) (by omega) b5 (by convert b3 using 3; omega) ⟨b, b2⟩ (Or.inr (by simp only; omega))
  have hm' : max a b < (E.edges ω j w) + 1 := max_lt a5 b2
  refine ⟨a, max a b, le_max_left _ _, Nat.lt_succ_iff.1 hm', va, ?_, ?_, ?_⟩
  · rcases max_choice a b with h2 | h2 <;> rw [h2] <;> assumption
  · intro z hz
    replace hz := (Set.ext_iff.1 (tr 0 ⟨a, a5⟩ (Fin.zero_le _)) z).1 hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact o1 u (hu.2.trans a6)
  · intro z hz
    replace hz := (Set.ext_iff.1 (tr ⟨max a b, hm'⟩ (Fin.last (E.edges ω j w)) (Fin.le_last _)) z).1 hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact o2 u ((b3.trans (tm (by simp [Fin.le_def]))).trans hu.1)

/-- In a compact set short edges on the sphere are short in the plane. -/
theorem short_edges {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {ω : Ω}
    (hn : x.NormalizedComparison 0 ω) {N : Set ℂ} (hN : IsCompact N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ w : WalkCode, (x.passage ξ 0).available ω j w →
      (∀ u, ((x.passage ξ 0).draw ω j w u).1 ∈ N) → ∀ a < (x.passage ξ 0).edges ω j w, ∀ s t : unitInterval,
        dist ((x.passage ξ 0).draw ω j ((x.passage ξ 0).part j w a (a + 1)) s)
          ((x.passage ξ 0).draw ω j ((x.passage ξ 0).part j w a (a + 1)) t) ≤ ε := by
  obtain ⟨δ, hδ, hflat⟩ := P548.exists_flat (O := N) (hN.isClosed.closure_eq.symm ▸ hN) hε
  filter_upwards [fine_eventually hn hδ] with j hj w hw hwN a ha s t
  have hE : (x.passage ξ 0).WalkLaws := (P546.splicing P502.PrimalReaders_of x ξ 0).1.1
  obtain ⟨h1, h2, -, -, h5⟩ := (hE ω j w hw).2.2.1 a (a + 1) (by omega) ha
  have hav : walkAvailable (x.finite 0 j ω).2.1 (w.part a (a + 1)) prototypeChart := h1
  have hlen : (w.part a (a + 1)).steps.length = 1 := by
    have : (w.part a (a + 1)).steps.length = a + 1 - a := h2
    omega
  have hz (u : unitInterval) : ((x.passage ξ 0).draw ω j ((x.passage ξ 0).part j w a (a + 1)) u).1 ∈ N := by
    obtain ⟨v, hv⟩ := h5 ⟨u, rfl⟩
    rw [← hv]; exact hwN v
  have key (u : unitInterval) :
      (pt ((x.passage ξ 0).draw ω j ((x.passage ξ 0).part j w a (a + 1)) u).1 : ST1.Sphere) =
        edgePoint (x.finite 0 j ω).2.1 ((w.part a (a + 1)).at 0) u := by
    have e1 : emb (walkDraw (x.finite 0 j ω).2.1 (w.part a (a + 1)) prototypeChart u) =
        walkPoint (x.finite 0 j ω).2.1 (w.part a (a + 1)) u :=
      (P502.walkDraw_embedded _ _ _ _).trans (dite_eq_left hav.2)
    refine e1.trans ((walk_seg hav.1 (i := 0) (by omega) ?_ ?_).trans ?_)
    · rw [hlen]; simpa using u.2.1
    · rw [hlen]; simpa using u.2.2
    · rw [hlen]; simp
  refine hflat _ (hz s) _ (hz t) ?_
  rw [key, key]
  exact (hj _ _ _).le

/-- Pieces which stay outside the disk are protected by the outer part of the compact set. -/
theorem outer_protected {Ω : Type} {O : Window} {W : ℕ → Type} {E : S17.PassageData Ω O W} {ω : Ω} {r φ : ℕ → ℕ}
    {w : (n : ℕ) → W (r n)} {K : Set O} {p q : O} (hP : S17.Protected E ω r w K p q) (hφ : StrictMono φ)
    {c : ℂ} {R : ℝ} {v : (n : ℕ) → W (r (φ n))} (hv : ∀ n, E.available ω (r (φ n)) (v n))
    (h1 : ∀ n, range (E.draw ω (r (φ n)) (v n)) ⊆ range (E.draw ω (r (φ n)) (w (φ n))))
    (h2 : ∀ n, ∀ z ∈ range (E.draw ω (r (φ n)) (v n)), R ≤ dist z.1 c) {a b : O}
    (ha : Tendsto (fun n => E.draw ω (r (φ n)) (v n) 0) atTop (𝓝 a))
    (hb : Tendsto (fun n => E.draw ω (r (φ n)) (v n) 1) atTop (𝓝 b)) :
    S17.Protected E ω (r ∘ φ) v (K ∩ {z | R ≤ dist z.1 c}) a b := by
  obtain ⟨hr, hK, -, -, -, -, -, hV⟩ := hP
  have hcl : IsClosed {z : O | R ≤ dist z.1 c} :=
    isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
  have hC : IsCompact (K ∩ {z : O | R ≤ dist z.1 c}) := hK.inter_right hcl
  have key : ∀ V : Set O, IsOpen V → K ∩ {z | R ≤ dist z.1 c} ⊆ V →
      ∀ᶠ n in atTop, range (E.draw ω (r (φ n)) (v n)) ⊆ V := by
    intro V hVo hKV
    have h3 := hφ.tendsto_atTop.eventually (hV (V ∪ {z : O | R ≤ dist z.1 c}ᶜ) (hVo.union hcl.isOpen_compl)
      fun z hz => by
        by_cases h4 : z ∈ {z : O | R ≤ dist z.1 c}
        exacts [Or.inl (hKV ⟨hz, h4⟩), Or.inr h4])
    filter_upwards [h3] with n hn z hz
    exact (hn (h1 n hz)).resolve_right fun h4 => h4 (h2 n z hz)
  exact ⟨hr.comp hφ, hC,
    P373.limit_mem hC.isClosed ha fun V hVo hKV => (key V hVo hKV).mono fun n hn => hn ⟨0, rfl⟩,
    P373.limit_mem hC.isClosed hb fun V hVo hKV => (key V hVo hKV).mono fun n hn => hn ⟨1, rfl⟩,
    hv, ha, hb, key⟩

def small (n : ℕ) : ℝ≥0 := ((n:ℝ≥0) + 1)⁻¹

theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

theorem small_real (n : ℕ) : (small n : ℝ) = 1 / ((n:ℝ) + 1) := by simp [small]

theorem small_lim : Tendsto small atTop (𝓝 0) := by
  refine NNReal.tendsto_coe.1 ?_
  simp only [small_real, NNReal.coe_zero]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem small_add (t : ℝ≥0) : Tendsto (fun n => (t : ℝ≥0∞) + small n) atTop (𝓝 t) := by
  have := (ENNReal.tendsto_coe.2 small_lim).const_add (t : ℝ≥0∞)
  simpa using this

theorem cut {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {ω ω' : Ω}
    (hn : x.NormalizedComparison 0 ω) (hn' : x.NormalizedComparison 0 ω')
    (hA : Settled x ξ ω) (hE : S17.OrderedWalkLaws (x.passage ξ 0))
    (hpu : (x.passage ξ 0).PositiveUnits) {c : ℂ} {R₁ R : ℝ}
    (hR : R₁ < R) (hs : ∀ L, SameLower x ξ ((Metric.closedBall c R₁)ᶜ ∩ Metric.ball 0 L) ω ω') {K : Set prototypeChart.1}
    {p q : prototypeChart.1} {t : ℝ≥0} (h : S17.ProtectedCertificate (x.passage ξ 0) ω' K p q t)
    (hp : R < dist p.1 c) (hq : R < dist q.1 c) :
    S17.ProtectedCertificate (x.passage ξ 0) ω K p q t ∨
      ∃ (X Y : prototypeChart.1) (a b : ℝ≥0), dist X.1 c = R ∧ dist Y.1 c = R ∧ a + b ≤ t ∧
        S17.ProtectedCertificate (x.passage ξ 0) ω K p X a ∧
        S17.ProtectedCertificate (x.passage ξ 0) ω K Y q b := by
  obtain ⟨hK, hpK, hqK, hfree⟩ := (P363.certificate_iff_free hE.1 ω' K p q t).1 h
  obtain ⟨C, hC, hKC⟩ := P373.compact_nbhd hK
  have key (n : ℕ) : ∃ᶠ j in atTop, ∃ w : WalkCode, P363.FreeWalk (x.passage ξ 0) ω' j
      (Metric.thickening (1 / ((n:ℝ) + 1)) K ∩ interior C) p q (small n) (t + small n) w ∧
      ∀ a < (x.passage ξ 0).edges ω' j w, ∀ s u : unitInterval,
        dist ((x.passage ξ 0).draw ω' j ((x.passage ξ 0).part j w a (a + 1)) s)
          ((x.passage ξ 0).draw ω' j ((x.passage ξ 0).part j w a (a + 1)) u) ≤ 1 / ((n:ℝ) + 1) := by
    refine Eventually.frequently ?_
    filter_upwards [hfree _ (Metric.isOpen_thickening.inter isOpen_interior)
      (subset_inter (Metric.self_subset_thickening (slack_real n) K) hKC) (small n) (small n) (small_pos n) (small_pos n),
      short_edges (ξ := ξ) hn' (hC.image continuous_subtype_val) (slack_real n)] with j ⟨w, hw⟩ hj
    exact ⟨w, hw, hj w hw.1 fun u => ⟨_, interior_subset (hw.2.2.2.1 ⟨u, rfl⟩).2, rfl⟩⟩
  obtain ⟨r, hr, hw⟩ := extraction_forall_of_frequently key
  choose w hw hmesh using hw
  have hP : S17.Protected (x.passage ξ 0) ω' r w K p q :=
    protected_of_near hr hK hpK hqK (fun n => (hw n).1) (fun n => small_real n ▸ (hw n).2.1)
      (fun n => small_real n ▸ (hw n).2.2.1) fun n => (hw n).2.2.2.1.trans inter_subset_left
  have hcost n := (hw n).2.2.2.2
  obtain ⟨L, hL⟩ := (hK.image continuous_subtype_val).isBounded.subset_ball (0 : ℂ)
  have hKV : ∀ z ∈ K ∩ {z : prototypeChart.1 | R ≤ dist z.1 c}, z.1 ∈ (Metric.closedBall c R₁)ᶜ ∩ Metric.ball 0 L :=
    fun z hz => ⟨fun h3 => absurd (Metric.mem_closedBall.1 h3) (not_le.2 (hR.trans_le hz.2)), hL ⟨z, hz.1, rfl⟩⟩
  have go {φ : ℕ → ℕ} {v : ℕ → WalkCode} {a b : prototypeChart.1} {u : ℝ≥0}
      (h1 : S17.Protected (x.passage ξ 0) ω' (r ∘ φ) v (K ∩ {z | R ≤ dist z.1 c}) a b)
      (h2 : liminf (fun n => (x.passage ξ 0).cost ω' ((r ∘ φ) n) (v n)) atTop ≤ u) :
      S17.ProtectedCertificate (x.passage ξ 0) ω K a b u :=
    P363.certificate_mono (transfer hx hn hA hE.1 (Metric.isClosed_closedBall.isOpen_compl.inter Metric.isOpen_ball) (hs L) h1 hKV h2)
      hK inter_subset_left le_rfl
  by_cases hc : ∃ᶠ n in atTop, ∀ u, R < dist ((x.passage ξ 0).draw ω' (r n) (w n) u).1 c
  · obtain ⟨φ, hφ, hav⟩ := extraction_of_frequently_atTop hc
    refine Or.inl (go (φ := φ) (v := w ∘ φ) (outer_protected hP hφ (fun n => (hw _).1) (fun n => Subset.rfl) ?_
      (hP.2.2.2.2.2.1.comp hφ.tendsto_atTop) (hP.2.2.2.2.2.2.1.comp hφ.tendsto_atTop)) ?_)
    · rintro n _ ⟨u, rfl⟩
      exact (hav n u).le
    · exact (liminf_le_liminf (Eventually.of_forall fun n => hcost (φ n))).trans
        ((small_add t).comp hφ.tendsto_atTop).liminf_eq.le
  · have far {z : prototypeChart.1} (hz : R < dist z.1 c) : {y : prototypeChart.1 | R < dist y.1 c} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)).mem_nhds hz
    have hev : ∀ᶠ n in atTop, ∃ a b, a ≤ b ∧ b ≤ (x.passage ξ 0).edges ω' (r n) (w n) ∧
        |dist ((x.passage ξ 0).vertex ω' (r n) (w n) a).1 c - R| ≤ 1 / ((n:ℝ) + 1) ∧
        |dist ((x.passage ξ 0).vertex ω' (r n) (w n) b).1 c - R| ≤ 1 / ((n:ℝ) + 1) ∧
        (∀ z ∈ range ((x.passage ξ 0).draw ω' (r n) ((x.passage ξ 0).part (r n) (w n) 0 a)), R ≤ dist z.1 c) ∧
        ∀ z ∈ range ((x.passage ξ 0).draw ω' (r n) ((x.passage ξ 0).part (r n) (w n) b
          ((x.passage ξ 0).edges ω' (r n) (w n)))), R ≤ dist z.1 c := by
      filter_upwards [not_frequently.1 hc, hP.2.2.2.2.2.1 (far hp), hP.2.2.2.2.2.2.1 (far hq)] with n h1 h2 h3
      refine cut_vertices hE (hw n).1 (hmesh n) h2 h3 ?_
      by_contra h4
      exact h1 fun u => not_le.1 fun h5 => h4 ⟨u, h5⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    choose a b hab hb va vb ra rb using fun n => hN (n + N) (Nat.le_add_left _ _)
    let P := x.passage ξ 0
    let A (n : ℕ) : WalkCode := P.part (r (n + N)) (w (n + N)) 0 (a n)
    let B (n : ℕ) : WalkCode := P.part (r (n + N)) (w (n + N)) (b n) (P.edges ω' (r (n + N)) (w (n + N)))
    have lawA n := (hE.1 ω' _ _ (hw (n + N)).1).2.2.1 0 (a n) (Nat.zero_le _) ((hab n).trans (hb n))
    have lawB n := (hE.1 ω' _ _ (hw (n + N)).1).2.2.1 (b n) _ (hb n) le_rfl
    have hends n := hE.1 ω' _ _ (hw (n + N)).1
    have hsum (n : ℕ) : P.cost ω' (r (n + N)) (A n) + P.cost ω' (r (n + N)) (B n) ≤ t + small (n + N) := by
      refine le_trans ?_ (hcost (n + N))
      have hT := hpu (r (n + N))
      simp only [S17.PassageData.cost]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hT.le)
      have e1 : P.edges ω' (r (n + N)) (A n) = a n - 0 := (lawA n).2.1
      have e2 : P.edges ω' (r (n + N)) (B n) = P.edges ω' (r (n + N)) (w (n + N)) - b n := (lawB n).2.1
      have h1 := hab n
      have h2 : b n ≤ P.edges ω' (r (n + N)) (w (n + N)) := hb n
      have h3 : P.edges ω' (r (n + N)) (A n) + P.edges ω' (r (n + N)) (B n) ≤
          P.edges ω' (r (n + N)) (w (n + N)) := by rw [e1, e2]; omega
      exact_mod_cast h3
    let s (n : ℕ) : (prototypeChart.1 × prototypeChart.1) × (ℝ≥0∞ × ℝ≥0∞) :=
      ((P.vertex ω' (r (n + N)) (w (n + N)) (a n), P.vertex ω' (r (n + N)) (w (n + N)) (b n)),
        (P.cost ω' (r (n + N)) (A n), P.cost ω' (r (n + N)) (B n)))
    have inC (n : ℕ) {z : prototypeChart.1} (hz : z ∈ range (P.draw ω' (r (n + N)) (w (n + N)))) : z ∈ C :=
      interior_subset ((hw (n + N)).2.2.2.1 hz).2
    have hsC (n : ℕ) : s n ∈ (C ×ˢ C) ×ˢ (univ : Set (ℝ≥0∞ × ℝ≥0∞)) :=
      ⟨⟨inC n ((lawA n).2.2.2.2 ⟨1, (lawA n).2.2.2.1⟩), inC n ((lawB n).2.2.2.2 ⟨0, (lawB n).2.2.1⟩)⟩, mem_univ _⟩
    obtain ⟨⟨⟨X, Y⟩, α, β⟩, -, ψ, hψ, hlim⟩ := ((hC.prod hC).prod isCompact_univ).tendsto_subseq hsC
    have lX : Tendsto (fun n => P.vertex ω' (r (ψ n + N)) (w (ψ n + N)) (a (ψ n))) atTop (𝓝 X) :=
      (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim
    have lY : Tendsto (fun n => P.vertex ω' (r (ψ n + N)) (w (ψ n + N)) (b (ψ n))) atTop (𝓝 Y) :=
      (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim
    have lα : Tendsto (fun n => P.cost ω' (r (ψ n + N)) (A (ψ n))) atTop (𝓝 α) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have lβ : Tendsto (fun n => P.cost ω' (r (ψ n + N)) (B (ψ n))) atTop (𝓝 β) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hφ : StrictMono fun n => ψ n + N := fun m n hmn => Nat.add_lt_add_right (hψ hmn) N
    have hle : α + β ≤ t := le_of_tendsto_of_tendsto' (lα.add lβ) ((small_add t).comp hφ.tendsto_atTop)
      fun n => hsum (ψ n)
    have onR {Z : prototypeChart.1} {z : ℕ → prototypeChart.1} (h1 : Tendsto z atTop (𝓝 Z))
        (h2 : ∀ n, |dist (z n).1 c - R| ≤ 1 / (((ψ n + N : ℕ) : ℝ) + 1)) : dist Z.1 c = R := by
      have h3 : Tendsto (fun n => dist (z n).1 c) atTop (𝓝 (dist Z.1 c)) :=
        ((continuous_subtype_val.dist continuous_const).tendsto Z).comp h1
      refine tendsto_nhds_unique h3 (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h2 ?_))
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    lift α to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top (le_self_add.trans hle)
    lift β to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans hle)
    refine Or.inr ⟨X, Y, α, β, onR lX fun n => va _, onR lY fun n => vb _, by exact_mod_cast hle, ?_, ?_⟩
    · refine go (φ := fun n => ψ n + N) (v := A ∘ ψ) (outer_protected hP hφ (fun n => (lawA _).1)
        (fun n => (lawA _).2.2.2.2) (fun n => ra _) ?_ (lX.congr fun n => ((lawA _).2.2.2.1).symm)) lα.liminf_eq.le
      exact (hP.2.2.2.2.2.1.comp hφ.tendsto_atTop).congr fun n => ((lawA _).2.2.1.trans (hends _).1).symm
    · refine go (φ := fun n => ψ n + N) (v := B ∘ ψ) (outer_protected hP hφ (fun n => (lawB _).1)
        (fun n => (lawB _).2.2.2.2) (fun n => rb _) (lY.congr fun n => ((lawB _).2.2.1).symm) ?_) lβ.liminf_eq.le
      exact (hP.2.2.2.2.2.2.1.comp hφ.tendsto_atTop).congr fun n => ((lawB _).2.2.2.1.trans (hends _).2.1).symm

#print axioms cut
end CriticalFK.P569
