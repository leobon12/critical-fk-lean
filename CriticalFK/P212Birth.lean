import CriticalFK.P212Enter
import CriticalFK.P212Stay
import CriticalFK.P104Geo
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import IGBlueprint.Lib.N15_5HitTransfer

/-! P212: the birth of a piece whose closure stays in the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P212
open P211
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)


section loewner
variable {d : MarkedD} {g : Geometry}

/-- The target component has points as near to the target as one likes. -/
theorem target_close (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ e ∈ targetComponent d g s, dist e d.2 < r := by
  obtain ⟨-, ε, hε, h⟩ := P112.target_spec hd hg s
  set m := min (min ε r) 1 with hm
  have h0 : 0 < m := lt_min (lt_min hε hr) one_pos
  have h1 : m ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : m ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : m ≤ 1 := min_le_right _ _
  refine ⟨((1 - m / 2 : ℝ) : ℂ) * d.2, h _ ⟨max_lt (by linarith) (by linarith), by linarith⟩, ?_⟩
  have hn : ‖d.2‖ = 1 := hd.2.1
  rw [dist_eq_norm, show ((1 - m / 2 : ℝ) : ℂ) * d.2 - d.2 = ((-(m / 2) : ℝ) : ℂ) * d.2 by push_cast; ring,
    norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  linarith

theorem target_grow (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) {S : Set ℂ} (hS : IsPreconnected S)
    (h : S ⊆ D \ parentTrace d g '' Icc 0 s) (hne : (S ∩ targetComponent d g s).Nonempty) : S ⊆ targetComponent d g s := by
  obtain ⟨z, hz, hz'⟩ := hne
  exact P112.comp_max (P112.target_spec hd hg s).1 hS h hz hz'

theorem target_open (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) : IsOpen (targetComponent d g s) :=
  P112.comp_open (P104.trace_closed hg s) (P112.target_spec hd hg s).1

theorem target_off (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) :
    targetComponent d g s ⊆ D \ parentTrace d g '' Icc 0 s := P112.comp_sub (P112.target_spec hd hg s).1

/-- The time of the cut is attained. -/
theorem later (hd : Marks d) (hg : P103.Tame g) {s : ℝ≥0} {z : ℂ} (hz : z ∈ targetComponent d g s) :
    ∃ u, s < u ∧ z ∈ targetComponent d g u := by
  have hT := P112.target_spec hd hg s
  have hc := P103.parentTrace_continuous d hg
  have hy : d.2 ∉ parentTrace d g '' Icc 0 (s + 1) := by
    rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg t ht
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (P104.trace_closed hg (s + 1)).isOpen_compl _ hy
  obtain ⟨e, he, hed⟩ := target_close hd hg s hρ
  have hpc : IsPathConnected (targetComponent d g s) :=
    (target_open hd hg s).isConnected_iff_isPathConnected.1 ⟨⟨z, hz⟩, P112.comp_conn hT.1⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn z hz e he
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hKs : range γ ⊆ D \ parentTrace d g '' Icc 0 s := (range_subset_iff.2 hγ).trans (target_off hd hg s)
  have h1 := P104.trace_later hg hK.isClosed (disjoint_left.2 fun x hx => (hKs hx).2)
  obtain ⟨u, hu, hu1⟩ : ∃ u, Disjoint (range γ) (parentTrace d g '' Icc 0 u) ∧ u ∈ Ioo s (s + 1) :=
    ((eventually_nhdsWithin_of_eventually_nhds h1).and (Ioo_mem_nhdsGT (lt_add_of_pos_right s one_pos))).exists
  refine ⟨u, hu1.1, ?_⟩
  have h2 : ball d.2 ρ ∩ D ⊆ targetComponent d g u := by
    refine target_grow hd hg u ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (fun x hx => ⟨hx.2, fun k => ?_⟩) ?_
    · exact hb hx.1 (image_mono (Icc_subset_Icc_right hu1.2.le) k)
    · obtain ⟨e', he', hed'⟩ := target_close hd hg u hρ
      exact ⟨e', ⟨hed', (target_off hd hg u he').1⟩, he'⟩
  have h3 := target_grow hd hg u (isPreconnected_range γ.continuous)
    (fun x hx => ⟨(hKs hx).1, disjoint_left.1 hu hx⟩) ⟨e, ⟨1, γ.target⟩, h2 ⟨hed, (target_off hd hg s he).1⟩⟩
  exact h3 ⟨0, γ.source⟩

theorem not_mem_birth (hd : Marks d) (hg : P103.Tame g) {z : ℂ} (hf : birthTime d g z < ⊤) :
    z ∉ targetComponent d g (birthTime d g z).toNNReal := by
  intro hz
  obtain ⟨u, hu, hzu⟩ := later hd hg hz
  have h1 : (u : ℝ≥0∞) ≤ birthTime d g z := by
    refine le_iInf fun s => ENNReal.coe_le_coe.2 ?_
    by_contra k
    exact s.2 (P103.target_antitone d g (not_le.1 k).le hzu)
  have h2 : u ≤ (birthTime d g z).toNNReal := by
    simpa using ENNReal.toNNReal_mono hf.ne h1
  exact absurd hu (not_lt.2 h2)

theorem mem_before {z : ℂ} {s : ℝ≥0} (h : s < (birthTime d g z).toNNReal) : z ∈ targetComponent d g s := by
  by_contra k
  have h1 : birthTime d g z ≤ s := iInf_le_of_le ⟨s, k⟩ le_rfl
  have h2 : (birthTime d g z).toNNReal ≤ s := by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h1
  exact absurd h (not_lt.2 h2)

end loewner

variable {c : ℝ} {h : Fld dWin} {d : MarkedD} {g : Geometry} {q : Curve}

/-- What the birth of a piece `C` gives. -/
structure Born (d : MarkedD) (g : Geometry) (C : Set ℂ) (s : ℝ≥0) : Prop where
  fin : birthTime d g (rationalPoint (firstProbe C)) < ⊤
  time : (birthTime d g (rationalPoint (firstProbe C))).toNNReal = s
  probe : rationalPoint (firstProbe C) ∈ C
  region : bornRegion d g (rationalPoint (firstProbe C)) = C
  comp : IsComp (D \ parentTrace d g '' Icc 0 s) C
  before : ∀ r < s, C ⊆ targetComponent d g r
  after : Disjoint C (targetComponent d g s)

theorem frontier_piece {F : Set ℂ} (hF : IsClosed F) {z₀ w : ℂ} (hw : w ∈ frontier (piece F z₀)) (hD : w ∈ D) : w ∈ F := by
  by_contra k
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ((isOpen_ball : IsOpen (ball (0 : ℂ) 1)).sdiff hF) w ⟨hD, k⟩
  have hUo : IsOpen (piece F z₀) := (isOpen_ball.sdiff hF).connectedComponentIn
  obtain ⟨x, hx, hxU⟩ := mem_closure_iff.1 (frontier_subset_closure hw) _ isOpen_ball (mem_ball_self hr)
  refine hw.2 ?_
  rw [hUo.interior_eq, piece, connectedComponentIn_eq hxU]
  exact (convex_ball w r).isPreconnected.subset_connectedComponentIn hx hb (mem_ball_self hr)

/-- **A piece with closure in the disk is born.** -/
theorem Tour.born (T : Tour c h d.2 g (parentTrace d g) q) (hd : Marks d) (hg : P106.Gen g) {z₀ : ℂ}
    (hz₀ : z₀ ∈ D \ P212.found c h q) (hin : closure (piece (P212.found c h q) z₀) ⊆ D) :
    ∃ s, Born d g (piece (P212.found c h q) z₀) s := by
  set F := P212.found c h q with hFd
  set C := piece F z₀ with hC
  have hFc : IsClosed F := T.found_closed
  have hCo : IsOpen C := (isOpen_ball.sdiff hFc).connectedComponentIn
  have hCs : C ⊆ D \ F := piece_sub _ _
  have hzC : z₀ ∈ C := mem_connectedComponentIn hz₀
  have hβF : ∀ t, parentTrace d g t ∈ F := fun t => by rw [hFd, T.found]; exact Or.inr ⟨t, rfl⟩
  have hprobe : rationalPoint (firstProbe C) ∈ C := by
    have hex := P112.exists_probe hCo ⟨z₀, hzC⟩
    rw [firstProbe, dite_eq_left hex]; exact Nat.find_spec hex
  set n := rationalPoint (firstProbe C) with hn
  have hyC : d.2 ∉ closure C := fun k => by
    have h1 := mem_ball_zero_iff.1 (hin k)
    have h2 : ‖d.2‖ = 1 := hd.2.1
    linarith
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := C)).isOpen_compl _ hyC
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (T.lim.eventually (ball_mem_nhds d.2 hr))
  have hgone : n ∉ targetComponent d g s₀ := by
    intro hnT
    obtain ⟨e, he, hed⟩ := target_close hd hg.tame s₀ hr
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame s₀).1) hCo ⟨n, hnT, hprobe⟩
      ⟨e, he, fun k => hb hed (subset_closure k)⟩
    have hwc := frontier_subset_closure hwf
    have hwF := frontier_piece hFc hwf (hin hwc)
    rw [hFd, T.found] at hwF
    rcases hwF with rfl | ⟨u, rfl⟩
    · exact hyC hwc
    · rcases le_total u s₀ with hu | hu
      · exact (target_off hd hg.tame s₀ hw).2 ⟨u, ⟨zero_le, hu⟩, rfl⟩
      · exact hb (hs₀ u hu) hwc
  have hfin : birthTime d g n < ⊤ := lt_of_le_of_lt (iInf_le_of_le ⟨s₀, hgone⟩ le_rfl) ENNReal.coe_lt_top
  set s := (birthTime d g n).toNNReal with hs
  have hnot := not_mem_birth hd hg.tame hfin
  have hnA : n ∈ D \ parentTrace d g '' Icc 0 s :=
    ⟨(hCs hprobe).1, by rintro ⟨t, -, ht⟩; exact (hCs hprobe).2 (ht ▸ hβF t)⟩
  have hB : IsComp (D \ parentTrace d g '' Icc 0 s) (bornRegion d g n) := ⟨n, hnA, rfl⟩
  have hnB : n ∈ bornRegion d g n := mem_connectedComponentIn hnA
  have hoff : ∀ t : ℝ≥0, C ⊆ D \ parentTrace d g '' Icc 0 t := fun t x hx =>
    ⟨(hCs hx).1, by rintro ⟨u, -, hu⟩; exact (hCs hx).2 (hu ▸ hβF u)⟩
  have hTd : Disjoint (bornRegion d g n) (targetComponent d g s) := disjoint_left.2 fun x hx hx' =>
    hnot (P112.comp_eq hB (P112.target_spec hd hg.tame s).1 hx hx' ▸ hnB)
  have hBo := P112.comp_open (P104.trace_closed hg.tame s) hB
  have hreg : bornRegion d g n = C := by
    refine Subset.antisymm ?_ (P112.comp_max hB (piece_conn _ _) (hoff s) hprobe hnB)
    have h1 : bornRegion d g n ⊆ D \ F := by
      refine fun w hw => ⟨(P112.comp_sub hB hw).1, fun hwF => ?_⟩
      rw [hFd, T.found] at hwF
      rcases hwF with e | ⟨t, rfl⟩
      · have h1 := mem_ball_zero_iff.1 (P112.comp_sub hB hw).1
        have h2 : ‖d.2‖ = 1 := hd.2.1
        rw [e] at h1; linarith
      · rcases le_total t s with ht | ht
        · exact (P112.comp_sub hB hw).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
        · exact no_return hd hg ht hBo hTd hw
    rw [hC, piece, connectedComponentIn_eq (show n ∈ connectedComponentIn (D \ F) z₀ from hprobe)]
    exact (P112.comp_conn hB).subset_connectedComponentIn hnB h1
  refine ⟨s, hfin, rfl, hprobe, hreg, hreg ▸ hB, fun r hr => ?_, hreg ▸ hTd⟩
  exact target_grow hd hg.tame r (piece_conn _ _) (hoff r) ⟨n, hprobe, mem_before hr⟩

/-- A compact set which does not separate the plane and touches the past in a connected set cannot help to
cut off a region outside of it. -/
theorem no_split (hd : Marks d) (hg : P106.Gen g) {C : Set ℂ} {s a : ℝ≥0} (B : Born d g C s) (ha : a < s) {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) (hsub : parentTrace d g '' Icc a s ⊆ K)
    (hint : IsPreconnected ((sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 a) ∩ K)) (hy : d.2 ∉ K) : C ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hy
  obtain ⟨e, he, hed⟩ := target_close hd hg.tame s hρ
  have hTa := target_off hd hg.tame a
  have hA : IsCompact (sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 a) :=
    (isCompact_sphere _ _).union (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame))
  obtain ⟨E, hE, hxE, heE, hEs⟩ := jan_plane hA hK hint (P112.comp_conn (P112.target_spec hd hg.tame a).1) hKc
    (disjoint_left.2 fun z hz hz' => by
      rcases hz' with k | k
      · have h1 := mem_ball_zero_iff.1 (hTa hz).1
        have h2 := mem_sphere_zero_iff_norm.1 k
        linarith
      · exact (hTa hz).2 k) disjoint_compl_left (B.before a ha hx) (P103.target_antitone d g ha.le he) hxK (hb hed)
    (by
      have : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball _ one_ne_zero
      show frontier (ball (0 : ℂ) 1) ⊆ _
      rw [this]; exact subset_union_left) (hTa (B.before a ha hx)).1
  have h1 : E ⊆ targetComponent d g s := by
    refine target_grow hd hg.tame s hE (fun z hz => ⟨(hEs hz).1, ?_⟩) ⟨e, heE, he⟩
    rintro ⟨t, ht, rfl⟩
    rcases le_total t a with k | k
    · exact (hEs hz).2 (Or.inl (Or.inr ⟨t, ⟨zero_le, k⟩, rfl⟩))
    · exact (hEs hz).2 (Or.inr (hsub ⟨t, ⟨k, ht.2⟩, rfl⟩))
  exact disjoint_left.1 B.after hx (h1 hxE)

theorem compl_disc {K : Set ℂ} (e : ℂ ≃ₜ ℂ) (he : e '' closedBall 0 1 = K) : IsPreconnected Kᶜ := by
  rw [← he, ← image_compl_eq e.bijective]
  exact (Lib.N15_5.isConnected_compl_closedBall_complex (0 : ℂ) zero_le_one).isPreconnected.image _ e.continuous.continuousOn

/-- **A region born at the end of an excursion is the inside of a loop.** -/
theorem Tour.positive (T : Tour c h d.2 g (parentTrace d g) q) (H : Loops c h) (hq : OnLayer c h q) (hd : Marks d) (hg : P106.Gen g)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D \ P212.found c h q) {s : ℝ≥0} (B : Born d g (piece (P212.found c h q) z₀) s)
    (hp : isPositiveBirth g s) : ∃ k ∈ metLoops dWin (fullLayer dWin c h) q.trace,
      piece (P212.found c h q) z₀ = points (cell dWin (fullLayer dWin c h) k) := by
  obtain ⟨n, a, b, hn, rfl⟩ := hp
  obtain ⟨⟨hab, heq, hinj⟩, hdis, k, hk, hrim⟩ := T.loop n a s hn
  refine ⟨k, hk, ?_⟩
  set F := P212.found c h q with hFd
  set V := points (cell dWin (fullLayer dWin c h) k) with hV
  obtain ⟨e, he1, he2⟩ := T.jordan hk H
  have hVo : IsOpen V := (cell dWin (fullLayer dWin c h) k).isOpen
  have hcl : closure V = V ∪ frontier V := closure_eq_self_union_frontier V
  have hK : e '' closedBall 0 1 = closure V := by
    rw [hcl, ← ball_union_sphere, image_union, he1, he2]
  have hβF : ∀ t, parentTrace d g t ∈ F := fun t => by rw [hFd, T.found]; exact Or.inr ⟨t, rfl⟩
  have hrF : frontier V ⊆ F := fun x hx => Or.inr (mem_iUnion₂.2 ⟨k, hk, hx⟩)
  have hfree := cell_free hq H hk.1
  have hCK : piece F z₀ ⊆ closure V := by
    refine no_split hd hg B hab (hK ▸ (isCompact_closedBall _ _).image e.continuous) (compl_disc e hK)
      (by rw [← hrim]; exact frontier_subset_closure) ?_ ?_
    · refine Set.Subsingleton.isPreconnected ?_
      have key : ∀ x ∈ (sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 a) ∩ closure V, x = parentTrace d g a := by
        rintro x ⟨hx | ⟨t, ht, rfl⟩, hxV⟩
        · have h1 := mem_ball_zero_iff.1 (H.ins k hk.1 hxV)
          have h2 := mem_sphere_zero_iff_norm.1 hx
          linarith
        · rw [hcl] at hxV
          rcases hxV with hxV | hxV
          · exact absurd (hβF t) (hfree hxV).2
          · change _ ∈ frontier (points _) at hxV
            rw [hrim] at hxV
            obtain ⟨t', ht', e'⟩ := hxV
            rcases ht'.1.eq_or_lt with rfl | h1
            · exact e'.symm
            · rcases ht'.2.eq_or_lt with rfl | h2
              · exact e'.symm.trans heq.symm
              · exact absurd ⟨t, ht, rfl⟩ (disjoint_left.1 hdis ⟨t', ⟨h1, h2⟩, e'⟩)
      exact fun x hx x' hx' => (key x hx).trans (key x' hx').symm
    · intro k1
      have h1 := mem_ball_zero_iff.1 (H.ins k hk.1 k1)
      have h2 : ‖d.2‖ = 1 := hd.2.1
      linarith
  have hCV : piece F z₀ ⊆ V := fun x hx => by
    have h1 := hCK hx
    rw [hcl] at h1
    exact h1.resolve_right fun h2 => (piece_sub _ _ hx).2 (hrF h2)
  refine Subset.antisymm hCV ?_
  have h1 : z₀ ∈ piece F z₀ := mem_connectedComponentIn hz₀
  exact piece_max (P211.cell_preconn _ _ _) (hCV h1) hfree

/-- **The inside of a loop is born at the end of its excursion.** -/
theorem Tour.loop_birth (T : Tour c h d.2 g (parentTrace d g) q) (H : Loops c h) (hd : Marks d) (hg : P106.Gen g)
    {k : ℕ} (hk : k ∈ metLoops dWin (fullLayer dWin c h) q.trace) {s : ℝ≥0}
    (B : Born d g (points (cell dWin (fullLayer dWin c h) k)) s) : isPositiveBirth g s := by
  obtain ⟨n, a, b, hn, hrim⟩ := T.all k hk
  obtain ⟨⟨hab, heq, hinj⟩, hdis, -⟩ := T.loop n a b hn
  set V := points (cell dWin (fullLayer dWin c h) k) with hV
  have hVo : IsOpen V := (cell dWin (fullLayer dWin c h) k).isOpen
  have hin : closure V ⊆ D := H.ins k hk.1
  have h1 : s ≤ b := by
    by_contra hlt
    have hVT := B.before b (not_le.1 hlt)
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := V)).isOpen_compl d.2 (fun k1 => by
      have h1 := mem_ball_zero_iff.1 (hin k1)
      have h2 : ‖d.2‖ = 1 := hd.2.1
      linarith)
    obtain ⟨e, he, hed⟩ := target_close hd hg.tame b hr
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame b).1) hVo
      ⟨_, hVT B.probe, B.probe⟩ ⟨e, he, fun k => hb hed (subset_closure k)⟩
    change w ∈ frontier (points _) at hwf
    rw [hrim] at hwf
    exact (target_off hd hg.tame b hw).2 (image_mono (Icc_subset_Icc_left zero_le) hwf)
  rcases h1.eq_or_lt with rfl | hlt
  · exact ⟨n, a, s, hn, rfl⟩
  exfalso
  have hfr : parentTrace d g '' Icc a b ⊆ parentTrace d g '' Icc 0 s := by
    rw [← hrim]
    intro x hx
    have h2 := P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame)) B.comp hx
    refine h2.resolve_left fun h3 => ?_
    have h4 := mem_ball_zero_iff.1 (hin (frontier_subset_closure hx))
    have h5 := mem_sphere_zero_iff_norm.1 h3
    linarith
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hab hlt)
  have hat : a < t := (le_max_left _ _).trans_lt ht1
  have hst : s < t := (le_max_right _ _).trans_lt ht1
  obtain ⟨t', ht', e⟩ := hfr ⟨t, ⟨hat.le, ht2.le⟩, rfl⟩
  rcases le_or_gt t' a with k1 | k1
  · exact disjoint_left.1 hdis ⟨t, ⟨hat, ht2⟩, rfl⟩ ⟨t', ⟨zero_le, k1⟩, e⟩
  · have := hinj ⟨k1.le, ht'.2.trans_lt hlt⟩ ⟨hat.le, ht2⟩ e
    exact absurd (this ▸ ht'.2) (not_le.2 hst)

/-- **No birth inside an excursion**: the root of a born region is on the line. -/
theorem Tour.root_line (T : Tour c h d.2 g (parentTrace d g) q) (H : Loops c h) (hd : Marks d) (hg : P106.Gen g)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D \ P212.found c h q) {s : ℝ≥0} (B : Born d g (piece (P212.found c h q) z₀) s) :
    pt (parentTrace d g s) ∈ q.trace := by
  have hnot : s ∉ inExcursion g := by
    rintro ⟨n, a, b, hn, has, hsb⟩
    obtain ⟨⟨hab, heq, hinj⟩, hdis, k, hk, hrim⟩ := T.loop n a b hn
    have hc := P103.parentTrace_continuous d hg.tame
    have hK : IsCompact (parentTrace d g '' Icc a s) := isCompact_Icc.image hc
    have hsubr : parentTrace d g '' Icc a s ⊆ frontier (points (cell dWin (fullLayer dWin c h) k)) := by
      rw [hrim]; exact image_mono (Icc_subset_Icc_right hsb.le)
    have hKc : IsPreconnected (parentTrace d g '' Icc a s)ᶜ := by
      have h1 := InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc (Q := fun t : ℝ => parentTrace d g t.toNNReal)
        (NNReal.coe_lt_coe.2 has) (hc.comp continuous_real_toNNReal).continuousOn ?_
      · convert h1.isPreconnected using 2
        ext z
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t, ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩, by simp⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.toNNReal, ⟨NNReal.le_toNNReal_of_coe_le ht.1, Real.toNNReal_le_iff_le_coe.2 ht.2⟩, rfl⟩
      · intro x hx x' hx' e
        have hx0 : (0 : ℝ) ≤ x := a.2.trans hx.1
        have hx0' : (0 : ℝ) ≤ x' := a.2.trans hx'.1
        have h2 := hinj (x₁ := x.toNNReal) (x₂ := x'.toNNReal)
          ⟨NNReal.le_toNNReal_of_coe_le hx.1, (Real.toNNReal_le_iff_le_coe.2 hx.2).trans_lt hsb⟩
          ⟨NNReal.le_toNNReal_of_coe_le hx'.1, (Real.toNNReal_le_iff_le_coe.2 hx'.2).trans_lt hsb⟩ e
        rw [← Real.coe_toNNReal x hx0, ← Real.coe_toNNReal x' hx0', h2]
    have hCK := no_split hd hg B has hK hKc Subset.rfl ?_ ?_
    · have h1 : z₀ ∈ piece (P212.found c h q) z₀ := mem_connectedComponentIn hz₀
      obtain ⟨t, -, ht⟩ := hCK h1
      exact hz₀.2 (by rw [T.found, ← ht]; exact Or.inr ⟨t, rfl⟩)
    · refine Set.Subsingleton.isPreconnected ?_
      have key : ∀ x ∈ (sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 a) ∩ parentTrace d g '' Icc a s,
          x = parentTrace d g a := by
        rintro x ⟨hx, t', ht', rfl⟩
        rcases ht'.1.eq_or_lt with rfl | h1
        · rfl
        rcases hx with hx | hx
        · have h2 := mem_ball_zero_iff.1 (H.ins k hk.1 (frontier_subset_closure (hsubr ⟨t', ht', rfl⟩)))
          have h3 := mem_sphere_zero_iff_norm.1 hx
          linarith
        · exact absurd hx (disjoint_left.1 hdis ⟨t', ⟨h1, ht'.2.trans_lt hsb⟩, rfl⟩)
      exact fun x hx x' hx' => (key x hx).trans (key x' hx').symm
    · rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg.tame t ht
  rw [T.line]
  exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ hnot))

/-- The root of a born region whose closure stays in the disk is a boundary point of it. -/
theorem Born.root_mem {C : Set ℂ} {s : ℝ≥0} (B : Born d g C s) (hd : Marks d) (hg : P106.Gen g) :
    parentTrace d g s ∈ closure C := by
  by_contra hn
  have hc := P103.parentTrace_continuous d hg.tame
  have h0 : 0 < s := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    have h1 : targetComponent d g 0 = D := by
      have e : D \ parentTrace d g '' Icc 0 0 = D := by
        refine Subset.antisymm sdiff_subset fun w hw => ⟨hw, ?_⟩
        rintro ⟨t, ht, rfl⟩
        have h2 : t = 0 := le_antisymm ht.2 ht.1
        subst h2
        have h3 := mem_ball_zero_iff.1 hw
        rw [P112.trace_zero hd hg.tame hg.full0] at h3
        exact lt_irrefl _ h3
      obtain ⟨z, hz, e'⟩ := (P112.target_spec hd hg.tame 0).1
      have h2 : targetComponent d g 0 = connectedComponentIn (D \ parentTrace d g '' Icc 0 0) z := e'
      have hz' : z ∈ D \ parentTrace d g '' Icc 0 0 := hz
      rw [e] at h2 hz'
      rw [h2]
      exact Subset.antisymm (connectedComponentIn_subset _ _)
        ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn hz' Subset.rfl)
    exact disjoint_left.1 B.after B.probe (h1 ▸ (P112.comp_sub B.comp B.probe).1)
  obtain ⟨r, hr, hr'⟩ : ∃ r < s, ∀ t ∈ Icc r s, parentTrace d g t ∉ closure C := by
    have h1 : (parentTrace d g) ⁻¹' (closure C)ᶜ ∈ 𝓝 s :=
      hc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hn)
    obtain ⟨l, hl, hl'⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h0).1 (mem_nhdsWithin_of_mem_nhds h1)
    obtain ⟨r, h2, h3⟩ := exists_between (show l < s from hl)
    exact ⟨r, h3, fun t ht => hl' ⟨h2.trans_le ht.1, ht.2⟩⟩
  have hCo : IsOpen C := P112.comp_open (P104.trace_closed hg.tame s) B.comp
  obtain ⟨e, he⟩ : (targetComponent d g s).Nonempty := let ⟨e, he, _⟩ := target_close hd hg.tame s one_pos; ⟨e, he⟩
  have he' := P103.target_antitone d g hr.le he
  obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame r).1) hCo
    ⟨_, B.before r hr B.probe, B.probe⟩ ⟨e, he', fun k => disjoint_left.1 B.after k he⟩
  have hwo := target_off hd hg.tame r hw
  rcases P112.frontier_rim (isCompact_Icc.image hc) B.comp hwf with k | ⟨t, ht, rfl⟩
  · have h1 := mem_ball_zero_iff.1 hwo.1
    have h2 := mem_sphere_zero_iff_norm.1 k
    linarith
  · rcases le_total t r with k | k
    · exact hwo.2 ⟨t, ⟨zero_le, k⟩, rfl⟩
    · exact hr' t ⟨k, ht.2⟩ (frontier_subset_closure hwf)

end CriticalFK.P212
