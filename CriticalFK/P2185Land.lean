import CriticalFK.P2185Exist
import CriticalFK.P2110Arcs

/-! P2185: `P2114.Land` for one surface, from `Calm`, `Sides`, and `Meets` (a position of the rim of b which is the point c of the ring d is a point of the cell of b).
IDEA. Levels just below a landing (just below the start, for the source; just above 0, for the target) are the points of the ring next to the landing, and a small bridge child of b swallows them soon after. Its cell is small, contains these points of
the ring, and touches the trunk at its birth. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 P598 P2067 P1645 P2114 P2069 P143 P1676
open P1153 (path G)
open P2036 (nd)
open P1552 (track life)

variable {v : SurfaceInput}

/-- **Points of rims of the finite maps**: the position r of the rim of b, which is the point c of the ring d, is a point of the cell of b. -/
def Meets (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop := ∀ b r d c, Fix v b r d c → ringPath v D V d c ∈ P598.core .marks v b

theorem Fix.ring {b r d c} (h : Fix v b r d c) : d = [] ∨ ∃ b n k τ c, d = P598.kid b n ∧ BornAt v b n k τ ∧ nodeAt v d = some c ∧ c.2.1 = true := by
  induction h with
  | blue => exact .inl rfl
  | red => exact .inl rfl
  | whole h => obtain ⟨h1, c, h2, h3, -⟩ := h; exact .inr ⟨_, _, _, _, c, rfl, h1, h2, h3⟩
  | old _ _ _ _ _ _ _ ih => exact ih
  | new _ _ h => obtain ⟨h1, c, h2, h3, -⟩ := h; exact .inr ⟨_, _, _, _, c, rfl, h1, h2, h3⟩

theorem ring_cont (F : P2036.TreeFacts v) {D V} (T : Toured v D V) {d : S12.Address} (hd : d = [] ∨ ∃ b n k τ c, d = P598.kid b n ∧ BornAt v b n k τ ∧ nodeAt v d = some c ∧ c.2.1 = true) : Continuous (ringPath v D V d) := by
  have R := T.ready F
  obtain ⟨p, hw⟩ : ∃ p, Whole D (V d) p := by
    rcases hd with rfl | ⟨b, n, k, τ, c, rfl, h1, h2, h3⟩
    · exact ⟨_, whole_of T.tour.blue⟩
    · exact ⟨_, enters_kid F T h1 h2 h3⟩
  obtain ⟨s, hs, H⟩ := (T.nice _ (R.tour.met d)).disk
  refine (K13.quantum D.1 (V d).caller).continuous_embed.comp ((P91.label_cont hs H hw.circle).comp ?_)
  unfold P1480.turnTo
  split_ifs <;> fun_prop

/-! Minima between cuts. -/

theorem low_join {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {c : Cut} {t ρ : ℝ≥0} {bit : Bool} {H : ℝ} (hc : Le c (t,bit)) (ht : t < ρ) (h1 : H < sInf (lset f c (t,bit))) (h2 : H < sInf (lset f (t,true) (ρ,false))) :
    H < sInf (lset f c (ρ,false)) := by
  have bdd : ∀ c c' : Cut, BddBelow (lset f c c') := fun c c' => ((MoT.S33J1.bdd hf c.1 c'.1).union (bddBelow_singleton (a := Function.leftLim f c.1))).mono (by
    rintro x (⟨r, h1, h2, -, rfl⟩ | ⟨-, -, rfl⟩)
    · exact .inl ⟨r, ⟨h1, h2⟩, rfl⟩
    · exact .inr rfl)
  have hct : c.1 ≤ t := hc.elim (fun h => (show c.1 < t from h).le) fun h => (show c.1 = t from h.1).le
  refine (lt_min h1 h2).trans_le (le_csInf ⟨f t, .inl ⟨t, hct, ht.le, fun e => absurd e ht.ne, rfl⟩⟩ ?_)
  rintro x (⟨r, a1, a2, a3, rfl⟩ | ⟨a1, a2, rfl⟩)
  · rcases lt_or_ge r t with h | h
    · exact (min_le_left _ _).trans (csInf_le (bdd _ _) (.inl ⟨r, a1, h.le, fun e => absurd e h.ne, rfl⟩))
    · exact (min_le_right _ _).trans (csInf_le (bdd _ _) (.inl ⟨r, h, a2, a3, rfl⟩))
  · exact (min_le_left _ _).trans (csInf_le (bdd _ _) (.inr ⟨a1, hct, rfl⟩))

theorem low_le_left {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t ρ : ℝ≥0} (ht : t < ρ) : sInf (lset f (t,true) (ρ,false)) ≤ Function.leftLim f ρ := by
  refine P143.le_leftLim_of hf ht fun s hs => csInf_le ((MoT.S33J1.bdd hf t ρ).mono ?_) (.inl ⟨s, hs.1.le, hs.2.le, fun e => absurd e hs.2.ne, rfl⟩)
  rintro x (⟨r, h1, h2, -, rfl⟩ | ⟨h1, -⟩)
  · exact ⟨r, ⟨h1, h2⟩, rfl⟩
  · cases h1

/-- **What is used of one surface**, with its exploration. -/
structure Quiet (v : SurfaceInput) : Prop extends Calm v where
  sides : Sides v
  left : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd v b) → 0 < Function.leftLim (sideVal (path (nd v b)) s) t
  down : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd v b) → (t = 0 ∨ Function.leftLim (sideVal (path (nd v b)) s) t ≠ sideVal (path (nd v b)) s t) → ¬ FwdAt (sideVal (path (nd v b)) s) t (sideVal (path (nd v b)) s t)
  ends : ∀ b (ε : ℝ), 0 < ε → ∃ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd v b) ∧ sideVal (path (nd v b)) .left t < ε

variable {D : K13.Data} {V : S12.Address → K13.Visit}

/-- **Cells of children are small, up to finitely many birth times.** -/
theorem small_cells (F : P2066.Facts v) (T : Toured v D V) (b : S12.Address) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ≥0, E.Finite ∧ (∀ τ ∈ E, (τ : ℝ≥0∞) < lifeOf (nd v b)) ∧ ∀ n k τ, BornAt v b n k τ → τ ∉ E → ∀ y ∈ P598.core .marks v (P598.kid b n), ∀ y' ∈ P598.core .marks v (P598.kid b n), dist y y' ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (K13.frame v.2.1.1.1).continuous) ε hε
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn hδ
  obtain ⟨A, hA⟩ := F.tree.mesh r (by exact_mod_cast hr0)
  have one : ∀ a : S12.Address, {τ : ℝ≥0 | G (path (nd v b)) τ ≠ 0 ∧ P594.perimOf (v.1 a) = |G (path (nd v b)) τ|}.Subsingleton := fun a τ h τ' h' => F.tree.ties b τ τ' h.1 (h.2.symm.trans h'.2)
  refine ⟨⋃ a ∈ A, {τ : ℝ≥0 | G (path (nd v b)) τ ≠ 0 ∧ P594.perimOf (v.1 a) = |G (path (nd v b)) τ|}, A.finite_toSet.biUnion fun a _ => (one a).finite, ?_, fun n k τ hb hτ y hy y' hy' => ?_⟩
  · intro τ h
    obtain ⟨a, -, h⟩ := mem_iUnion₂.1 h
    exact F.tree.last b τ h.1
  · obtain ⟨h1, h2⟩ := F.jump_of hb
    have hn : P873.child b n ∉ A := fun h => hτ (mem_iUnion₂.2 ⟨_, h, h1, h2⟩)
    rw [show P598.kid b n = P873.child b n from P1860.kid_child b n, show P598.core .marks v (P873.child b n) = K13.core v (P873.child b n) from rfl, (T.nodes _).2.1, ← (T.nodes _).2.2] at hy hy'
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨z', hz', rfl⟩ := hy'
    exact (hu ((hA _ hn (z, z') hz hz').trans_lt hr)).le

/-- The point of the trunk of b at the time u. -/
def pt (D : K13.Data) (V : S12.Address → K13.Visit) (b : S12.Address) (u : ℝ≥0) : ST1.Sphere := track D (V b).caller (V b).goal ((V b).start + u)

theorem pt_touch (F : P2066.Facts v) (T : Toured v D V) {b n k τ} (h : BornAt v b n k τ) : pt D V b τ ∈ P598.core .marks v (P598.kid b n) := by
  have R := T.ready F.tree
  have := R.touch (fun a => (T.nodes a).2.1) ((R.born b n k τ).1 h)
  rwa [show P598.kid b n = P873.child b n from P1860.kid_child b n]

theorem pt_cont (F : P2066.Facts v) (T : Toured v D V) {b : S12.Address} {τ : ℝ≥0} (h : (τ : ℝ≥0∞) < lifeOf (nd v b)) : ContinuousAt (pt D V b) τ := by
  have R := T.ready F.tree
  have hopen : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life D (V b).caller (V b).goal} := isOpen_Iio.preimage ENNReal.continuous_coe
  exact ContinuousAt.comp (f := fun u : ℝ≥0 => (V b).start + u) ((P2036.track_cont (R.run b)).continuousAt (hopen.mem_nhds ((R.alive b τ).1 h))) (by fun_prop)

/-- **The landing.** If levels just below the value at t₀ are, at every later birth which passes them for the first time, points of the ring d near c, then the point c of the ring d is the point of the trunk at the time t₀. -/
theorem arrive (Q : Quiet v) (T : Toured v D V) (M : Meets v D V) {b : S12.Address} {s : F14.Side} {t₀ : ℝ≥0} (ht : (t₀ : ℝ≥0∞) < lifeOf (nd v b))
    (hd : t₀ = 0 ∨ Function.leftLim (sideVal (path (nd v b)) s) t₀ ≠ sideVal (path (nd v b)) s t₀) {d : S12.Address} (hring : Continuous (ringPath v D V d)) {c σ : ℝ}
    (hs : ∀ᶠ η : ℝ in 𝓝[<] 0, ∀ ρ : ℝ≥0, t₀ < ρ → sideVal (path (nd v b)) s t₀ + η < lowLim (path (nd v b)) s (t₀,true) (ρ,false) →
      Slot v b (nd v b) s (ρ,false) (sideVal (path (nd v b)) s t₀ + η) d (c + σ * η)) :
    ringPath v D V d c = pt D V b t₀ := by
  have hn := Q.facts.node_at b
  have reg := P1675.cadlag_val (path (nd v b)) s
  set f := sideVal (path (nd v b)) s with hf
  refine eq_of_forall_dist_le fun ε hε => ?_
  have h3 : 0 < ε / 3 := by positivity
  -- levels
  have hc : ∀ᶠ η : ℝ in 𝓝[<] 0, dist (ringPath v D V d (c + σ * η)) (ringPath v D V d c) < ε / 3 := by
    have : Tendsto (fun η : ℝ => ringPath v D V d (c + σ * η)) (𝓝 0) (𝓝 (ringPath v D V d c)) := by
      have h : Continuous fun η : ℝ => ringPath v D V d (c + σ * η) := hring.comp (by fun_prop)
      simpa using h.tendsto 0
    exact (Metric.tendsto_nhds.1 this _ h3).filter_mono nhdsWithin_le_nhds
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (-1 : ℝ) < 0 by norm_num)).1 (hs.and hc)
  have hl : l < 0 := hl
  -- times
  obtain ⟨E, hE, -, hsmall⟩ := small_cells Q.facts T b h3
  have hlife : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < lifeOf (nd v b)} := isOpen_Iio.preimage ENNReal.continuous_coe
  have t1 : ∀ᶠ u in 𝓝[>] t₀, dist (pt D V b u) (pt D V b t₀) < ε / 3 ∧ (u : ℝ≥0∞) < lifeOf (nd v b) :=
    ((Metric.tendsto_nhds.1 (pt_cont Q.facts T ht) _ h3).and (hlife.mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  have t2 : ∀ᶠ u in 𝓝[>] t₀, u ∉ E := by
    have : ∀ᶠ u in 𝓝[≠] t₀, u ∉ E := (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (show t₀ ∈ (E \ {t₀})ᶜ by simp) |> fun h => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with u h1 h2 h4 using h1 ⟨h4, h2⟩
    exact this.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
  have t3 : ∀ᶠ u in 𝓝[>] t₀, f t₀ + l / 2 < f u := (show ContinuousWithinAt f (Ioi t₀) t₀ from reg.1 _).eventually_const_lt (by linarith)
  obtain ⟨t', ht', htsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t₀)).1 (t1.and (t2.and t3))
  have ht' : t₀ < t' := ht'
  -- the side goes down at once
  obtain ⟨r, hr, hrf⟩ : ∃ r ∈ Ioo t₀ t', f r < f t₀ := by
    by_contra h
    push Not at h
    exact Q.down b s t₀ ht hd ⟨t', ht', h⟩
  have hrl := (htsub hr).1.2
  have hlow : lowLim (path (nd v b)) s (t₀,true) (r,true) < f t₀ := (csInf_le (P1675.lowSet_bdd _ s _ _) (.inl ⟨r, hr.1.le, le_rfl, fun _ => rfl, rfl⟩)).trans_lt hrf
  obtain ⟨h, h1, h2⟩ := exists_between (max_lt hlow (show f t₀ + l < f t₀ by linarith))
  obtain ⟨n, ρ, L, k1, k2, k3, k4, k5⟩ := Q.sides.dips b _ s t₀ (r,true) hn hrl (.inl hr.1) h ((le_max_left _ _).trans_lt h1) h2
  have k6 : ρ ≤ r := k3.elim (fun h => (show ρ < r from h).le) fun h => (show ρ = r from h.1).le
  have hρ : ρ ∈ Ioo t₀ t' := ⟨k2, k6.trans_lt hr.2⟩
  have k7 : f t₀ + l < h := (le_max_right _ _).trans_lt h1
  have k9 : f t₀ + l < lowLim (path (nd v b)) s (t₀,true) (ρ,false) := by
    refine (show f t₀ + l < f t₀ + l / 2 by linarith).trans_le (le_csInf ⟨f t₀, .inl ⟨t₀, le_rfl, k2.le, fun e => absurd e k2.ne, rfl⟩⟩ ?_)
    rintro x (⟨u, u1, u2, -, rfl⟩ | ⟨u1, -⟩)
    · rcases (show t₀ ≤ u from u1).eq_or_lt with e | e
      · rw [← e]; exact (show f t₀ + l / 2 < f t₀ by linarith).le
      · exact (htsub ⟨e, (show u ≤ ρ from u2).trans_lt hρ.2⟩).2.2.le
    · cases u1
  obtain ⟨H, m1, m2⟩ := exists_between (max_lt (lt_min k4 k5) (lt_min k7 k9))
  have m3 := (le_max_left _ _).trans_lt m1
  have m4 : f t₀ + l < H := (le_max_right _ _).trans_lt m1
  have m5 := m2.trans_le (min_le_left _ _)
  have m6 := m2.trans_le (min_le_right _ _)
  obtain ⟨q1, q2⟩ := hsub (show H - f t₀ ∈ Ioo l 0 from ⟨by linarith, by linarith⟩)
  have q3 := q1 ρ k2 (by rw [add_sub_cancel]; exact m6)
  rw [add_sub_cancel] at q3
  have q4 := M _ _ _ _ (q3.fix hn k1 m3 (m6.trans_le (low_le_left reg k2)))
  have q5 := hsmall n _ ρ k1.1 (htsub hρ).2.1 _ q4 _ (pt_touch Q.facts T k1.1)
  have q6 := (htsub hρ).1.1
  rw [dist_comm] at q2
  linarith [dist_triangle4 (ringPath v D V d c) (ringPath v D V d (c + σ * (H - f t₀))) (pt D V b ρ) (pt D V b t₀)]

theorem left_nhds {P : ℝ → Prop} (h : ∀ᶠ η : ℝ in 𝓝 0, P η) : ∀ᶠ η : ℝ in 𝓝[<] 0, P η := h.filter_mono nhdsWithin_le_nhds

/-- The point of a birth. -/
theorem land_jump (Q : Quiet v) (T : Toured v D V) (M : Meets v D V) {b n s τ L} (hK : Kid v b n s τ false L) :
    ∃ d c, Here v b (some (s,(τ,false))) (sideVal (path (nd v b)) s τ) d c ∧ ringPath v D V d c = pt D V b τ := by
  have hn := Q.facts.node_at b
  obtain ⟨h0, hl, hL⟩ := alive_of hn hK
  obtain ⟨d, c, h1⟩ := Q.exists_land hK
  have hj := jump_left hK hn
  simp only [Bool.false_eq_true, ite_false] at hj
  have hring : d = [] ∨ ∃ b n k τ c, d = P598.kid b n ∧ BornAt v b n k τ ∧ nodeAt v d = some c ∧ c.2.1 = true := by
    rcases h1 with ⟨r, h, -⟩ | ⟨m, ρ, N, ⟨h2, e, h3, h4, -⟩, -, -, rfl, -⟩
    exacts [h.ring, .inr ⟨_, _, _, _, e, rfl, h2, h3, h4⟩]
  obtain ⟨σ, h2⟩ := h1.open Q.perim' hn
  refine ⟨d, c, h1.here hn hl (.inl h0), arrive Q T M hl (.inr (by rw [hj]; linarith)) (ring_cont Q.facts.tree T hring) (σ := σ) ?_⟩
  filter_upwards [left_nhds h2] with η h3 ρ hρ h4
  have reg := P1675.cadlag_val (path (nd v b)) s
  rcases h3 with ⟨r, a1, a2, a3, a4⟩ | ⟨m, ρ', N, a1, a2, a3, a4, a5, a6, a7⟩
  · exact .inl ⟨r, a1, a2, a3, low_join reg (.inl h0) hρ a4 h4⟩
  · have a8 : ρ' < τ := a6.elim (fun h => h) fun h => absurd (h.2 rfl) Bool.false_ne_true
    exact .inr ⟨m, ρ', N, a1, a2, a3, a4, a5, .inl (show ρ' < ρ from a8.trans hρ), low_join reg a6 hρ a7 h4⟩

/-- The source. -/
theorem land_source (Q : Quiet v) (T : Toured v D V) (M : Meets v D V) (b : S12.Address) (h0 : sourceOf (nd v b) ≠ 0) :
    ∃ d c, Here v b none (srcOf (nd v b)) d c ∧ ringPath v D V d c = pt D V b 0 := by
  have hn := Q.facts.node_at b
  have hP := Q.perim b
  obtain ⟨hS, hB⟩ := Q.gen.src b _ hn h0
  have b5 : 0 ≤ srcOf (nd v b) := mul_nonneg hS.1.le hP.le
  have b6 : srcOf (nd v b) < perimOf (nd v b) := by unfold srcOf; nlinarith [hS.2]
  obtain ⟨d, c, h1⟩ := Q.exists_fix b (srcOf (nd v b)) ⟨b5, b6.le⟩ hB
  obtain ⟨σ, h2⟩ := h1.open Q.perim'
  refine ⟨d, c, h1.here, arrive Q T M (s := .left) (by simpa using Q.life_pos b) (.inl rfl) (ring_cont Q.facts.tree T h1.ring) (σ := -σ) ?_⟩
  obtain ⟨b1, b2⟩ := Q.start b
  have b3 := b1 .left; have b4 := b1 .right
  have turn : Tendsto (fun η : ℝ => -η) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hT : aimOf (nd v b) = srcOf (nd v b) + sideVal (path (nd v b)) .left 0 ∨ aimOf (nd v b) = srcOf (nd v b) + sideVal (path (nd v b)) .left 0 - perimOf (nd v b) := by
    have e : (sourceOf (nd v b) + sideOf (nd v b) 0 0 / perimOf (nd v b)) * perimOf (nd v b) = srcOf (nd v b) + sideVal (path (nd v b)) .left 0 := by
      rw [add_mul, div_mul_cancel₀ _ hP.ne']; rfl
    have h5 : 0 < sideOf (nd v b) 0 0 / perimOf (nd v b) := div_pos b3 hP
    have h6 : sideOf (nd v b) 0 0 / perimOf (nd v b) < 1 := (div_lt_one hP).2 (show sideVal (path (nd v b)) .left 0 < perimOf (nd v b) by linarith)
    unfold aimOf
    rcases lt_or_ge (sourceOf (nd v b) + sideOf (nd v b) 0 0 / perimOf (nd v b)) 1 with h | h
    · exact .inl (by rw [Int.fract_eq_self.2 ⟨by linarith [hS.1], h⟩, e])
    · refine .inr ?_
      have : Int.fract (sourceOf (nd v b) + sideOf (nd v b) 0 0 / perimOf (nd v b)) = sourceOf (nd v b) + sideOf (nd v b) 0 0 / perimOf (nd v b) - 1 := by
        rw [← Int.fract_sub_one, Int.fract_eq_self.2 ⟨by linarith, by linarith [hS.2]⟩]
      rw [this, sub_mul, e, one_mul]
  filter_upwards [left_nhds (turn.eventually h2), self_mem_nhdsWithin, left_nhds (Ioi_mem_nhds (show -sideVal (path (nd v b)) .left 0 < 0 by linarith))] with η h3 h4 h5 ρ hρ h6
  have h4 : η < 0 := h4
  have h5 : -sideVal (path (nd v b)) .left 0 < η := h5
  refine .inl ⟨srcOf (nd v b) + -η, by rw [neg_mul, ← mul_neg]; exact h3, ?_, ?_, h6⟩
  · rcases hT with h | h <;> rw [h] <;> intro e <;> linarith
  · rcases hT with h | h
    · simp only [fall, fallLeft, h, show srcOf (nd v b) + -η < srcOf (nd v b) + sideVal (path (nd v b)) .left 0 by linarith, ite_true]; ring
    · simp only [fall, fallLeft, h, not_lt.2 (show srcOf (nd v b) + sideVal (path (nd v b)) .left 0 - perimOf (nd v b) ≤ srcOf (nd v b) + -η by linarith), ite_false]; ring

/-- The target. -/
theorem land_aim (Q : Quiet v) (T : Toured v D V) (M : Meets v D V) (b : S12.Address) :
    ∃ d c, Here v b none (aimOf (nd v b)) d c ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd v b) → ringPath v D V d c ∈ rest .marks v b t := by
  have hn := Q.facts.node_at b
  obtain ⟨d, c, h1⟩ := Q.exists_aim b
  obtain ⟨σ, h2⟩ := h1.open Q.perim'
  refine ⟨d, c, h1.here, fun t ht => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  have reg := P1675.cadlag_val (path (nd v b)) .left
  set f := sideVal (path (nd v b)) .left with hf
  have hc : ∀ᶠ η : ℝ in 𝓝 0, dist (ringPath v D V d (c + σ * η)) (ringPath v D V d c) < ε := by
    have : Tendsto (fun η : ℝ => ringPath v D V d (c + σ * η)) (𝓝 0) (𝓝 (ringPath v D V d c)) := by
      have h : Continuous fun η : ℝ => ringPath v D V d (c + σ * η) := (ring_cont Q.facts.tree T h1.ring).comp (by fun_prop)
      simpa using h.tendsto 0
    exact Metric.tendsto_nhds.1 this _ hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 (h2.and hc)
  -- the side is bounded below up to t
  have hm : 0 < sInf (lset f (0,true) (t,true)) := by
    refine P2186.low_gt reg ⟨_, .inl ⟨0, le_rfl, zero_le, fun _ => rfl, rfl⟩⟩ ?_ fun r hr hv => ?_
    · rintro x (⟨u, u1, u2, -, rfl⟩ | ⟨u1, -⟩)
      · exact (Q.pos b .left u (lt_of_le_of_lt (by exact_mod_cast u2) ht)).le
      · cases u1
    · have : (r : ℝ≥0∞) < lifeOf (nd v b) := lt_of_le_of_lt (by exact_mod_cast hr.2) ht
      exact hv.elim (Q.pos b .left r this).ne' (Q.left b .left r this).ne'
  have h0 : 0 < f 0 := (Q.start b).1 .left
  obtain ⟨h, a1, a2⟩ := exists_between (lt_min hm (lt_min hδ h0))
  have a3 := a2.trans_le (min_le_left _ _)
  have a4 := a2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a5 := a2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t', b1, b2⟩ := Q.ends b h a1
  have b3 : lowLim (path (nd v b)) .left (0,true) (t',true) < h := (csInf_le (P1675.lowSet_bdd _ .left _ _) (.inl ⟨t', zero_le, le_rfl, fun _ => rfl, rfl⟩)).trans_lt b2
  have b4 : Le ((0 : ℝ≥0),true) (t',true) := (eq_or_lt_of_le (zero_le (a := t'))).elim (fun h => .inr ⟨h, fun _ => rfl⟩) .inl
  obtain ⟨n, ρ, L, k1, k2, k3, k4, k5⟩ := Q.sides.dips b _ .left 0 (t',true) hn b1 b4 h b3 a5
  have k6 : (ρ : ℝ≥0∞) < lifeOf (nd v b) := (alive_of hn k1).2.1
  have k7 : t < ρ := by
    by_contra h7
    exact absurd (csInf_le (P1675.lowSet_bdd _ .left (0,true) (t,true)) (.inl ⟨ρ, zero_le, not_lt.1 h7, fun _ => rfl, rfl⟩)) (not_le.2 (k4.trans a3))
  obtain ⟨H, m1, m2⟩ := exists_between (lt_min k4 k5)
  have m3 := m2.trans_le (min_le_left _ _)
  have m4 := m2.trans_le (min_le_right _ _)
  have m0 := (Q.pos b .left ρ k6).trans m1
  obtain ⟨q1, q2⟩ := hsub (y := -H) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos m0]; linarith)
  have e : fall .left (perimOf (nd v b)) (aimOf (nd v b)) (aimOf (nd v b) + -H) = H := by
    simp only [fall, fallLeft, show aimOf (nd v b) + -H < aimOf (nd v b) by linarith, ite_true]; ring
  have q3 : Slot v b (nd v b) .left (ρ,false) H d (c + σ * -H) := .inl ⟨_, q1, by intro h; linarith, e.symm, m4⟩
  have q4 := M _ _ _ _ (q3.fix hn k1 m1 (m4.trans_le (low_le_left reg k2)))
  exact ⟨_, mem_iUnion₂.2 ⟨n, ⟨_, ρ, k1.1, k7⟩, q4⟩, by rw [dist_comm]; exact q2⟩

/-- What is left near the end is near the target. -/
theorem rest_small (Q : Quiet v) (T : Toured v D V) (b : S12.Address) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd v b) ∧ ∀ z ∈ rest .marks v b t, dist z ((K13.quantum D.1 (V b).caller).embed (K13.target D.1 (V b).caller (V b).goal)) ≤ ε := by
  have R := T.ready Q.facts.tree
  obtain ⟨u, h1, h2⟩ := P1860.trunk_end (T.nice _ (R.tour.met b)) (g := (V b).goal) (half_pos hε)
  obtain ⟨E, hE, hEl, hs⟩ := small_cells Q.facts T b (half_pos hε)
  obtain ⟨e, h3, h4⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) < lifeOf (nd v b) ∧ ∀ τ ∈ E, τ ≤ e := by
    rcases E.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simpa using Q.life_pos b, fun τ hτ => by rw [h] at hτ; cases hτ⟩
    · obtain ⟨e, he, h5⟩ := hE.exists_maximal h
      exact ⟨e, hEl e he, fun τ hτ => (le_total τ e).elim id fun h => h5 hτ h⟩
  have h5 : ((u - (V b).start : ℝ≥0) : ℝ≥0∞) < lifeOf (nd v b) := by
    refine (R.alive b _).2 ?_
    rcases le_total u (V b).start with h | h
    · rw [tsub_eq_zero_of_le h]
      exact (R.alive b 0).1 (show ((0 : ℝ≥0) : ℝ≥0∞) < lifeOf (nd v b) by simpa using Q.life_pos b)
    · rw [add_tsub_cancel_of_le h]; exact h1
  refine ⟨max e (u - (V b).start), by rw [ENNReal.coe_max]; exact max_lt h3 h5, ?_⟩
  refine closure_minimal ?_ (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  refine iUnion₂_subset ?_
  rintro n ⟨k, τ, hb, h6⟩ z hz
  have h7 := hs n k τ hb (fun h => absurd (h4 τ h) (not_le.2 ((le_max_left _ _).trans_lt h6))) z hz _ (pt_touch Q.facts T hb)
  have hl : (τ : ℝ≥0∞) < lifeOf (nd v b) := by
    obtain ⟨p, c, a1, -, -, -, a2, -⟩ := hb
    rwa [Q.node a1] at a2
  have h8 := h2 ((V b).start + τ) (tsub_le_iff_left.1 (le_max_right e (u - (V b).start)) |>.trans_lt (by gcongr)) ((R.alive b τ).1 hl)
  have h9 := dist_triangle z (pt D V b τ) ((K13.quantum D.1 (V b).caller).embed (K13.target D.1 (V b).caller (V b).goal))
  change dist (pt D V b τ) _ < _ at h8
  exact (show dist z ((K13.quantum D.1 (V b).caller).embed (K13.target D.1 (V b).caller (V b).goal)) ≤ ε by linarith)

/-- **`P2114.Land`** for one surface. -/
theorem land_of (Q : Quiet v) (T : Toured v D V) (M : Meets v D V) : Land v D V := by
  have R := T.ready Q.facts.tree
  refine ⟨fun b p n s τ L hp hK => ?_, fun b p hp h0 => ?_, fun b p hp => ?_⟩
  · cases Q.node hp
    obtain ⟨d, c, h1, h2⟩ := land_jump Q T M hK
    obtain ⟨h3, h4, -⟩ := alive_of hp hK
    refine ⟨d, c, h1, fun q' => ?_⟩
    rw [h2]
    refine Iff.trans ?_ (track_only Q.facts.tree T h3 ⟨_, hp, h4⟩ q')
    exact ⟨fun h s t a1 a2 a3 => h (s,t) ⟨a1, a2, a3⟩, fun h i hi => h i.1 i.2 hi.1 hi.2.1 hi.2.2⟩
  · cases Q.node hp
    obtain ⟨d, c, h1, h2⟩ := land_source Q T M b h0
    refine ⟨d, c, h1, fun q' => ?_⟩
    rw [h2]
    have hl : ((0 : ℝ≥0) : ℝ≥0∞) < lifeOf (nd v b) := by simpa using Q.life_pos b
    have al : ∀ t, Alive v b t → (t : ℝ≥0∞) < lifeOf (nd v b) := fun t ⟨q, a1, a2⟩ => by rwa [Q.node a1] at a2
    have tr : ∀ t, 0 < t → Alive v b t → trunk .marks v b 0 t = track D (V b).caller (V b).goal '' Icc ((V b).start + 0) ((V b).start + t) := fun t ht ha =>
      R.trunk (fun a => (T.nodes a).2.1) (fun a => (T.nodes a).2.2) b ht ((R.alive b t).1 (al t ha))
    constructor
    · intro h
      refine eq_of_forall_dist_le fun ε hε => ?_
      have hlife : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < lifeOf (nd v b)} := isOpen_Iio.preimage ENNReal.continuous_coe
      obtain ⟨r, r1, r2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show (0 : ℝ≥0) < 1 from one_pos)).1
        (mem_nhdsWithin_of_mem_nhds ((Metric.tendsto_nhds.1 (pt_cont Q.facts T hl) ε hε).and (hlife.mem_nhds hl)))
      obtain ⟨t, t1, t2⟩ := exists_between (show (0 : ℝ≥0) < r from r1)
      have ha : Alive v b t := ⟨_, hp, (r2 ⟨t1.le, t2⟩).2⟩
      have h3 := h t ⟨t1, ha⟩
      dsimp only at h3; rw [tr t t1 ha] at h3
      obtain ⟨u, ⟨u1, u2⟩, rfl⟩ := h3
      obtain ⟨u, rfl⟩ := exists_add_of_le (le_self_add.trans u1)
      exact (r2 ⟨zero_le, (le_of_add_le_add_left u2).trans_lt t2⟩).1.le
    · rintro rfl t ⟨t1, ha⟩
      dsimp only; rw [tr t t1 ha]
      exact mem_image_of_mem _ ⟨le_rfl, by gcongr⟩
  · cases Q.node hp
    obtain ⟨d, c, h1, h2⟩ := land_aim Q T M b
    have al : ∀ t, Alive v b t → (t : ℝ≥0∞) < lifeOf (nd v b) := fun t ⟨q, a1, a2⟩ => by rwa [Q.node a1] at a2
    refine ⟨d, c, h1, fun q' => ⟨fun h => ?_, ?_⟩⟩
    · refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨t, t1, t2⟩ := rest_small Q T b (half_pos hε)
      have a1 := t2 _ (h t ⟨_, hp, t1⟩)
      have a2 := t2 _ (h2 t t1)
      rw [dist_comm] at a2
      linarith [dist_triangle q' ((K13.quantum D.1 (V b).caller).embed (K13.target D.1 (V b).caller (V b).goal)) (ringPath v D V d c)]
    · rintro rfl t ha
      exact h2 t (al t ha)

end CriticalFK.P2185
