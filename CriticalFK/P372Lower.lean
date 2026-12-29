import CriticalFK.P372Prob
import CriticalFK.P372Walks

/-! P372. The lower retests: traversals of a compact band, and the marked subarc of a winding
circuit between two opposite points (never the coincident ends of the circuit). -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W}

/-- The closed envelope of the band. -/
def envelope (O : Window) (g : S15.ShellGeometry) (s : S15.Shell) : Set O :=
  Subtype.val ⁻¹' {w | (g.inner - g.clearance) * s.radius ≤ dist w s.center ∧
    dist w s.center ≤ (g.outer + g.clearance) * s.radius}

theorem isCompact_envelope {g : S15.ShellGeometry} {s : S15.Shell} (h : OrdinaryBand O g s) :
    IsCompact (envelope O g s) := by
  obtain ⟨hv, hr, he, hO⟩ := h
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 ?_
  · rw [Subtype.range_coe_subtype]
    refine fun w hw => hO (Metric.mem_closedBall.2 (hw.2.trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith [hv.1]) hr.le
  · refine (isCompact_closedBall s.center ((g.outer + g.clearance) * s.radius)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const))
      fun w hw => Metric.mem_closedBall.2 hw.2

/-- Pairs of ends of a traversal. -/
def crossPairs (O : Window) (g : S15.ShellGeometry) (s : S15.Shell) : Set (O × O) :=
  (envelope O g s ×ˢ envelope O g s) ∩ {p | dist p.1.1 s.center ≤ g.inner * s.radius ∧
    g.outer * s.radius ≤ dist p.2.1 s.center}

/-- Pairs at a fixed positive distance. -/
def farPairs (O : Window) (g : S15.ShellGeometry) (s : S15.Shell) : Set (O × O) :=
  (envelope O g s ×ˢ envelope O g s) ∩ {p | g.inner * s.radius ≤ dist p.1.1 p.2.1}

theorem isCompact_crossPairs {g : S15.ShellGeometry} {s : S15.Shell} (h : OrdinaryBand O g s) :
    IsCompact (crossPairs O g s) :=
  ((isCompact_envelope h).prod (isCompact_envelope h)).inter_right
    ((isClosed_le ((continuous_subtype_val.comp continuous_fst).dist continuous_const)
      continuous_const).inter (isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_snd).dist continuous_const)))

theorem isCompact_farPairs {g : S15.ShellGeometry} {s : S15.Shell} (h : OrdinaryBand O g s) :
    IsCompact (farPairs O g s) :=
  ((isCompact_envelope h).prod (isCompact_envelope h)).inter_right
    (isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd)))

theorem band_pos {g : S15.ShellGeometry} {s : S15.Shell} (h : OrdinaryBand O g s) :
    0 < g.inner * s.radius ∧ g.inner * s.radius < g.outer * s.radius :=
  ⟨mul_pos (h.1.1.trans h.1.2.1) h.2.1, mul_lt_mul_of_pos_right h.1.2.2.1 h.2.1⟩

theorem crossPairs_ne {g : S15.ShellGeometry} {s : S15.Shell} (h : OrdinaryBand O g s) :
    ∀ p ∈ crossPairs O g s, p.1 ≠ p.2 := fun p hp he => by
  have h1 := hp.2.1
  have h2 := hp.2.2
  rw [he] at h1
  linarith [(band_pos h).2]

theorem farPairs_ne {g : S15.ShellGeometry} {s : S15.Shell} (h : OrdinaryBand O g s) :
    ∀ p ∈ farPairs O g s, p.1 ≠ p.2 := fun p hp he => by
  have h1 : g.inner * s.radius ≤ dist p.1.1 p.2.1 := hp.2
  rw [he, dist_self] at h1
  linarith [(band_pos h).1]

theorem traversal_witness (hpos : E.PositiveUnits) {ω : Ω} {j : ℕ} {g : S15.ShellGeometry}
    {s : S15.Shell} {t : ℝ≥0∞} (h : normalizedTraversal E g s j ω < t) :
    ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ envelope O g s ∧
      (E.draw ω j w 0, E.draw ω j w 1) ∈ crossPairs O g s ∧ E.cost ω j w ≤ t := by
  obtain ⟨w, hw, hT, hc⟩ := exists_witness hpos (P := Traverses g s) h
  refine ⟨w, hw, ?_, ⟨⟨hT.2.2 0, hT.2.2 1⟩, hT.1, hT.2.1⟩, hc.le⟩
  rintro _ ⟨u, rfl⟩
  exact hT.2.2 u

/-- Every drawn point is within the mesh of a vertex. -/
theorem near_vertex (hE : OrderedWalkLaws E) {ω : Ω} {j : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hmesh : EdgeMeshAt E ω j m) {w : W j} (hw : E.available ω j w) (u : unitInterval) :
    ∃ a ≤ E.edges ω j w, dist (E.vertex ω j w a) (E.draw ω j w u) ≤ m := by
  rcases Nat.eq_zero_or_pos (E.edges ω j w) with h0 | hp
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [(hE.1 ω j w hw).1, (hE.2 ω j w hw).1 h0 u, dist_self]
    exact hm
  · obtain ⟨a, ha, v, hv⟩ := (mem_range_iff_edge hE hw hp _).1 ⟨u, rfl⟩
    refine ⟨a, ha.le, ?_⟩
    rw [← ((hE.1 ω j w hw).2.2.1 a (a + 1) (Nat.le_succ a) ha).2.2.1, ← hv]
    exact hmesh w hw a ha 0 v

/-- A separating circuit meets both horizontal half-lines from the centre. -/
theorem winds_far {g : S15.ShellGeometry} {s : S15.Shell} {γ : C(unitInterval, O)}
    (h : Winds g s γ) : ∃ u v, 2 * (g.inner * s.radius) ≤ dist (γ u).1 (γ v).1 := by
  obtain ⟨-, hr, hrR, hin, hsep⟩ := h
  have ray : ∀ e : ℝ, |e| = 1 → ∃ v : unitInterval, ∃ x : ℝ, g.inner * s.radius ≤ x ∧
      (γ v).1 = s.center + (e * x : ℝ) := by
    intro e he
    let R := g.outer * s.radius
    have hR : 0 < R := hr.trans hrR
    let p : C(unitInterval, ℂ) := ⟨fun q => s.center + (e * (q.1 * (R + 1)) : ℝ), by fun_prop⟩
    have hd : ∀ q, dist (p q) s.center = q.1 * (R + 1) := fun q => by
      simp only [p, ContinuousMap.coe_mk, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, he, one_mul]
      rw [abs_of_nonneg q.2.1, abs_of_pos (by linarith)]
    obtain ⟨q, v, hq⟩ := hsep p (by rw [hd]; simpa using hr)
      (by rw [hd]; simp [R])
    refine ⟨v, q.1 * (R + 1), ?_, hq.symm⟩
    rw [← hd q, hq]
    exact (hin v).1.le
  obtain ⟨u, x, hx, hu⟩ := ray 1 (by simp)
  obtain ⟨v, y, hy, hv⟩ := ray (-1) (by simp)
  refine ⟨u, v, ?_⟩
  rw [hu, hv, dist_eq_norm, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  linarith

theorem winding_witness (hpos : E.PositiveUnits) (hE : OrderedWalkLaws E) {ω : Ω} {j : ℕ}
    {g : S15.ShellGeometry} {s : S15.Shell} (hb : OrdinaryBand O g s)
    (hmesh : EdgeMeshAt E ω j (g.inner * s.radius / 2)) {t : ℝ≥0∞}
    (h : normalizedWinding E g s j ω < t) :
    ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ envelope O g s ∧
      (E.draw ω j w 0, E.draw ω j w 1) ∈ farPairs O g s ∧ E.cost ω j w ≤ t := by
  obtain ⟨w, hw, hW, hc⟩ := exists_witness hpos (P := Winds g s) h
  have hρ := (band_pos hb).1
  have hcl : 0 ≤ g.clearance * s.radius := (mul_pos hb.1.1 hb.2.1).le
  have hen : range (E.draw ω j w) ⊆ envelope O g s := by
    rintro _ ⟨u, rfl⟩
    have := hW.2.2.2.1 u
    exact ⟨by rw [sub_mul]; linarith, by rw [add_mul]; linarith⟩
  obtain ⟨u, v, huv⟩ := winds_far hW
  obtain ⟨a, ha, hau⟩ := near_vertex hE (by linarith) hmesh hw u
  obtain ⟨b, hb', hbv⟩ := near_vertex hE (by linarith) hmesh hw v
  have hfar : g.inner * s.radius ≤ dist (E.vertex ω j w a).1 (E.vertex ω j w b).1 := by
    have h1 := dist_triangle4 (E.draw ω j w u).1 (E.vertex ω j w a).1 (E.vertex ω j w b).1
      (E.draw ω j w v).1
    rw [dist_comm (E.draw ω j w u).1 (E.vertex ω j w a).1] at h1
    have h2 : dist (E.vertex ω j w a).1 (E.draw ω j w u).1 ≤ g.inner * s.radius / 2 := hau
    have h3 : dist (E.vertex ω j w b).1 (E.draw ω j w v).1 ≤ g.inner * s.radius / 2 := hbv
    linarith
  have key : ∀ a b, a ≤ b → b ≤ E.edges ω j w →
      g.inner * s.radius ≤ dist (E.vertex ω j w a).1 (E.vertex ω j w b).1 →
      ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ envelope O g s ∧
        (E.draw ω j w 0, E.draw ω j w 1) ∈ farPairs O g s ∧ E.cost ω j w ≤ t := by
    intro a b hab hbn hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hE.1 ω j w hw).2.2.1 a b hab hbn
    refine ⟨_, h1, h5.trans hen, ⟨⟨hen (h5 ⟨0, rfl⟩), hen (h5 ⟨1, rfl⟩)⟩, ?_⟩, ?_⟩
    · change _ ≤ dist (E.draw ω j _ 0).1 (E.draw ω j _ 1).1
      rwa [h3, h4]
    · refine le_trans ?_ hc.le
      rw [cost_eq hpos, cost_eq hpos, h2]
      exact ENNReal.div_le_div_right (Nat.cast_le.2 ((Nat.sub_le _ _).trans hbn)) _
  rcases le_total a b with hab | hab
  · exact key a b hab hb' hfar
  · exact key b a hab ha (by rwa [dist_comm])

/-- All finite lower factors: bounded budgets over a compact set of separated pairs stop. -/
theorem eventually_none {ω : Ω} {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d)
    (hL : ∀ n : ℕ, LowerAt E d n ω) {K : Set O} (hK : IsCompact K) {P : Set (O × O)}
    (hP : IsCompact P) (hne : ∀ p ∈ P, p.1 ≠ p.2) (t : ℝ≥0) :
    ∀ᶠ j in atTop, ¬ ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ K ∧
      (E.draw ω j w 0, E.draw ω j w 1) ∈ P ∧ E.cost ω j w ≤ t := by
  by_contra hc
  obtain ⟨m, hm⟩ := exists_advance hd hP hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) * ((m : ℝ) + 1))
  obtain ⟨p, hp, h⟩ := limit_pair (hL n) hK hP hc
  have h1 : ENNReal.ofReal ((n : ℝ) * (1 / ((m : ℝ) + 1))) ≤ ENNReal.ofReal t := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    refine le_trans (mul_le_mul_right (hm p hp) _) ?_
    simpa using h
  rw [ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg t)] at h1
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mul_one_div, div_le_iff₀ hm0] at h1
  linarith

end CriticalFK.P372
