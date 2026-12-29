import CriticalFK.P2123Birth
import CriticalFK.P2123Code

/-! P2123, first half: the state at the birth of the child of a designated jump converges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2123
open I01 S08 F14 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

theorem detached_kind {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) :
    ((∃ σ l, e.step = .face σ l) → detachedCaller x d e = freshCaller x e.child true) ∧
    ((∃ σ j, e.step = .bridge σ j) → detachedCaller x d e = freshCaller x e.child false ∨
      d.eligible.filter (· ∈ e.child.boundary) ≠ [] ∧ detachedCaller x d e = heir d e.child) := by
  unfold detachedCaller
  constructor
  · rintro ⟨σ, l, hs⟩; rw [hs]
  · rintro ⟨σ, j, hs⟩; rw [hs]
    dsimp only
    split_ifs with h
    · exact .inl rfl
    · exact .inr ⟨h, rfl⟩

/-- The two readers at a designated bridge. -/
theorem bridge_point {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {t a ε} (hr : requestAt c t = some (.bridge a ε))
    {v d} (hv : beforePoint c t x P m = some v) (hd : childCaller c t x P m = some d) : ∃ p z e σ j,
      (finiteMosaicPieces x P c.key.requests m)[t]? = some p ∧ p.events.head? = some e ∧ e.step = .bridge σ j ∧ IsPeelEvent x.2.1 z e ∧
      v = (v.1, pointed z) ∧ d = detachedCaller x.2.1 v.1 e := by
  obtain ⟨p, z, e, σ, j, h1, h2, h3, -, h5, h6, h7, -⟩ := bridge_data hx hr
  refine ⟨p, z, e, σ, j, h1, by rw [h5]; rfl, h7, h6, ?_⟩
  obtain ⟨p', e1, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain rfl : p = p' := Option.some.inj (h1.symm.trans e1)
  obtain ⟨d₀, e2, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨z', e3, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain rfl : z = z' := Option.some.inj (h3.symm.trans e3)
  obtain ⟨p', e1, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl : p = p' := Option.some.inj (h1.symm.trans e1)
  obtain ⟨d₁, e4, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl : d₀ = d₁ := Option.some.inj (e2.symm.trans e4)
  rw [h5] at hd
  cases Option.some.inj hv
  exact ⟨rfl, (Option.some.inj hd).symm⟩

/-- **The birth at a designated jump.** -/
theorem born_converges (h : IsBlockExtraction p F L) (hc : c.Separable) (hP : Picks p c bound s) {x₀ P₀ m₀} (N : P1684.Nice c x₀ P₀ m₀) (hD : Distinct m₀)
    (hm₀ : MarksSeparate (P865.reqs c) m₀) {t b} (hb : BornAt p c bound s t b) (hg : PointConverges p c bound s (beforePoint c t)) :
    PointConverges p c bound s (birthPoint b) := by
  obtain ⟨r, hr0, hsize⟩ := size_limit h hc hP N hD hm₀ hb
  obtain ⟨⟨q, hq, hj⟩, hbc, hborn⟩ := hb
  have sreal := surely_near (bound := bound) (s := s) h hc univ_mem 0
  obtain ⟨j₀, z₀, -, ⟨d₀, a1, a2⟩, a3, -⟩ := hP.some (hborn.and sreal)
  have hall := (hborn.and sreal).mono (B := fun j z => 0 < p.scale j ∧ c.Realized (p.finite j z.1) (p.scale j) z.2 ∧
      ∃ d, childCaller c t (p.finite j z.1) (p.scale j) z.2 = some d ∧ mosaicCaller (p.finite j z.1) b = some d ∧ d.fresh = d₀.fresh)
    fun j z ⟨⟨d, b1, b2⟩, b3, _, _, b4⟩ => ⟨b4, b3, d, b1, b2, fresh_code N hbc b3 a3 b2 a2⟩
  -- the kind of the child
  by_cases hf : d₀.fresh = true
  · refine fresh_converges h hc hP hbc hr0 (pos := P865.isRing q) fun ε hε => (hall.and (hsize ε hε)).mono fun j z hz => ?_
    obtain ⟨⟨_, z2, d, z3, z4, z5⟩, z6⟩ := hz
    obtain ⟨e, z', d', y1, -, -, -, -, -, y2, y3⟩ := jump_all z2 hq hj
    have hd : d = detachedCaller (p.finite j z.1).2.1 d' e := Option.some.inj (z3.symm.trans y1)
    have hk : d = freshCaller (p.finite j z.1).2.1 e.child (P865.isRing q) := by
      obtain ⟨k1, k2⟩ := detached_kind (p.finite j z.1).2.1 d' e
      cases hring : P865.isRing q with
      | true => exact hd.trans (k1 (y3 hring))
      | false =>
        rcases k2 (y2 hring) with k | ⟨-, k⟩
        · exact hd.trans k
        · rw [hf, hd, k] at z5; cases z5
    refine ⟨e.child, by rw [z4, hk], ?_⟩
    have := z6 d z3
    rw [hk] at this
    exact this
  · have hf : d₀.fresh = false := by simpa using hf
    obtain ⟨g, hS, hga, hnear⟩ := hg
    have hring : P865.isRing q = false := by
      by_contra hring
      obtain ⟨e, z', d', y1, -, -, -, -, -, y2, y3⟩ := jump_all a3 hq hj
      have hd : d₀ = _ := Option.some.inj (a1.symm.trans y1)
      rw [hd, (detached_kind _ d' e).1 (y3 (by simpa using hring))] at hf
      cases hf
    obtain ⟨a, κ, rfl⟩ : ∃ a κ, q = .bridge a κ := by
      cases q <;> simp_all [P865.isRing, MosaicRequest.isJump]
    obtain ⟨p₀, -, e₀, σ, i₀, s1, -, -, -, s2, -, s3, -⟩ := bridge_data a3 hq
    refine kid_converges h hc hP hga hS hr0 (σ := σ) fun ε hε => ?_
    obtain ⟨δ, hδ, hkid⟩ := kid_near hga.1 hS hr0 σ hε
    refine (((hall.and (hsize δ hδ)).and (hnear δ hδ)).and (surely_near h hc univ_mem (1 / δ))).mono fun j z hz => ?_
    obtain ⟨⟨⟨⟨z1, z2, d, z3, z4, z5⟩, z6⟩, v, z7, z8⟩, -, -, -, z9⟩ := hz
    obtain ⟨p', z', e, σ', i, y1, y2, y3, y4, y5, y6⟩ := bridge_point z2 hq z7 z3
    obtain rfl : σ' = σ := side_eq z2 a3 hq y1 s1 y2 (by rw [s2]; rfl) y3 s3
    rcases (detached_kind (p.finite j z.1).2.1 v.1 e).2 ⟨_, _, y3⟩ with k | ⟨k1, k2⟩
    · rw [hf, y6, k] at z5; cases z5
    have hdk := y6.trans k2
    rw [y5] at z8
    have hi : e.child.boundary.length = i := (kid_part y4 y3).len
    have hsz := z6 d z3
    rw [hdk] at hsz
    change |(e.child.filling.1 : ℝ) / _ - _| < _ at hsz
    rw [← P656.boundary_length, hi] at hsz
    obtain ⟨o1, o2, o3, o4, o5⟩ := hkid (p.finite j z.1) (p.scale j) z1 (by rwa [div_lt_comm₀ z1 hδ]) v.1 z' e i y4 y3 k1 hsz z8
    exact ⟨heir v.1 e.child, by rw [z4, hdk], rfl, rfl, o1, o2, o3, o4, o5⟩

end CriticalFK.P2123
#print axioms CriticalFK.P2123.born_converges
