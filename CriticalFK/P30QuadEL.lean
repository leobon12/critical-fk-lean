import CriticalFK.P30Quad

/-! P30: the modulus of a Jordan quadrilateral is a function of the four points of the circle which
go to the corners; the two moduli are reciprocal. -/

noncomputable section
open Set MeasureTheory Filter Topology Complex Metric
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
namespace CriticalFK.P30
open CriticalFK.S15

/-- The four closed sides of the square, in cyclic order: right, top, left, bottom. -/
def sqS (i : Fin 4) : Set Square :=
  ![{p | (p.1 : ℝ) = 1}, {p | (p.2 : ℝ) = 1}, {p | (p.1 : ℝ) = 0}, {p | (p.2 : ℝ) = 0}] i

/-- The corners. -/
def sqP (i : Fin 4) : Square := ![(1, 1), (0, 1), (0, 0), (1, 0)] i

theorem sqS_cover {s : Square} (h : s ∉ sqO) : ∃ i, s ∈ sqS i := by
  by_contra hc
  push Not at hc
  have a0 : (s.1 : ℝ) ≠ 1 := hc 0
  have a1 : (s.2 : ℝ) ≠ 1 := hc 1
  have a2 : (s.1 : ℝ) ≠ 0 := hc 2
  have a3 : (s.2 : ℝ) ≠ 0 := hc 3
  exact h ⟨lt_of_le_of_ne s.1.2.1 a2.symm, lt_of_le_of_ne s.1.2.2 a0,
    lt_of_le_of_ne s.2.2.1 a3.symm, lt_of_le_of_ne s.2.2.2 a1⟩

theorem sqS_sub (i : Fin 4) : sqS i ⊆ sqOᶜ := by
  intro s hs h
  obtain ⟨h1, h2, h3, h4⟩ := h
  fin_cases i
  · have : (s.1 : ℝ) = 1 := hs
    linarith
  · have : (s.2 : ℝ) = 1 := hs
    linarith
  · have : (s.1 : ℝ) = 0 := hs
    linarith
  · have : (s.2 : ℝ) = 0 := hs
    linarith

theorem sqS_closed (i : Fin 4) : IsClosed (sqS i) := by
  have c1 : Continuous fun p : Square => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun p : Square => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  fin_cases i
  · exact isClosed_eq c1 continuous_const
  · exact isClosed_eq c2 continuous_const
  · exact isClosed_eq c1 continuous_const
  · exact isClosed_eq c2 continuous_const

theorem sqS_conn (i : Fin 4) : IsPreconnected (sqS i) := by
  have k1 : ∀ x : Time, IsPreconnected {p : Square | (p.1 : ℝ) = x} := fun x => by
    have : {p : Square | (p.1 : ℝ) = x} = (fun t : Time => (x, t)) '' univ := by
      ext p; constructor
      · intro h; exact ⟨p.2, mem_univ _, Prod.ext (Subtype.ext (Eq.symm h)) rfl⟩
      · rintro ⟨t, -, rfl⟩; rfl
    rw [this]; exact isPreconnected_univ.image _ (by fun_prop)
  have k2 : ∀ x : Time, IsPreconnected {p : Square | (p.2 : ℝ) = x} := fun x => by
    have : {p : Square | (p.2 : ℝ) = x} = (fun t : Time => (t, x)) '' univ := by
      ext p; constructor
      · intro h; exact ⟨p.1, mem_univ _, Prod.ext rfl (Subtype.ext (Eq.symm h))⟩
      · rintro ⟨t, -, rfl⟩; rfl
    rw [this]; exact isPreconnected_univ.image _ (by fun_prop)
  fin_cases i
  · exact k1 1
  · exact k2 1
  · exact k1 0
  · exact k2 0

theorem sqS_meet (i : Fin 4) : sqS i ∩ sqS (i + 1) = {sqP i} := by
  ext s
  have key : ∀ a b : Time, ((s.1 : ℝ) = a ∧ (s.2 : ℝ) = b) ↔ s = (a, b) := fun a b =>
    ⟨fun h => Prod.ext (Subtype.ext h.1) (Subtype.ext h.2), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  fin_cases i
  · exact key 1 1
  · exact and_comm.trans (key 0 1)
  · exact key 0 0
  · exact and_comm.trans (key 1 0)

theorem sqS_opp (i : Fin 4) : sqS i ∩ sqS (i + 2) = ∅ := by
  ext s
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  fin_cases i <;> intro h h'
  · exact one_ne_zero ((Eq.symm h).trans h' : (1 : ℝ) = 0)
  · exact one_ne_zero ((Eq.symm h).trans h' : (1 : ℝ) = 0)
  · exact zero_ne_one ((Eq.symm h).trans h' : (0 : ℝ) = 1)
  · exact zero_ne_one ((Eq.symm h).trans h' : (0 : ℝ) = 1)

variable {q : Quadrilateral ℂ} {w : ℂ} {Φ : ℂ → ℂ}

/-- The points of the circle which go to the corners. -/
def corners (q : Quadrilateral ℂ) (Φ : ℂ → ℂ) (i : Fin 4) : ℂ :=
  Function.invFunOn Φ (closedBall 0 1) (q.map (sqP i))

namespace Unif

theorem closed (h : Unif q w Φ) : Φ '' closedBall 0 1 = range q.map := by
  rw [← ball_union_sphere, image_union, h.ball, h.sph, ← closure_domain,
    closure_eq_self_union_frontier]

theorem image_side (h : Unif q w Φ) (i : Fin 4) :
    Φ '' (Function.invFunOn Φ (closedBall 0 1) '' (q.map '' sqS i)) = q.map '' sqS i := by
  rw [image_image]
  have : ∀ y ∈ q.map '' sqS i, Φ (Function.invFunOn Φ (closedBall 0 1) y) = y := by
    rintro _ ⟨s, -, rfl⟩
    exact Function.invFunOn_eq (by
      have : q.map s ∈ Φ '' closedBall 0 1 := by rw [h.closed]; exact mem_range_self s
      exact this)
  rw [image_congr this, image_id']

theorem sides (h : Unif q w Φ) (hq : q.Jordan) :
    Sides (fun i => Function.invFunOn Φ (closedBall 0 1) '' (q.map '' sqS i)) (corners q Φ) := by
  have hg := continuousOn_inv_compact (isCompact_closedBall (0 : ℂ) 1) h.cont h.inj
  rw [h.closed] at hg
  set g := Function.invFunOn Φ (closedBall 0 1) with hgdef
  have hgi : InjOn g (range q.map) := by
    rw [← h.closed]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hgdef, h.inj.leftInvOn_invFunOn ha, h.inj.leftInvOn_invFunOn hb] at e; rw [e]
  have hsub : ∀ i, q.map '' sqS i ⊆ range q.map := fun i => image_subset_range _ _
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun z hz => ?_, fun i => ?_, fun i => ?_⟩
  · exact (((sqS_closed i).isCompact.image q.map.continuous).image_of_continuousOn
      (hg.mono (hsub i))).isClosed
  · exact ((sqS_conn i).image _ q.map.continuous.continuousOn).image _ (hg.mono (hsub i))
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have h1 : q.map s ∈ Φ '' sphere 0 1 := by
      rw [h.sph, frontier_domain hq]; exact mem_image_of_mem _ (sqS_sub i hs)
    obtain ⟨z, hz, e⟩ := h1
    rw [← e, hgdef, h.inj.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
    simpa using hz
  · have hz' : z ∈ sphere (0 : ℂ) 1 := by simpa using hz
    have h1 : Φ z ∈ q.map '' sqOᶜ := by
      rw [← frontier_domain hq, ← h.sph]; exact mem_image_of_mem _ hz'
    obtain ⟨s, hs, e⟩ := h1
    obtain ⟨i, hi⟩ := sqS_cover hs
    refine ⟨i, Φ z, ⟨s, hi, e⟩, ?_⟩
    rw [hgdef, h.inj.leftInvOn_invFunOn (sphere_subset_closedBall hz')]
  · rw [← hgi.image_inter (hsub _) (hsub _), ← image_inter hq, sqS_meet, image_singleton,
      image_singleton]; rfl
  · rw [← hgi.image_inter (hsub _) (hsub _), ← image_inter hq, sqS_opp, image_empty, image_empty]

/-- **The modulus of a quadrilateral.** -/
theorem extremalLength (h : Unif q w Φ) (hq : q.Jordan) :
    0 < modulus (corners q Φ) ∧
    S15.extremalLength volume (q.crossings true) = ENNReal.ofReal (modulus (corners q Φ)) ∧
    S15.extremalLength volume (q.crossings false) = ENNReal.ofReal (modulus (corners q Φ))⁻¹ := by
  have hS := h.sides hq
  obtain ⟨h1, h2, h3⟩ := extremalLength_sides hS
  have key : ∀ i j, S15.extremalLength volume
      (crossingFamily q.domain (q.map '' sqS i) (q.map '' sqS j)) = S15.extremalLength volume
      (crossingFamily (Metric.ball 0 1) (Function.invFunOn Φ (closedBall 0 1) '' (q.map '' sqS i))
        (Function.invFunOn Φ (closedBall 0 1) '' (q.map '' sqS j))) := fun i j => by
    rw [← extremalLength_image h.cont h.diff h.inj (hS.sub i) (hS.sub j), h.ball,
      h.image_side i, h.image_side j]
  have s0 : q.side true true = q.map '' sqS 0 := by simp [Quadrilateral.side, sqS]
  have s1 : q.side false true = q.map '' sqS 1 := by simp [Quadrilateral.side, sqS]
  have s2 : q.side true false = q.map '' sqS 2 := by simp [Quadrilateral.side, sqS]
  have s3 : q.side false false = q.map '' sqS 3 := by simp [Quadrilateral.side, sqS]
  refine ⟨h1, ?_, ?_⟩
  · rw [Quadrilateral.crossings, s0, s2, key 2 0, h2]
  · rw [Quadrilateral.crossings, s1, s3, key 3 1, h3]

end Unif

/-- The two moduli of a quadrilateral are finite, positive and reciprocal. -/
theorem reciprocity_quad (q : Quadrilateral ℂ) (hq : q.Jordan) :
    (∀ b, 0 < extremalLength volume (q.crossings b) ∧
      extremalLength volume (q.crossings b) < ∞) ∧
    extremalLength volume (q.crossings true) * extremalLength volume (q.crossings false) = 1 := by
  obtain ⟨w, hw⟩ := (isConnected_domain q).nonempty
  obtain ⟨Φ, hΦ⟩ := exists_unif hq hw
  obtain ⟨h1, h2, h3⟩ := hΦ.extremalLength hq
  refine ⟨fun b => ?_, ?_⟩
  · cases b
    · rw [h3]; exact ⟨ENNReal.ofReal_pos.2 (inv_pos.2 h1), ENNReal.ofReal_lt_top⟩
    · rw [h2]; exact ⟨ENNReal.ofReal_pos.2 h1, ENNReal.ofReal_lt_top⟩
  · rw [h2, h3, ← ENNReal.ofReal_mul h1.le, mul_inv_cancel₀ h1.ne', ENNReal.ofReal_one]

end CriticalFK.P30
