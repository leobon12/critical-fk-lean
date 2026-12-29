import CriticalFK.P2271Place

/-! P2271, part 10: places of different depths of the new side of a passage are different (`Pass.apart`), and so the new side is simple (`Pass.simple`). Two points of the trunk: it has no double point. Two points of rings: loops which meet are equal, and one loop is run once.
A point of the trunk on a ring: `meet`; then the level of the trunk point is also a level of the ring, and one depth has one place. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open I01 P2067 P1548
open P598 (kid perimOf sideOf lifeOf nodeAt BornAt)
open P2036 (nd)
open P2178 (trace SlotAt)
open P2153 (Block)
open P2252 (Near Filled)
open P2185 (pt)
open P2082 (loop)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {D : K13.Data} {V : S12.Address → K13.Visit} {q : BoundaryPort} {a : S12.Address} {k : Fin 2} {s t : ℝ≥0} {h : ℕ → ℕ} {E L c : ℝ}

/-- On one ring the levels are read once. -/
theorem Scene.level {ω : Ω} (C : Scene y ω D V) {i : ℕ} {σ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k σ) (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = true) {l l' : ℝ}
    (h1 : Function.leftLim (sideOf (nd (surfaceInput y ω) a) k) σ ≤ l) (h2 : l < l') (h3 : l' < sideOf (nd (surfaceInput y ω) a) k σ) :
    ringPath (surfaceInput y ω) D V (kid a i) ((sideOf (nd (surfaceInput y ω) a) k σ - l) / perimOf (nd (surfaceInput y ω) (kid a i))) ≠
      ringPath (surfaceInput y ω) D V (kid a i) ((sideOf (nd (surfaceInput y ω) a) k σ - l') / perimOf (nd (surfaceInput y ω) (kid a i))) := by
  obtain ⟨j1, j2, j3⟩ := C.jump hb hs
  intro e
  have e1 := P2082.ring_once C.good (C.positive hs) _ (show (sideOf (nd (surfaceInput y ω) a) k σ - l') / perimOf (nd (surfaceInput y ω) (kid a i)) ∈ Ioo (0 : ℝ) 1 from
    ⟨div_pos (by linarith) j2, (div_lt_one j2).2 (by linarith)⟩) _ (show (sideOf (nd (surfaceInput y ω) a) k σ - l) / perimOf (nd (surfaceInput y ω) (kid a i)) ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg (by linarith) j2.le, (div_le_one j2).2 (by linarith)⟩) e.symm
  have := (div_left_inj' j2.ne').1 e1
  linarith

variable (C : Scene y b.ω D V) (P : Pass y b q a k s t h E L)
include C P

/-- A trunk point of the level l on a ring which was exposed before: then the level is a level of this ring. -/
theorem Pass.cross {l : ℝ} (h0 : 0 < c) (h1 : c < L) {ρ : ℝ≥0} (hρ : ρ < t) (val : sideOf (nd (surfaceInput y b.ω) a) k ρ = E - c) (up : ∀ u, ρ < u → u < t → E - c < sideOf (nd (surfaceInput y b.ω) a) k u)
    {i : ℕ} {σ : ℝ≥0} (hb : BornAt (surfaceInput y b.ω) a i k σ) (hs : (nd (surfaceInput y b.ω) (kid a i)).2.1 = true) (hσ : σ < t)
    (low : Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) σ ≤ l) (hl : l < E - c)
    (he : pt D V a ρ = ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - l) / perimOf (nd (surfaceInput y b.ω) (kid a i)))) : False := by
  have lf : ∀ {u : ℝ≥0}, u < t → (u : ℝ≥0∞) < lifeOf (nd (surfaceInput y b.ω) a) := fun hu => lt_trans (by exact_mod_cast hu) P.life
  obtain ⟨j1, j2, j3⟩ := C.jump hb hs
  have jσ : Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) σ ≠ sideOf (nd (surfaceInput y b.ω) a) k σ := by rw [j1]; linarith
  rcases meet C.good C.sharp hb hs (lf hρ) (by rw [he]; exact P2082.ring_mem C.good (C.positive hs) _) with e | ⟨σρ, g, g1, g2, g3⟩
  · subst e
    exact C.fwd a k (lf hσ) jσ ⟨t, hσ, fun u hu => by rw [val]; exact (up u hu.1 hu.2).le⟩
  · -- the level g is the value at ρ
    have hg : g = E - c := by
      rcases g2 with e | e
      · rw [← e, val]
      · by_cases hj : Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) ρ = sideOf (nd (surfaceInput y b.ω) a) k ρ
        · rw [← e, hj, val]
        · exact absurd ⟨σ, σρ, fun u hu => by rw [e]; exact g3 u hu.1.le hu.2⟩ (C.back a k (lf hρ) hj)
    subst hg
    have all : ∀ u, σ ≤ u → u < t → E - c ≤ sideOf (nd (surfaceInput y b.ω) a) k u := fun u u1 u2 => by
      rcases lt_trichotomy u ρ with e | e | e
      · exact g3 u u1 e
      · rw [e, val]
      · exact (up u e u2).le
    have top : E - c < sideOf (nd (surfaceInput y b.ω) a) k σ := lt_of_le_of_ne (all σ le_rfl hσ) fun e =>
      C.fwd a k (lf hσ) jσ ⟨t, hσ, fun u hu => by rw [← e]; exact all u hu.1.le hu.2⟩
    -- the same depth on the ring
    have N : Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c (ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - c)) / perimOf (nd (surfaceInput y b.ω) (kid a i)))) := by
      refine near_lim C.scale (P.even C) (u := c / 2) (w := (c + L) / 2) (by linarith) (by linarith) (by linarith) (P.filled C (by linarith) (by linarith)) fun ε hε => ?_
      have hc : Continuous fun x : ℝ => ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - x)) / perimOf (nd (surfaceInput y b.ω) (kid a i))) := (C.cont hs).comp (by fun_prop)
      have e1 := (Metric.tendsto_nhds.1 (hc.tendsto c) ε hε).filter_mono (nhdsWithin_le_nhds (s := Ioi c))
      obtain ⟨c', k1, k2, k3⟩ := (e1.and (Ioo_mem_nhdsGT (show c < min (min L (c + ε)) (E - Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) σ) from lt_min (lt_min h1 (by linarith)) (by linarith)))).exists
      obtain ⟨k3, k4⟩ := lt_min_iff.1 k3
      obtain ⟨k3, k5⟩ := lt_min_iff.1 k3
      exact ⟨c', _, by rw [abs_lt]; constructor <;> linarith, P.ring_strict C (h0.trans k2) k3 hb hs hσ (by linarith) fun u u1 u2 => by linarith [all u u1 u2], k1⟩
    have e2 := near_one C.scale (u := c / 2) (w := (c + L) / 2) (by linarith) (by linarith) (by linarith) (P.filled C (by linarith) (by linarith)) (P.tip C h0 h1 hρ val up) N
    exact C.level hb hs low hl top (he.symm.trans e2)

/-- **Different depths have different places.** -/
theorem Pass.apart {c' : ℝ} (h0 : 0 < c) (h1 : c < c') (h2 : c' < L) {z : ST1.Sphere} (H : Kind (surfaceInput y b.ω) D V a k t E c z) (H' : Kind (surfaceInput y b.ω) D V a k t E c' z) : False := by
  have lf : ∀ {u : ℝ≥0}, u < t → (u : ℝ≥0∞) < lifeOf (nd (surfaceInput y b.ω) a) := fun hu => lt_trans (by exact_mod_cast hu) P.life
  cases H with
  | ring i σ hb hs hσ low up hz =>
    cases H' with
    | ring i' σ' hb' hs' hσ' low' up' hz' =>
      have e : kid a i = kid a i' := P2148.touch_one C.good (C.positive hs) (C.positive hs') (y := z) (hz ▸ P2082.ring_mem C.good (C.positive hs) _) (hz' ▸ P2082.ring_mem C.good (C.positive hs') _)
        (by simp [(P2248.kid_ne a i).1, (P2248.kid_ne a i').1])
      obtain ⟨-, rfl⟩ := P2252.kid_inj e
      obtain rfl := P2219.born_eq C.ready hb hb'
      exact C.level hb hs low' (by linarith) (up σ le_rfl hσ) (hz'.symm.trans hz)
    | tip ρ hρ val up' hz' =>
      have lρ := lf hρ
      rcases meet C.good C.sharp hb hs lρ (by rw [← hz', hz]; exact P2082.ring_mem C.good (C.positive hs) _) with e | ⟨σρ, -⟩
      · have := up ρ e.ge hρ
        linarith
      · have := up ρ σρ.le hρ
        linarith
  | tip ρ hρ val up hz =>
    cases H' with
    | ring i' σ' hb' hs' hσ' low' up' hz' => exact P.cross C h0 (h1.trans h2) hρ val up hb' hs' hσ' low' (by linarith) (hz.symm.trans hz')
    | tip ρ' hρ' val' up' hz' =>
      obtain rfl := C.once (lf hρ) (lf hρ') (hz.symm.trans hz')
      linarith

/-- **The new side of a passage is simple.** -/
theorem Pass.simple : ∃ f : ℝ → ST1.Sphere, (∀ c, 0 < c → c < L → Near y b.ω (fun j n ℓ => (ℓ,n) ∈ b.face y q j) c (f c)) ∧ ∀ c c', 0 < c → c < c' → c' < L → f c ≠ f c' := by
  have hp : ∀ c : ℝ, ∃ z, 0 < c → c < L → Kind (surfaceInput y b.ω) D V a k t E c z ∧ Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c z := fun c => by
    by_cases hc : 0 < c ∧ c < L
    · obtain ⟨z, hz⟩ := P.place C hc.1 hc.2; exact ⟨z, fun _ _ => hz⟩
    · exact ⟨pt D V a 0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose f hf using hp
  refine ⟨f, fun c h1 h2 => P.out C h2 (hf c h1 h2).2, fun c c' h1 h2 h3 e => ?_⟩
  exact P.apart C h1 h2 h3 (hf c h1 (h2.trans h3)).1 (e ▸ (hf c' (h1.trans h2) h3).1)

end CriticalFK.P2271
