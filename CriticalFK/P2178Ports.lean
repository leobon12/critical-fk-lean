import CriticalFK.P2178Sample
import CriticalFK.P2178Twin
import CriticalFK.P2177

/-! P2178: from the names to the rims of two partner pieces. `Sweeps`, `Lasts`, `Arcs` say what the interfaces of ONE block are (sides of callers, arcs of rings); `rims_of`: with them and two `Sound` samples the interfaces of partner pieces
have the same length and the same limits. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2178
open I01 P1548 P2153
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt SamePassage SameEnd)
open P1823 (Stop)
open P2148 (Link tt Fine)

section Blocks
variable {Ω : Type} [MeasurableSpace Ω]

/-- The interfaces on one side of the piece have no length. -/
def Quiet (y : RawSurfaceData Ω) (b : Block Ω) (i : ℕ) (o : Bool) : Prop := ∀ k < 2, b.Reach y (i,o,k) 0

/-- A passage consumes the upper part of both sides at its begin and creates the upper part of both sides at its end. -/
def Sweeps (y : RawSurfaceData Ω) (b : Block Ω) : Prop :=
  ∀ p i a e f, b.Spot p i (.sweep a e f) → ∀ s t nd, e.At b.r.1.1 a s → f.At b.r.1.1 a t → nodeAt b.r.1.1 a = some nd → s < t → (t : ℝ≥0∞) < lifeOf nd →
    ∃ F H : ℕ → ℕ, Stop y.primary b.ω a nd 1 F s ∧ Stop y.primary b.ω a nd 0 H t ∧ ∀ k : Fin 2, ∃ E L L', Spent nd k s t E L L' ∧ L ≤ sideOf nd k s ∧
      Shown y (b.face y (i,false,(k : ℕ))) (fun j => SlotAt y b.ω j a (F j) k) L ∧ Shown y (b.face y (i,true,(k : ℕ))) (fun j => SlotAt y b.ω j a (H j) k) L'

/-- A terminal consumes both sides, or the whole rim if nothing of a fresh disk was explored; the other pieces consume nothing, and a jump creates nothing. -/
def Lasts (y : RawSurfaceData Ω) (b : Block Ω) : Prop :=
  ∀ p i P, b.Spot p i P → match P with
    | .sweep _ _ _ => True
    | .rest a e => Quiet y b i true ∧ ∀ s nd, e.At b.r.1.1 a s → nodeAt b.r.1.1 a = some nd → (s : ℝ≥0∞) < lifeOf nd → 0 < perimOf nd →
        (s = 0 → sourceOf nd ≠ 0 → Shown y (b.face y (i,false,0)) (fun j => RimAt y b.ω j a) (perimOf nd) ∧ b.Reach y (i,false,1) 0) ∧
        (¬ (s = 0 ∧ sourceOf nd ≠ 0) → ∃ F : ℕ → ℕ, Stop y.primary b.ω a nd 1 F s ∧ ∀ k : Fin 2, Shown y (b.face y (i,false,(k : ℕ))) (fun j => SlotAt y b.ω j a (F j) k) (sideOf nd k s))
    | .bridge _ _ => Quiet y b i false ∧ Quiet y b i true
    | .slice _ _ _ _ | .central _ _ => Quiet y b i false

/-- Both interfaces of a slice of a ring are the arc, numbered by length; h says for which signs they run with the fractions. The central ring runs with them. -/
def Arcs (h : Bool × Bool → Bool) (y : RawSurfaceData Ω) (b : Block Ω) : Prop :=
  ∀ p i P, b.Spot p i P → ∀ c e f nd, ArcOf P c e f → nodeAt b.r.1.1 c = some nd → ∀ k < 2, b.Reach y (i,true,k) (perimOf nd * (f.pos - e.pos)) ∧
    ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < perimOf nd * (f.pos - e.pos) → b.rim y (i,true,k) φ ψ =
      if c = [] ∨ h (signOf nd) = true then arc b.r c (e.pos + φ / perimOf nd) (e.pos + ψ / perimOf nd) else arc b.r c (f.pos - ψ / perimOf nd) (f.pos - φ / perimOf nd)

end Blocks

/-! ### The routes of partners -/

theorem kid_in {v : SurfaceInput} {a : S12.Address} {i : ℕ} {k : Fin 2} {s t τ : ℝ≥0} (h : BornAt v a i k τ) (h1 : s < τ) (h2 : τ < t) : core .marks v (kid a i) ⊆ P1996.span v a s t :=
  (subset_biUnion_of_mem (u := fun i => core .marks v (kid a i)) (show i ∈ {i | ∃ k τ, BornAt v a i k τ ∧ s < τ ∧ τ < t} from ⟨k, τ, h, h1, h2⟩)).trans subset_closure

theorem track_of_passage {W : Set ℂ} {v v' : SurfaceInput} {a a' : S12.Address} {s t s' : ℝ≥0} (h : SamePassage .marks W v a s t v' a' s') (hst : s < t) (hin : P1996.span v a s t ⊆ pt '' W) :
    ∃ p p', Track v a s v' a' s' (t - s) p p' ∧ ((s' + (t - s) : ℝ≥0) : ℝ≥0∞) < lifeOf p' := by
  obtain ⟨p, p', h1, h2, -, -, -, h3, -, h4, h5⟩ := h
  have e : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have lt : ∀ {u : ℝ≥0}, u < t - s → s + u < t := fun {u} hu => by rw [← e]; exact (add_lt_add_iff_left s).2 hu
  have hk : ∀ {i k} {u : ℝ≥0}, 0 < u → u < t - s → BornAt v a i k (s + u) → core .marks v (kid a i) ⊆ pt '' W := fun h0 hu hb => (kid_in hb (lt_add_of_pos_right s h0) (lt hu)).trans hin
  refine ⟨p, p', ⟨h1, h2, fun k u hu => ?_, fun i k u h0 hu hb => ?_, fun i k u h0 hu hb => ?_⟩, h3⟩
  · have := h5 k 0 u bot_le hu.le fun i r r0 r1 hb => hk r0 (r1.trans_lt hu) hb
    rw [add_zero, add_zero] at this
    exact this.symm
  · obtain ⟨i', b1, b2⟩ := (h4 u k h0 hu.le).1 i hb
    exact ⟨i', b1, like_of_child (b2.2.1 (hk h0 hu hb))⟩
  · obtain ⟨i', b1, b2⟩ := (h4 u k h0 hu.le).2 i hb
    exact ⟨i', b1, (like_of_child (b2.2.1 (hk h0 hu b1))).symm⟩

/-- What is left: the routes agree as long as they live, and so do the sides themselves. -/
theorem track_of_end {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} (h : SameEnd .marks v a s v' a' s') : ∃ p p', nodeAt v a = some p ∧ nodeAt v' a' = some p' ∧
    (∀ u : ℝ≥0, ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p ↔ ((s' + u : ℝ≥0) : ℝ≥0∞) < lifeOf p') ∧ (∀ k (u : ℝ≥0), ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p → sideOf p k (s + u) = sideOf p' k (s' + u)) ∧
    ∀ r : ℝ≥0, ((s + r : ℝ≥0) : ℝ≥0∞) < lifeOf p → Track v a s v' a' s' r p p' := by
  obtain ⟨p, p', h1, h2, -, -, -, h3, h4, -, -, h5⟩ := h
  refine ⟨p, p', h1, h2, h3, h4, fun r hr => ?_⟩
  have al : ∀ u ≤ r, ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p := fun u hu => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by gcongr)) hr
  refine ⟨h1, h2, fun k u hu => ?_, fun i k u h0 _ hb => ?_, fun i k u h0 _ hb => ?_⟩
  · have := h4 k 0 (al 0 bot_le)
    rw [add_zero, add_zero] at this
    rw [h4 k u (al u hu.le), this]
  · obtain ⟨i', b1, b2⟩ := (h5 u k h0).1 i hb
    exact ⟨i', b1, like_of_child b2⟩
  · obtain ⟨i', b1, b2⟩ := (h5 u k h0).2 i hb
    exact ⟨i', b1, (like_of_child b2).symm⟩

theorem eaten_alive {v : SurfaceInput} {a : S12.Address} {s T : ℝ≥0} {k : Fin 2} {c e : ℝ} {i : ℕ} (H : Eaten v a s k c i T e) {p : S12.PrimaryNode} (hp : nodeAt v a = some p) : (T : ℝ≥0∞) < lifeOf p := by
  obtain ⟨_, _, _, _, ⟨p₁, _, h1, _, _, _, h2, _⟩, _⟩ := H
  cases Option.some.inj (h1.symm.trans hp)
  exact h2

/-- Below the depth which is consumed all swallowing children are partners. -/
theorem partner_spent {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') {k : Fin 2} {E L L' c : ℝ} (H : Spent p k s (s + r) E L L') (hc : c < L) :
    Partner v a s v' a' s' k c := by
  intro i T e he
  obtain ⟨p₁, q, h1, -, -, -, -, h6, -⟩ := id he
  cases Option.some.inj (h1.symm.trans h.node)
  obtain ⟨_, ⟨u, ⟨u1, u2⟩, rfl⟩, h3⟩ := (isGLB_lt_iff H.2.1).1 (show sideOf p k s - L < sideOf p k s - c by linarith)
  have : T ≤ u := by
    by_contra hn
    linarith [h6 u u1 (not_le.1 hn)]
  obtain ⟨i', T', -, g⟩ := h.eaten (this.trans_lt u2) he
  exact ⟨i', T', g⟩

theorem partner_end {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} {p p' : S12.PrimaryNode} (hp : nodeAt v a = some p) (h : ∀ r : ℝ≥0, ((s + r : ℝ≥0) : ℝ≥0∞) < lifeOf p → Track v a s v' a' s' r p p') (k : Fin 2) (c : ℝ) :
    Partner v a s v' a' s' k c := by
  intro i T e he
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (eaten_alive he hp)
  have h1 : T < r := ENNReal.coe_lt_coe.1 h1
  have hs : s < T := by obtain ⟨_, _, _, _, _, h, _⟩ := id he; exact h
  have e : s + (r - s) = r := add_tsub_cancel_of_le (hs.trans h1).le
  obtain ⟨i', T', -, g⟩ := (h (r - s) (by rwa [e])).eaten (by rwa [e]) he
  exact ⟨i', T', g⟩

theorem Spent.unique {p : S12.PrimaryNode} {k : Fin 2} {s t : ℝ≥0} (h : s < t) {E L L' E₁ L₁ L₁' : ℝ} (H : Spent p k s t E L L') (H' : Spent p k s t E₁ L₁ L₁') : E = E₁ ∧ L = L₁ ∧ L' = L₁' := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, h⟩
  have e := tendsto_nhds_unique H.1 H'.1
  have e1 := H.2.1.unique H'.2.1
  have e2 := H.2.2.unique H'.2.2
  exact ⟨e, by linarith, by linarith⟩

/-! ### Two partner pieces -/

/-- The claim of `P2153.Gap3` for one piece. -/
def Alike {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b b' : Block Ω) (i i' : ℕ) : Prop :=
  ∀ (o : Bool), ∀ k < 2, ∃ L, b.Reach y (i,o,k) L ∧ b'.Reach y (i',o,k) L ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → b.rim y (i,o,k) φ ψ = b'.rim y (i',o,k) φ ψ

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω} {W : Window} {V V' : S12.Address → K13.Visit} {g g' : Rule} {h : Bool × Bool → Bool} {n i i' : ℕ}

theorem quiet_pair {o : Bool} {k : ℕ} (hk : k < 2) (h1 : Quiet y b i o) (h2 : Quiet y b' i' o) :
    ∃ L, b.Reach y (i,o,k) L ∧ b'.Reach y (i',o,k) L ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → b.rim y (i,o,k) φ ψ = b'.rim y (i',o,k) φ ψ :=
  ⟨0, h1 k hk, h2 k hk, fun _ _ h0 h1 h2 => absurd (h0.trans_lt h1) (not_lt.2 h2.le)⟩

theorem set_congr {P Q : ℝ → ST1.Sphere → Prop} {φ ψ : ℝ} (h : ∀ c, φ < c → c < ψ → ∀ z, P c z ↔ Q c z) : closure {z | ∃ c, φ < c ∧ c < ψ ∧ P c z} = closure {z | ∃ c, φ < c ∧ c < ψ ∧ Q c z} := by
  congr 1; ext z
  exact exists_congr fun c => and_congr_right fun h1 => and_congr_right fun h2 => h c h1 h2 z

/-- **Passages.** -/
theorem sweep_pair (S : Sound g g' y b.ω) (S' : Sound g g' y b'.ω) (e : surfaceInput y b.ω = b.r.1.1) (e' : surfaceInput y b'.ω = b'.r.1.1) (hs : Sweeps y b) (hs' : Sweeps y b') {a a' : S12.Address} {c d c' d' : Stop}
    (h1 : b.Spot n i (.sweep a c d)) (h1' : b'.Spot n i' (.sweep a' c' d')) (hP : SamePart (points W) b.r b'.r (.sweep a c d) (.sweep a' c' d')) (hin : body b.r (.sweep a c d) ⊆ pt '' points W)
    (hl : ∀ t p, d.At b.r.1.1 a t → nodeAt b.r.1.1 a = some p → (t : ℝ≥0∞) < lifeOf p) : Alike y b b' i i' := by
  obtain ⟨-, -, s, t, s', a1, a2, hst, a3, a4, hP⟩ := hP
  obtain ⟨p, p', T, l'⟩ := track_of_passage hP hst (fun z hz => hin ⟨s, t, a1, a2, hz⟩)
  have et : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have r0 : 0 < t - s := tsub_pos_of_lt hst
  have l := hl t p a2 T.node
  have hst' : s' < s' + (t - s) := lt_add_of_pos_right _ r0
  obtain ⟨F, H, f1, f2, f3⟩ := hs n i a c d h1 s t p a1 a2 T.node hst l
  obtain ⟨F', H', f1', f2', f3'⟩ := hs' n i' a' c' d' h1' s' _ p' a3 a4 T.node' hst' l'
  intro o k hk
  obtain ⟨E, L, L', g1, g2, g3, g4⟩ := f3 ⟨k, hk⟩
  obtain ⟨E₁, L₁, L₁', g1', g2', g3', g4'⟩ := f3' ⟨k, hk⟩
  have G := T.spent r0 (et.symm ▸ g1)
  obtain ⟨rfl, rfl, rfl⟩ := Spent.unique hst' G g1'
  have G₀ : Spent p ⟨k, hk⟩ s (s + (t - s)) E L L' := et.symm ▸ g1
  rw [← e] at T
  rw [← e'] at T
  cases o with
  | false =>
    refine ⟨L, g3.1, g3'.1, fun φ ψ x0 x1 x2 => ?_⟩
    rw [rim_part, rim_part, old_part S T.node ((ENNReal.coe_lt_coe.2 hst).trans l) f1 g3 g2 x0 x1 x2, old_part S' T.node' ((ENNReal.coe_lt_coe.2 hst').trans l') f1' g3' g2' x0 x1 x2]
    exact set_congr fun c _ c2 z => names_eq (partner_spent T G₀ (c2.trans x2)) (partner_spent T.symm G (c2.trans x2)) z
  | true =>
    refine ⟨L', g4.1, g4'.1, fun φ ψ x0 x1 x2 => ?_⟩
    rw [rim_part, rim_part, new_part S T.node hst l f2 g1 g4 x0 x1 x2, new_part S' T.node' hst' l' f2' G g4' x0 x1 x2]
    refine set_congr fun c _ _ z => ?_
    have := T.fresh_iff (g := g) (g' := g') (k := ⟨k, hk⟩) (E := E) (c := c) (z := z)
    rwa [et] at this

/-- **Terminals.** -/
theorem rest_pair (S : Sound g g' y b.ω) (S' : Sound g g' y b'.ω) (e : surfaceInput y b.ω = b.r.1.1) (e' : surfaceInput y b'.ω = b'.r.1.1) (hs : Lasts y b) (hs' : Lasts y b') {a a' : S12.Address} {c c' : Stop}
    (h1 : b.Spot n i (.rest a c)) (h1' : b'.Spot n i' (.rest a' c')) (hP : SamePart (points W) b.r b'.r (.rest a c) (.rest a' c'))
    (hl : ∀ s p, c.At b.r.1.1 a s → nodeAt b.r.1.1 a = some p → (s : ℝ≥0∞) < lifeOf p ∧ 0 < perimOf p) (hl' : ∀ p, nodeAt b'.r.1.1 a' = some p → 0 < perimOf p) : Alike y b b' i i' := by
  obtain ⟨-, s, s', a1, a2, hP⟩ := hP
  obtain ⟨p, p', n1, n2, al, sd, T⟩ := track_of_end hP
  obtain ⟨l, pp⟩ := hl s p a1 n1
  have l0 : ((s + 0 : ℝ≥0) : ℝ≥0∞) < lifeOf p := by rwa [add_zero]
  have l' : (s' : ℝ≥0∞) < lifeOf p' := by have := (al 0).1 l0; rwa [add_zero] at this
  have sd0 : ∀ k, sideOf p k s = sideOf p' k s' := fun k => by have := sd k 0 l0; rwa [add_zero, add_zero] at this
  have T' : ∀ r : ℝ≥0, ((s' + r : ℝ≥0) : ℝ≥0∞) < lifeOf p' → Track b'.r.1.1 a' s' b.r.1.1 a s r p' p := fun r hr => (T r ((al r).2 hr)).symm
  obtain ⟨z0, src⟩ : (s = 0 ↔ s' = 0) ∧ (s = 0 → sourceOf p = sourceOf p') := by
    obtain ⟨q, q', m1, m2, -, m3, m4, -⟩ := hP
    cases Option.some.inj (m1.symm.trans n1); cases Option.some.inj (m2.symm.trans n2)
    exact ⟨m3, m4⟩
  obtain ⟨q1, H⟩ := hs n i _ h1
  obtain ⟨q1', H'⟩ := hs' n i' _ h1'
  obtain ⟨H1, H2⟩ := H s p a1 n1 l pp
  obtain ⟨H1', H2'⟩ := H' s' p' a2 n2 l' (hl' p' n2)
  intro o k hk
  cases o with
  | true => exact quiet_pair hk q1 q1'
  | false =>
    by_cases hf : s = 0 ∧ sourceOf p ≠ 0
    · obtain ⟨rfl, hf⟩ := hf
      obtain rfl := z0.1 rfl
      have es := src rfl
      obtain ⟨u1, u2⟩ := H1 rfl hf
      obtain ⟨u1', u2'⟩ := H1' rfl (es ▸ hf)
      have ep : perimOf p = perimOf p' := by unfold perimOf; rw [sd0, sd0]
      interval_cases k
      · refine ⟨_, u1.1, ep ▸ u1'.1, fun φ ψ x0 x1 x2 => ?_⟩
        rw [rim_part, rim_part, round_part S (e ▸ n1) u1 x0 x1 x2, round_part S' (e' ▸ n2) u1' x0 x1 (ep ▸ x2), e, e']
        refine set_congr fun x _ _ z => ?_
        have side : ∀ k c, OnSide p x k c ↔ OnSide p' x k c := fun k c => by unfold OnSide; rw [ep, es, sd0]
        have name := fun k c => names_eq (g := g) (partner_end n1 T k c) (partner_end n2 T' k c) z
        constructor
        · rintro ⟨q, k, c, c1, c2, c3⟩
          cases Option.some.inj (c1.symm.trans n1)
          exact ⟨p', k, c, n2, (side k c).1 c2, (name k c).1 c3⟩
        · rintro ⟨q, k, c, c1, c2, c3⟩
          cases Option.some.inj (c1.symm.trans n2)
          exact ⟨p, k, c, n1, (side k c).2 c2, (name k c).2 c3⟩
      · exact ⟨0, u2, u2', fun _ _ h0 h1 h2 => absurd (h0.trans_lt h1) (not_lt.2 h2.le)⟩
    · obtain ⟨F, f1, f2⟩ := H2 hf
      obtain ⟨F', f1', f2'⟩ := H2' fun ⟨k1, k2⟩ => hf ⟨z0.2 k1, src (z0.2 k1) ▸ k2⟩
      have f2 := f2 ⟨k, hk⟩
      have f2' := f2' ⟨k, hk⟩
      refine ⟨_, f2.1, sd0 _ ▸ f2'.1, fun φ ψ x0 x1 x2 => ?_⟩
      rw [rim_part, rim_part, old_part S (e ▸ n1) l f1 f2 le_rfl x0 x1 x2, old_part S' (e' ▸ n2) l' f1' f2' le_rfl x0 x1 (sd0 _ ▸ x2), e, e']
      exact set_congr fun c _ _ z => names_eq (partner_end n1 T _ c) (partner_end n2 T' _ c) z

/-- **Slices.** -/
theorem arc_pair {P P' : Part} (hs : Arcs h y b) (hs' : Arcs h y b') (h1 : b.Spot n i P) (h1' : b'.Spot n i' P') {c c' : S12.Address} {e f e' f' : Cut} (hP : ArcOf P c e f) (hP' : ArcOf P' c' e' f')
    {p p' : S12.PrimaryNode} (hp : nodeAt b.r.1.1 c = some p) (hp' : nodeAt b'.r.1.1 c' = some p') (hc : c = [] ↔ c' = []) (hg : c ≠ [] → signOf p = signOf p') (hA : SameArc b.r b'.r c c' e f e' f')
    (hL : perimOf p * (f.pos - e.pos) = perimOf p' * (f'.pos - e'.pos)) (ho : e.pos < f.pos) (ho' : e'.pos < f'.pos) {k : ℕ} (hk : k < 2) :
    ∃ L, b.Reach y (i,true,k) L ∧ b'.Reach y (i',true,k) L ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → b.rim y (i,true,k) φ ψ = b'.rim y (i',true,k) φ ψ := by
  obtain ⟨u1, u2⟩ := hs n i P h1 c e f p hP hp k hk
  obtain ⟨u1', u2'⟩ := hs' n i' P' h1' c' e' f' p' hP' hp' k hk
  refine ⟨_, u1, hL ▸ u1', fun φ ψ x0 x1 x2 => ?_⟩
  rw [u2 φ ψ x0 x1 x2, u2' φ ψ x0 x1 (hL ▸ x2)]
  have M0 : 0 < perimOf p * (f.pos - e.pos) := (x0.trans_lt x1).trans x2
  have d0 : 0 < f.pos - e.pos := sub_pos.2 ho
  have d0' : 0 < f'.pos - e'.pos := sub_pos.2 ho'
  have l0 : 0 < perimOf p := (pos_iff_pos_of_mul_pos M0).2 d0
  have l0' : 0 < perimOf p' := (pos_iff_pos_of_mul_pos (hL ▸ M0)).2 d0'
  set M := perimOf p * (f.pos - e.pos) with hM
  have q : ∀ x, x / perimOf p = x / M * (f.pos - e.pos) := fun x => by rw [hM]; field_simp
  have q' : ∀ x, x / perimOf p' = x / M * (f'.pos - e'.pos) := fun x => by rw [hL]; field_simp
  have hC : (c = [] ∨ h (signOf p) = true) ↔ (c' = [] ∨ h (signOf p') = true) := by
    by_cases k : c = []
    · exact ⟨fun _ => .inl (hc.1 k), fun _ => .inl k⟩
    · rw [hg k, hc]
  have w0 : 0 ≤ φ / M := div_nonneg x0 M0.le
  have w1 : φ / M ≤ ψ / M := by gcongr
  have w2 : ψ / M ≤ 1 := (div_le_one M0).2 x2.le
  by_cases k : c = [] ∨ h (signOf p) = true
  · rw [ite_eq_left k, ite_eq_left (hC.1 k), q, q, q', q']
    exact hA.2.2 _ _ w0 w1 w2
  · rw [ite_eq_right k, ite_eq_right (mt hC.2 k), q, q, q', q']
    have := hA.2.2 (1 - ψ / M) (1 - φ / M) (by linarith) (by linarith) (by linarith)
    convert this using 2 <;> ring

end CriticalFK.P2178
