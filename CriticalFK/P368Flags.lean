import CriticalFK.S17StatementsComparison
import CriticalFK.F01Quotient

/-! P368. Incidence in the flag sphere: face centres, edge midpoints, primal edge curves, and
the primal steps between two flags which share a point. No hypotheses. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P368
open ST1 S17
variable {n : ℕ+} (σ : Rotation n)

theorem inclusion_continuous (t : Flag n) : Continuous (flagInclusion σ t) :=
  continuous_quotient_mk'.comp (Continuous.prodMk continuous_const continuous_id)

theorem side (i : Fin 3) (t : Flag n) (p : Triangle) (h : barycentric p i = 0) :
    flagInclusion σ (across σ i t) p = flagInclusion σ t p :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, h, rfl⟩)).symm

@[simp] theorem flip_flip (d : Dart n) : edgeFlip n (edgeFlip n d) = d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [edgeFlip]

@[simp] theorem flip_fst (d : Dart n) : (edgeFlip n d).1 = d.1 := rfl

/-- The primal vertex of a dart. -/
def V (d : Dart n) : FlagSphere σ := flagInclusion σ (d, false) (triangleCorner 0)

theorem V_eq (t : Flag n) : flagInclusion σ t (triangleCorner 0) = V σ t.1 := by
  obtain ⟨d, b⟩ := t
  cases b
  · rfl
  · rw [← side σ 2 (d, true) _ (by simp [barycentric, triangleCorner])]
    simp [across, V]

theorem V_across_one (t : Flag n) : V σ (across σ 1 t).1 = V σ t.1 := by
  rw [← V_eq, ← V_eq]
  exact side σ 1 t _ (by simp [barycentric, triangleCorner])

/-! ### Face centres -/

def faceDart (t : Flag n) : Dart n := if t.2 then edgeFlip n t.1 else t.1

def centre (d : Dart n) : FlagSphere σ := flagInclusion σ (d, false) (triangleCorner 2)

theorem corner_two (t : Flag n) :
    flagInclusion σ t (triangleCorner 2) = centre σ (faceDart t) := by
  obtain ⟨d, b⟩ := t
  cases b
  · rfl
  · rw [← side σ 0 (d, true) _ (by simp [barycentric, triangleCorner])]
    simp [across, centre, faceDart]

theorem centre_rotation (d : Dart n) : centre σ (faceRotation σ d) = centre σ d := by
  have h0 := side σ 0 (d, false) (triangleCorner 2) (by simp [barycentric, triangleCorner])
  have h1 := side σ 1 (across σ 0 (d, false)) (triangleCorner 2)
    (by simp [barycentric, triangleCorner])
  have := h1.trans h0
  simpa [across, centre, faceRotation] using this

theorem centre_eq {d d' : Dart n}
    (h : (vertexGraph (faceRotation σ)).connectedComponentMk d =
      (vertexGraph (faceRotation σ)).connectedComponentMk d') : centre σ d = centre σ d' := by
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.1 h
  clear h
  induction w with
  | nil => rfl
  | @cons u v w huv p ih =>
    refine Eq.trans ?_ ih
    rcases huv.2 with h | h
    · rw [← h, centre_rotation]
    · rw [← h, centre_rotation]

/-! ### Edge midpoints and edge curves -/

def midpoint (e : Edge n) : FlagSphere σ :=
  flagInclusion σ ((e, false), false) (triangleCorner 1)

theorem corner_one (t : Flag n) : flagInclusion σ t (triangleCorner 1) = midpoint σ t.1.1 := by
  have h2 : ∀ d : Dart n, flagInclusion σ (d, true) (triangleCorner 1) =
      flagInclusion σ (d, false) (triangleCorner 1) := fun d => by
    rw [← side σ 2 (d, true) _ (by simp [barycentric, triangleCorner])]
    simp [across]
  have h0 : ∀ e : Edge n, flagInclusion σ ((e, true), false) (triangleCorner 1) =
      midpoint σ e := fun e => by
    rw [← side σ 0 _ _ (by simp [barycentric, triangleCorner])]
    simp only [across, ite_true, Bool.not_false]
    exact h2 _
  obtain ⟨⟨e, b⟩, c⟩ := t
  cases c <;> cases b
  · rfl
  · exact h0 e
  · exact h2 _
  · exact (h2 _).trans (h0 e)

def edgeSet (e : Edge n) : Set (FlagSphere σ) :=
  {x | ∃ (t : Flag n) (p : Triangle), t.1.1 = e ∧ barycentric p 2 = 0 ∧ x = flagInclusion σ t p}

def halfPoint (s : unitInterval) : Triangle := ⟨(s, 0), by
  refine ⟨s.2.1, le_rfl, ?_⟩
  simpa using s.2.2⟩

theorem halfPoint_continuous : Continuous halfPoint :=
  (Continuous.prodMk continuous_subtype_val continuous_const).subtype_mk _

def halfPath (d : Dart n) (e : Edge n) (h : d.1 = e) : Path (V σ d) (midpoint σ e) where
  toFun s := flagInclusion σ (d, false) (halfPoint s)
  continuous_toFun := (inclusion_continuous σ _).comp halfPoint_continuous
  source' := by
    have : halfPoint 0 = triangleCorner 0 := by simp [halfPoint, triangleCorner]
    rw [this]; rfl
  target' := by
    have : halfPoint 1 = triangleCorner 1 := by simp [halfPoint, triangleCorner]
    rw [this, ← h]; exact corner_one σ (d, false)

theorem halfPath_range (d : Dart n) (e : Edge n) (h : d.1 = e) : range (halfPath σ d e h) =
    {x | ∃ p : Triangle, barycentric p 2 = 0 ∧ x = flagInclusion σ (d, false) p} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨halfPoint s, by simp [barycentric, halfPoint], rfl⟩
  · rintro ⟨⟨⟨a, b⟩, h⟩, hp, rfl⟩
    have hb : b = 0 := by simpa [barycentric] using hp
    subst hb
    exact ⟨⟨a, h.1, by simpa using h.2.2⟩, rfl⟩

/-- The primal edge of a dart as a curve from its vertex to the opposite vertex. -/
def edgePath (d : Dart n) : Path (V σ d) (V σ (edgeFlip n d)) :=
  (halfPath σ d d.1 rfl).trans (halfPath σ (edgeFlip n d) d.1 (flip_fst d)).symm

theorem edgePath_range (d : Dart n) : range (edgePath σ d) = edgeSet σ d.1 := by
  rw [edgePath, Path.trans_range, Path.symm_range, halfPath_range, halfPath_range]
  ext x
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, p, rfl, hp, rfl⟩
    · exact ⟨_, p, rfl, hp, rfl⟩
  · rintro ⟨⟨⟨e, b⟩, c⟩, p, he, hp, rfl⟩
    have hc : flagInclusion σ ((e, b), c) p = flagInclusion σ ((e, b), false) p := by
      cases c
      · rfl
      · rw [← side σ 2 ((e, b), true) p hp]
        simp [across]
    rw [hc]
    obtain ⟨e', b'⟩ := d
    change e = e' at he
    subst he
    by_cases h : b = b'
    · subst h
      exact Or.inl ⟨p, hp, rfl⟩
    · refine Or.inr ⟨p, hp, ?_⟩
      have : edgeFlip n (e, b') = (e, b) := by
        cases b <;> cases b' <;> simp_all [edgeFlip]
      rw [this]

/-! ### Points which lie in two flags -/

/-- Gluing with fixed barycentric coordinates. -/
def Chain (p : Triangle) : Flag n → Flag n → Prop :=
  Relation.EqvGen fun t t' => ∃ i, barycentric p i = 0 ∧ t' = across σ i t

theorem chain_of_eq {t t' : Flag n} {p p' : Triangle}
    (h : flagInclusion σ t p = flagInclusion σ t' p') : p = p' ∧ Chain σ p t t' := by
  have h' : Relation.EqvGen (FlagGluing σ) (t, p) (t', p') := Quotient.exact h
  have key : ∀ x y : Flag n × Triangle, Relation.EqvGen (FlagGluing σ) x y →
      x.2 = y.2 ∧ Chain σ x.2 x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨rfl, .rel _ _ ⟨i, hi, rfl⟩⟩
    | refl x => exact ⟨rfl, .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, ih.1 ▸ ih.2.symm⟩
    | trans x y z _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans _ _ _ (h1.1 ▸ h2.2)⟩
  exact key _ _ h'

/-- One primal step along a permitted edge. -/
def Step (G : Edge n → Prop) (u v : FlagSphere σ) : Prop :=
  ∃ d : Dart n, G d.1 ∧ u = V σ d ∧ v = V σ (edgeFlip n d)

theorem step_symm {G : Edge n → Prop} {u v : FlagSphere σ} (h : Step σ G u v) :
    Step σ G v u := by
  obtain ⟨d, hd, rfl, rfl⟩ := h
  exact ⟨edgeFlip n d, hd, rfl, by rw [flip_flip]⟩

theorem reach_symm {G : Edge n → Prop} {u v : FlagSphere σ}
    (h : Relation.ReflTransGen (Step σ G) u v) : Relation.ReflTransGen (Step σ G) v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (step_symm σ h) ih

/-- The vertices of two flags with a common point are joined along edges whose flags
contain that point. -/
theorem reach_of_common {G : Edge n → Prop} {t t' : Flag n} {p p' : Triangle}
    (h : flagInclusion σ t p = flagInclusion σ t' p')
    (hG : ∀ s : Flag n, flagInclusion σ s p = flagInclusion σ t p → G s.1.1) :
    Relation.ReflTransGen (Step σ G) (V σ t.1) (V σ t'.1) := by
  have hc := (chain_of_eq σ h).2
  have key : ∀ s s' : Flag n, Chain σ p s s' → flagInclusion σ s p = flagInclusion σ s' p ∧
      (flagInclusion σ s p = flagInclusion σ t p →
        Relation.ReflTransGen (Step σ G) (V σ s.1) (V σ s'.1)) := by
    intro s s' hs
    induction hs with
    | rel s s' hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      refine ⟨(side σ i s p hi).symm, fun hst => ?_⟩
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi' with rfl | rfl | rfl
      · exact .single ⟨s.1, hG s hst, rfl, by simp [across]⟩
      · rw [V_across_one]
      · simp only [across]
        exact .refl
    | refl s => exact ⟨rfl, fun _ => .refl⟩
    | symm s s' _ ih => exact ⟨ih.1.symm, fun hst => reach_symm σ (ih.2 (ih.1.trans hst))⟩
    | trans s s' s'' _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1, fun hst => (h1.2 hst).trans (h2.2 (h1.1.symm.trans hst))⟩
  exact (key _ _ hc).2 rfl

/-- Primal edges meet only at primal vertices. -/
theorem vertex_or_same_edge {t t' : Flag n} {p p' : Triangle} (hp : barycentric p 2 = 0)
    (h : flagInclusion σ t p = flagInclusion σ t' p') :
    flagInclusion σ t p = V σ t.1 ∨ t.1.1 = t'.1.1 := by
  by_cases h1 : barycentric p 1 = 0
  · left
    have : p = triangleCorner 0 := by
      obtain ⟨⟨a, b⟩, hab⟩ := p
      have ha : a = 0 := by simpa [barycentric] using h1
      have hb : b = 0 := by simpa [barycentric] using hp
      simp [triangleCorner, ha, hb]
    rw [this, V_eq]
  · right
    have key : ∀ s s' : Flag n, Chain σ p s s' → s.1.1 = s'.1.1 := by
      intro s s' hs
      induction hs with
      | rel s s' hs =>
        obtain ⟨i, hi, rfl⟩ := hs
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi' with rfl | rfl | rfl
        · simp [across]
        · exact absurd hi h1
        · simp [across]
      | refl s => rfl
      | symm s s' _ ih => exact ih.symm
      | trans s s' s'' _ _ h1 h2 => exact h1.trans h2
    exact key _ _ (chain_of_eq σ h).2

end CriticalFK.P368
