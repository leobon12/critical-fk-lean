import CriticalFK.P1486Curve
import CriticalFK.P579PlanDefs
import CriticalFK.P1742Corner

/-! P1486: the web of all primal edges and of all segments from vertices to face centres in the flag sphere. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P490

section Tri

theorem b0 (p : Triangle) : barycentric p 0 = 1 - p.val.1 - p.val.2 := rfl
theorem b1 (p : Triangle) : barycentric p 1 = p.val.1 := rfl
theorem b2 (p : Triangle) : barycentric p 2 = p.val.2 := rfl

theorem eq_c0 {p : Triangle} (h1 : p.val.1 = 0) (h2 : p.val.2 = 0) : p = triangleCorner 0 :=
  Subtype.ext (Prod.ext (by simp [triangleCorner, h1]) (by simp [triangleCorner, h2]))
theorem eq_c1 {p : Triangle} (h1 : p.val.1 = 1) (h2 : p.val.2 = 0) : p = triangleCorner 1 :=
  Subtype.ext (Prod.ext (by simp [triangleCorner, h1]) (by simp [triangleCorner, h2]))
theorem eq_c2 {p : Triangle} (h1 : p.val.1 = 0) (h2 : p.val.2 = 1) : p = triangleCorner 2 :=
  Subtype.ext (Prod.ext (by simp [triangleCorner, h1]) (by simp [triangleCorner, h2]))
theorem c0_val : (triangleCorner 0).val = ((0:ℝ), (0:ℝ)) := by simp [triangleCorner]
theorem c1_val : (triangleCorner 1).val = ((1:ℝ), (0:ℝ)) := by simp [triangleCorner]
theorem c2_val : (triangleCorner 2).val = ((0:ℝ), (1:ℝ)) := by simp [triangleCorner]

end Tri

variable {n : ℕ+} (M : Decorated n)

def sphereEquiv : ST1.Sphere ≃ₜ F06.Sphere :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

theorem sphereLike : SphereLike (FlagSphere M.1.val) := by
  obtain ⟨S⟩ := P266.flagSphere_sphere M.1
  exact F06.sphereLike_of_homeomorph (S.trans sphereEquiv) F06.sphereLike_sphere

instance : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 _

/-- An invariant of the gluings which are possible at a point. -/
theorem chain_inv {β : Type*} (f : Flag n → β) {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q)
    (hf : ∀ s i, barycentric p i = 0 → f (across M.1.val i s) = f s) : f t = f u := by
  have key : ∀ s s' : Flag n, P368.Chain M.1.val p s s' → f s = f s' := by
    intro s s' hs
    induction hs with
    | rel s s' hs => obtain ⟨i, hi, rfl⟩ := hs; exact (hf s i hi).symm
    | refl s => rfl
    | symm s s' _ ih => exact ih.symm
    | trans s s' s'' _ _ h1 h2 => exact h1.trans h2
  exact key _ _ (P368.chain_of_eq M.1.val h).2

/-- An inner point of a half edge knows its dart. -/
theorem half_dart {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q) (h1 : barycentric p 1 ≠ 0)
    (h0 : barycentric p 0 ≠ 0) : t.1 = u.1 := by
  refine chain_inv M Prod.fst h fun s i hi => ?_
  fin_cases i
  · exact (h0 hi).elim
  · exact (h1 hi).elim
  · simp [across]

/-- A point which is not opposite to the middle knows its edge. -/
theorem half_edge {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q) (h1 : barycentric p 1 ≠ 0) :
    t.1.1 = u.1.1 := by
  refine chain_inv M (fun s => s.1.1) h fun s i hi => ?_
  fin_cases i
  · simp [across, edgeFlip]
  · exact (h1 hi).elim
  · simp [across]

/-- The first dart of the segment from the vertex to the centre in a flag. -/
def linkDart (t : Flag n) : Dart n := if t.2 then M.1.val.symm t.1 else t.1

/-- An inner point of a link knows its dart. -/
theorem link_dart {t u : Flag n} {p q : Triangle} (h : pt M t p = pt M u q) (h2 : barycentric p 2 ≠ 0)
    (h0 : barycentric p 0 ≠ 0) : linkDart M t = linkDart M u := by
  refine chain_inv M (linkDart M) h fun s i hi => ?_
  fin_cases i
  · exact (h0 hi).elim
  · obtain ⟨d, b⟩ := s
    cases b <;> simp [across, linkDart]
  · exact (h2 hi).elim

/-- The segment from the vertex to the face centre. -/
def link (d : Dart n) : Set (FlagSphere M.1.val) := pt M (d, false) '' {p | barycentric p 1 = 0}
abbrev half (d : Dart n) := P579.edgeHalf M d
abbrev edge (d : Dart n) := P579.edgeSet M d
/-- The vertex of a dart. -/
def V (d : Dart n) : FlagSphere M.1.val := pt M (d, false) (triangleCorner 0)
/-- The centre of the face of a dart. -/
def Z (d : Dart n) : FlagSphere M.1.val := pt M (d, false) (triangleCorner 2)
/-- The middle of an edge. -/
def mid (d : Dart n) : FlagSphere M.1.val := pt M (d, false) (triangleCorner 1)

theorem flip_flip (d : Dart n) : edgeFlip n (edgeFlip n d) = d := P368.flip_flip d
theorem flip_ne (d : Dart n) : edgeFlip n d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [edgeFlip]
theorem eq_or_flip {d e : Dart n} (h : d.1 = e.1) : e = d ∨ e = edgeFlip n d := by
  obtain ⟨i, b⟩ := d; obtain ⟨j, c⟩ := e
  simp only at h; subst h
  cases b <;> cases c <;> simp [edgeFlip]

theorem mid_flip (d : Dart n) : mid M (edgeFlip n d) = mid M d := by
  unfold mid pt
  rw [P368.corner_one, P368.corner_one]; rfl

theorem V_eq (t : Flag n) : pt M t (triangleCorner 0) = V M t.1 := P368.V_eq _ t

theorem half_true (d : Dart n) {p : Triangle} (hp : barycentric p 2 = 0) : pt M (d, true) p = pt M (d, false) p := by
  have := glue_eq M (d, false) 2 hp
  simpa [across] using this

theorem segment_conn (t : Flag n) (i : Fin 3) : IsPreconnected (pt M t '' {p | barycentric p i = 0}) := by
  have hc : Convex ℝ {x : ℝ × ℝ | x ∈ triangleSet ∧ (![1 - x.1 - x.2, x.1, x.2] : Fin 3 → ℝ) i = 0} := by
    have h1 := triangle_convex
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    refine ⟨h1 hx hy ha hb hab, ?_⟩
    fin_cases i <;> simp at hx' hy' ⊢
    · have e1 : a * (1 - x.1 - x.2) + b * (1 - y.1 - y.2) = 0 := by rw [hx', hy']; ring
      linear_combination e1 - hab
    · simp [hx', hy']
    · simp [hx', hy']
  have h2 := hc.isPreconnected
  have h3 : IsPreconnected {p : Triangle | barycentric p i = 0} := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert h2 using 1
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
    · rintro ⟨hx, hx'⟩; exact ⟨⟨x, hx⟩, hx', rfl⟩
  exact h3.image _ (P84.inclusion_continuous M.1.val t).continuousOn

theorem bary_cont (i : Fin 3) : Continuous fun p : Triangle => barycentric p i := by
  fin_cases i
  · change Continuous fun p : Triangle => 1 - p.val.1 - p.val.2; fun_prop
  · change Continuous fun p : Triangle => p.val.1; fun_prop
  · change Continuous fun p : Triangle => p.val.2; fun_prop

theorem triangle_compact : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.1 ?_
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · change IsClosed triangleSet
    have : triangleSet = {x : ℝ × ℝ | 0 ≤ x.1} ∩ ({x | 0 ≤ x.2} ∩ {x | x.1 + x.2 ≤ 1}) := rfl
    rw [this]
    exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · refine (Metric.isBounded_Icc (0 : ℝ × ℝ) (1, 1)).subset ?_
    rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

theorem image_closed (t : Flag n) {A : Set Triangle} (hA : IsClosed A) : IsClosed (pt M t '' A) := by
  have := triangle_compact
  exact (hA.isCompact.image (P84.inclusion_continuous M.1.val t)).isClosed

theorem segment_closed (t : Flag n) (i : Fin 3) : IsClosed (pt M t '' {p | barycentric p i = 0}) :=
  image_closed M t (isClosed_eq (bary_cont i) continuous_const)

theorem pt_inj (t : Flag n) : Injective (pt M t) := fun _ _ h => P1742.share_bary M h

/-- Straight segments of a flag which start at a corner are arcs. -/
theorem segment_off (t : Flag n) {i : Fin 3} (hi : i ≠ 0) {x y : FlagSphere M.1.val}
    (hx : x ∉ pt M t '' {p | barycentric p i = 0}) (hy : y ∉ pt M t '' {p | barycentric p i = 0}) :
    Off (pt M t '' {p | barycentric p i = 0}) x y := by
  let g : unitInterval → Triangle := fun s => if i = 1 then ⟨(0, s), by
      exact ⟨le_rfl, s.2.1, by simpa using s.2.2⟩⟩ else ⟨(s, 0), by exact ⟨s.2.1, le_rfl, by simpa using s.2.2⟩⟩
  have hg : Continuous g := by
    by_cases h : i = 1
    · simp only [g, h, ite_true]; exact Continuous.subtype_mk (by fun_prop) _
    · simp only [g, h, ite_false]; exact Continuous.subtype_mk (by fun_prop) _
  have hgi : Injective g := by
    intro a b hab
    by_cases h : i = 1 <;> simp only [g, h, ite_true, ite_false] at hab <;>
      · have := congrArg Subtype.val hab
        simp only [Prod.mk.injEq] at this
        exact Subtype.ext (by tauto)
  have hr : range g = {p | barycentric p i = 0} := by
    ext p; constructor
    · rintro ⟨s, rfl⟩
      by_cases h : i = 1
      · subst h; simp [g, b1]
      · have : i = 2 := by fin_cases i <;> simp_all
        subst this; simp [g, b2]
    · intro hp
      by_cases h : i = 1
      · subst h
        refine ⟨⟨p.val.2, p.2.2.1, by have := p.2.2.2; have := p.2.1; linarith⟩, ?_⟩
        simp only [g, ite_true]; exact Subtype.ext (Prod.ext (Eq.symm hp) rfl)
      · have : i = 2 := by fin_cases i <;> simp_all
        subst this
        refine ⟨⟨p.val.1, p.2.1, by have := p.2.2.2; have := p.2.2.1; linarith⟩, ?_⟩
        simp only [g, h, ite_false]; exact Subtype.ext (Prod.ext rfl (Eq.symm hp))
  refine MoT.Pf.S01_M4.SphereLike.arc_off (sphereLike M) (p := pt M t (g 0)) (q := pt M t (g 1))
    ⟨fun s => pt M t (g s), (P84.inclusion_continuous M.1.val t).comp hg, (pt_inj M t).comp hgi, rfl, rfl, ?_⟩ hx hy
  rw [← hr, ← range_comp]; rfl

theorem mem_edge {d : Dart n} {z : FlagSphere M.1.val} : z ∈ edge M d ↔
    ∃ d' p, d'.1 = d.1 ∧ barycentric p 2 = 0 ∧ pt M (d', false) p = z := by
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨d, p, rfl, hp, rfl⟩
    · exact ⟨edgeFlip n d, p, rfl, hp, rfl⟩
  · rintro ⟨d', p, h1, hp, rfl⟩
    rcases eq_or_flip h1.symm with rfl | rfl
    · exact .inl ⟨p, hp, rfl⟩
    · exact .inr ⟨p, hp, rfl⟩

theorem edge_flip (d : Dart n) : edge M (edgeFlip n d) = edge M d := by
  ext z; rw [mem_edge, mem_edge]; rfl

/-- A point of an edge is the end of a dart or lies over the edge only. -/
theorem edge_point {t : Flag n} {p : Triangle} {d : Dart n} (h : pt M t p ∈ edge M d) :
    barycentric p 2 = 0 ∧ (t.1.1 = d.1 ∨ p = triangleCorner 0 ∧ (pt M t p = V M d ∨ pt M t p = V M (edgeFlip n d))) := by
  obtain ⟨d', q, h1, hq, he⟩ := (mem_edge M).1 h
  obtain rfl := P1742.share_bary M he
  refine ⟨hq, ?_⟩
  by_cases h2 : barycentric q 1 = 0
  · obtain rfl := eq_c0 h2 hq
    right
    refine ⟨rfl, ?_⟩
    rcases eq_or_flip h1.symm with rfl | rfl
    · exact .inl he.symm
    · exact .inr he.symm
  · exact .inl ((half_edge M he h2).symm.trans h1)

theorem link_point {t : Flag n} {p : Triangle} {d : Dart n} (h : pt M t p ∈ link M d) :
    barycentric p 1 = 0 ∧ (linkDart M t = d ∨ p = triangleCorner 0 ∧ pt M t p = V M d ∨
      p = triangleCorner 2 ∧ pt M t p = Z M d) := by
  obtain ⟨q, hq, he⟩ := h
  obtain rfl := P1742.share_bary M he
  refine ⟨hq, ?_⟩
  by_cases h2 : barycentric q 2 = 0
  · obtain rfl := eq_c0 hq h2
    exact .inr (.inl ⟨rfl, he.symm⟩)
  · by_cases h0 : barycentric q 0 = 0
    · obtain rfl := eq_c2 hq (by rw [b0] at h0; rw [mem_ofPred_eq, b1] at hq; linarith)
      exact .inr (.inr ⟨rfl, he.symm⟩)
    · exact .inl (link_dart M he h2 h0).symm

abbrev Wire (n : ℕ+) := Dart n ⊕ (Dart n × Bool)

/-- The web. -/
def web : Web (FlagSphere M.1.val) (Wire n) where
  flip := Sum.map (edgeFlip n) fun q => (q.1, !q.2)
  org := Sum.elim (V M) fun q => if q.2 then Z M q.1 else V M q.1
  arc := Sum.elim (edge M) fun q => link M q.1
  flip_flip a := by rcases a with a | ⟨a, b⟩ <;> simp
  flip_ne a := by rcases a with a | ⟨a, b⟩ <;> simp [flip_ne]
  arc_flip a := by
    rcases a with a | ⟨a, b⟩
    · exact edge_flip M a
    · rfl
  closed a := by
    rcases a with a | ⟨a, b⟩
    · exact (segment_closed M _ 2).union (segment_closed M _ 2)
    · exact segment_closed M _ 1
  conn a := by
    rcases a with a | ⟨a, b⟩
    · refine (segment_conn M (a, false) 2).union (mid M a) ⟨_, ?_, rfl⟩ ⟨_, ?_, mid_flip M a⟩ (segment_conn M _ 2) <;>
        simp [b2, c1_val]
    · exact segment_conn M _ 1
  org_mem a := by
    rcases a with a | ⟨a, _ | _⟩
    · exact .inl ⟨_, by simp [b2, c0_val], rfl⟩
    · exact ⟨_, by simp [b1, c0_val], rfl⟩
    · exact ⟨_, by simp [b1, c2_val], rfl⟩
  off a := by
    rcases a with a | ⟨a, b⟩
    · intro hne x y hx hy
      refine (sphereLike M).jan _ _ (segment_closed M _ 2) (segment_closed M _ 2)
        ((subsingleton_singleton (a := mid M a)).anti ?_).isPreconnected _ _
        (segment_off M _ (by decide) (fun h => hx (.inl h)) fun h => hy (.inl h))
        (segment_off M _ (by decide) (fun h => hx (.inr h)) fun h => hy (.inr h))
      rintro z ⟨⟨p, hp, rfl⟩, ⟨q, hq, he⟩⟩
      obtain rfl := P1742.share_bary M he
      by_cases h1 : barycentric q 1 = 0
      · obtain rfl := eq_c0 h1 hq
        exact (hne he.symm).elim
      · by_cases h0 : barycentric q 0 = 0
        · obtain rfl := eq_c1 (by rw [b0] at h0; rw [mem_ofPred_eq, b2] at hq; linarith) hq
          rfl
        · exact (flip_ne a (half_dart M he h1 h0)).elim
    · intro _ x y hx hy
      exact segment_off M _ (by decide) hx hy
  meet a b h1 h2 := by
    rcases a with a | ⟨a, c⟩ <;> rcases b with b | ⟨b, c'⟩
    · rintro z ⟨h3, h4⟩
      obtain ⟨d', p, h5, hp, rfl⟩ := (mem_edge M).1 h3
      rcases (edge_point M h4).2 with h6 | h6
      · rcases eq_or_flip (h5.symm.trans h6) with rfl | rfl
        · exact (h1 rfl).elim
        · exact (h2 rfl).elim
      · obtain rfl := h6.1
        rcases eq_or_flip h5.symm with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
    · rintro z ⟨h3, h4⟩
      obtain ⟨d', p, h5, hp, rfl⟩ := (mem_edge M).1 h3
      obtain rfl := eq_c0 (link_point M h4).1 hp
      rcases eq_or_flip h5.symm with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro z ⟨⟨p, hp, rfl⟩, h4⟩
      obtain rfl := eq_c0 hp (edge_point M h4).1
      cases c
      · exact .inl rfl
      · exact .inr rfl
    · have hab : a ≠ b := by
        rintro rfl
        cases c <;> cases c' <;> simp at h1 h2
      rintro z ⟨⟨p, hp, rfl⟩, h4⟩
      rcases (link_point M h4).2 with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (hab h).elim
      · cases c
        · exact .inl rfl
        · exact .inr rfl
      · cases c
        · exact .inr rfl
        · exact .inl rfl

end CriticalFK.P1486
