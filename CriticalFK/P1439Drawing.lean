import CriticalFK.P1439Net
import CriticalFK.P526Contact
import CriticalFK.P70SegmentGluing

/-! P1439: the primal edges of a finite map, read in a plane coordinate of the sphere,
form a net. -/
noncomputable section
open Set Topology unitInterval
open scoped Classical
namespace CriticalFK.P1439
open ST1

section flags
variable {n : ℕ+} (m : Rotation n)

theorem half_param {d d' : Dart n} {u v : I}
    (h : flagInclusion m (d, false) (P368.halfPoint u) =
      flagInclusion m (d', false) (P368.halfPoint v)) : u = v := by
  have := congrArg (fun p : Triangle => p.val.1) (P368.chain_of_eq m h).1
  exact Subtype.ext this

theorem flip_ne (d : Dart n) : edgeFlip n d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [edgeFlip]

/-- The two halves of one edge meet only at the vertices and at the midpoint. -/
theorem half_flip {d : Dart n} {u v : I}
    (h : flagInclusion m (d, false) (P368.halfPoint u) =
      flagInclusion m (edgeFlip n d, false) (P368.halfPoint v)) : u = 0 ∨ u = 1 := by
  by_contra hn
  push Not at hn
  have h1 : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 fun h => hn.1 (Subtype.ext h.symm)
  have h2 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h => hn.2 (Subtype.ext h)
  have hs := (P70.gluing_single_side m 2 (P368.halfPoint u) (by
    intro j hj
    fin_cases j
    · simp [barycentric, P368.halfPoint] at hj; linarith
    · simp [barycentric, P368.halfPoint] at hj; exact (hn.1 hj).elim
    · rfl) (Quotient.exact h) rfl).2
  rcases hs with hs | hs
  · exact flip_ne d (congrArg Prod.fst hs).symm
  · simp [across] at hs

theorem edgePath_inj (d : Dart n) (s t : I) (h : P368.edgePath m d s = P368.edgePath m d t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rcases trans_simple (P368.halfPath m d d.1 rfl)
    (P368.halfPath m (edgeFlip n d) d.1 (P368.flip_fst d)).symm True
    (fun u v h => half_param m h)
    (fun u v h => unitInterval.symm_bijective.injective (half_param m h))
    (fun u v h => by
      have h1 : u = unitInterval.symm v := half_param m h
      rcases half_flip m h with h2 | h2
      · right; refine ⟨trivial, h2, ?_⟩
        rw [← unitInterval.symm_symm v, ← h1, h2, unitInterval.symm_zero]
      · left; refine ⟨h2, ?_⟩
        rw [← unitInterval.symm_symm v, ← h1, h2, unitInterval.symm_one]) s t h with h | h
  · exact .inl h
  · exact .inr h.2

theorem same_edge {a b : Dart n} (h : a.1 = b.1) : b = a ∨ b = edgeFlip n a := by
  obtain ⟨e, u⟩ := a; obtain ⟨e', v⟩ := b
  change e = e' at h; subst h
  cases u <;> cases v <;> simp [edgeFlip]

theorem edgePath_meet {a b : Dart n} (hab : a.1 ≠ b.1) {s t : I}
    (h : P368.edgePath m a s = P368.edgePath m b t) : s = 0 ∨ s = 1 := by
  have ha : P368.edgePath m a s ∈ P368.edgeSet m a.1 := P368.edgePath_range m a ▸ mem_range_self s
  have hb : P368.edgePath m b t ∈ P368.edgeSet m b.1 := P368.edgePath_range m b ▸ mem_range_self t
  obtain ⟨f, p, hf, hp, he⟩ := ha
  obtain ⟨f', p', hf', hp', he'⟩ := hb
  rcases P368.vertex_or_same_edge m hp (he.symm.trans (h.trans he')) with h1 | h1
  · have h2 : P368.edgePath m a s = P368.V m f.1 := he.trans h1
    rcases same_edge hf.symm with h3 | h3
    · rw [h3] at h2
      replace h2 := h2.trans (P368.edgePath m a).source.symm
      rcases edgePath_inj m a s 0 h2 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inl h
      · exact .inr h
    · rw [h3] at h2
      replace h2 := h2.trans (P368.edgePath m a).target.symm
      rcases edgePath_inj m a s 1 h2 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact .inr h
      · exact .inl h
      · exact .inr h
  · exact (hab (hf.symm.trans (h1.trans hf'))).elim

end flags

variable {n : ℕ} (s : S19.FiniteSample n) (T : Sphere ≃ₜ Sphere)

abbrev rot := (representative s.1).1.val

/-- The edge of a dart on the turned sphere. -/
def arc (a : S19.FiniteDart n) (t : I) : Sphere :=
  T (P526.place s (P368.edgePath (rot s) a t))

theorem arc_continuous (a : S19.FiniteDart n) : Continuous (arc s T a) :=
  T.continuous.comp ((P526.place s).continuous.comp (P368.edgePath (rot s) a).continuous)

theorem arc_eq {a b : S19.FiniteDart n} {t u : I} :
    arc s T a t = arc s T b u ↔ P368.edgePath (rot s) a t = P368.edgePath (rot s) b u :=
  T.injective.eq_iff.trans (P526.place s).injective.eq_iff

theorem trace_eq (a : S19.FiniteDart n) : range (arc s T a) = T '' S19.edgeTrace s a := by
  have h : S19.edgeTrace s a = P526.place s '' range (P368.edgePath (rot s) a) := by
    unfold S19.edgeTrace P368.edgePath
    rw [Path.trans_range, Path.symm_range, image_union, ← range_comp, ← range_comp]
    congr 1
    · exact congrArg range (funext fun t => P526.halfEdge_eq s a t)
    · exact congrArg range (funext fun t => P526.halfEdge_eq s _ t)
  rw [h, ← range_comp, ← range_comp]; rfl

theorem arc_flip (a : S19.FiniteDart n) :
    range (arc s T (edgeFlip _ a)) = range (arc s T a) := by
  rw [trace_eq, trace_eq]
  unfold S19.edgeTrace
  rw [P368.flip_flip, union_comm]

/-- The darts whose edge does not reach the pole. -/
abbrev Low := {a : S19.FiniteDart n // ∀ t, arc s T a t ≠ OnePoint.infty}

def value (x : Sphere) : ℂ := x.elim 0 id

theorem value_coe {x : Sphere} (h : x ≠ OnePoint.infty) : (OnePoint.some (value x) : Sphere) = x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

def low (a : Low s T) : C(I, ℂ) :=
  ⟨fun t => value (arc s T a.1 t), by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    have : (OnePoint.some : ℂ → Sphere) ∘ (fun t => value (arc s T a.1 t)) = arc s T a.1 :=
      funext fun t => value_coe (a.2 t)
    exact this ▸ arc_continuous s T a.1⟩

theorem low_coe (a : Low s T) (t : I) : (OnePoint.some (low s T a t) : Sphere) = arc s T a.1 t :=
  value_coe (a.2 t)

theorem low_eq {a b : Low s T} {t u : I} : low s T a t = low s T b u ↔
    P368.edgePath (rot s) a.1 t = P368.edgePath (rot s) b.1 u := by
  rw [← arc_eq s T, ← low_coe, ← low_coe]
  exact OnePoint.coe_injective.eq_iff.symm

theorem low_range (a : Low s T) :
    (OnePoint.some : ℂ → Sphere) '' range (low s T a) = T '' S19.edgeTrace s a.1 := by
  rw [← trace_eq, ← range_comp]
  exact congrArg range (funext fun t => low_coe s T a t)

def lowFlip (a : Low s T) : Low s T := ⟨edgeFlip _ a.1, fun t h => by
  have : arc s T (edgeFlip _ a.1) t ∈ range (arc s T a.1) := arc_flip s T a.1 ▸ mem_range_self t
  obtain ⟨u, hu⟩ := this
  exact a.2 u (hu.trans h)⟩

/-- The primal edges in the plane coordinate. -/
def net : Net (Low s T) (Edge (S19.size n)) where
  e := low s T
  f := lowFlip s T
  k a := a.1.1
  flip0 a := (low_eq s T).2 (by rw [Path.source, Path.target]; rfl)
  flip1 a := (low_eq s T).2 (by
    rw [Path.source, Path.target]
    change P368.V _ (edgeFlip _ (edgeFlip _ a.1)) = _
    rw [P368.flip_flip])
  kf a := rfl
  rf a := by
    apply OnePoint.coe_injective.image_injective
    rw [low_range, low_range, ← trace_eq, ← trace_eq]
    exact arc_flip s T a.1
  k_eq a b h := (same_edge h).imp Subtype.ext Subtype.ext
  inj a t u h := edgePath_inj _ a.1 t u ((low_eq s T).1 h)
  meet a b h t u he := ⟨edgePath_meet _ h ((low_eq s T).1 he),
    edgePath_meet _ (Ne.symm h) ((low_eq s T).1 he).symm⟩

theorem net_trace (E : Set (Low s T)) :
    (OnePoint.some : ℂ → Sphere) '' (net s T).tr E = ⋃ a ∈ E, T '' S19.edgeTrace s a.1 := by
  unfold Net.tr
  rw [image_iUnion₂]
  exact iUnion₂_congr fun a _ => low_range s T a

theorem origin_iff (a b : S19.FiniteDart n) :
    P368.V (rot s) a = P368.V (rot s) b ↔ S19.origin s a = S19.origin s b := by
  constructor
  · intro h
    have key : ∀ t t' : Flag (S19.size n), P368.Chain (rot s) (triangleCorner 0) t t' →
        S19.origin s t.1 = S19.origin s t'.1 := by
      intro t t' h
      induction h with
      | rel t t' h =>
        obtain ⟨i, hi, rfl⟩ := h
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi' with rfl | rfl | rfl
        · simp [barycentric, triangleCorner] at hi
        · obtain ⟨d, b⟩ := t
          cases b
          · exact (P526.origin_rotate (rot s) d).symm
          · have := P526.origin_rotate (rot s) ((rot s).symm d)
            rw [Equiv.apply_symm_apply] at this
            exact this
        · rfl
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    exact key _ _ (P368.chain_of_eq (rot s) h).2
  · intro h
    apply (P526.place s).injective
    rw [← P526.location_eq, ← P526.location_eq]
    unfold S19.location
    exact congrArg (fun c => ST4.uniformization (representative s.1).1 s.2
      (vertexPoint (representative s.1).1.val c)) h

theorem net_zero (a : Low s T) (b : Low s T) :
    (net s T).e a 0 = (net s T).e b 0 ↔ S19.origin s a.1 = S19.origin s b.1 := by
  refine (low_eq s T).trans ?_
  rw [Path.source, Path.source, origin_iff]

theorem net_one (a : Low s T) (b : Low s T) :
    (net s T).e a 1 = (net s T).e b 0 ↔
      S19.origin s (edgeFlip _ a.1) = S19.origin s b.1 := by
  refine (low_eq s T).trans ?_
  rw [Path.target, Path.source, origin_iff]

end CriticalFK.P1439
