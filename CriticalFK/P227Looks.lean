import CriticalFK.P227Offset
import CriticalFK.P227Patterns

/-! P227: the pictures of a caller in finitely many small balls. A caller which is inside none of the larger balls
shows one of finitely many pictures; two callers with the same pictures agree in the union of the small balls. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11

theorem closed_cut {F V : Set ℂ} (hF : IsClosed F) : closure (F ∩ V) ∩ V = F ∩ V :=
  Subset.antisymm (fun _ hx => ⟨hF.closure_eq.subset (closure_mono inter_subset_left hx.1), hx.2⟩) fun _ hx => ⟨subset_closure hx, hx.2⟩

theorem cut_eq {F F' V V₁ : Set ℂ} (hF : IsClosed F) (hF' : IsClosed F') (h : closure (F ∩ V) = closure (F' ∩ V)) (h1 : V₁ ⊆ V) :
    F ∩ V₁ = F' ∩ V₁ := by
  have e : F ∩ V = F' ∩ V := by rw [← closed_cut hF, h, closed_cut hF']
  rw [← inter_eq_self_of_subset_right h1, ← inter_assoc, ← inter_assoc, e]

theorem stage_closed (C : UnroutedCaller) (k : Fin 2) : IsClosed (stageTrace C k) := isClosed_closure

theorem pattern_ext {p q : CellPattern} (h1 : p.domain = q.domain) (h2 : p.rim = q.rim) (h3 : p.layers = q.layers) (h4 : p.grouping = q.grouping)
    (h5 : p.side = q.side) (h6 : p.kind = q.kind) (h7 : p.relativeDepth = q.relativeDepth) : p = q := by
  cases p; cases q; simp only at h1 h2 h3 h4 h5 h6 h7; subst h1 h2 h3 h4 h5 h6 h7; rfl

theorem no_depth (C : UnroutedCaller) (V : Window) : (restrictCaller C V []).relativeDepth = [] := by
  rfl

/-- A pattern determines the pattern in a smaller window. -/
theorem restrict_smaller {C C' : UnroutedCaller} {V V₁ : Window} {o o' : DepthOrigins} (h1 : V₁ ≤ V) (h : restrictCaller C V o = restrictCaller C' V o') :
    restrictCaller C V₁ [] = restrictCaller C' V₁ [] := by
  have hV : points V₁ ⊆ points V := h1
  have hD : points C.node.domain ∩ points V = points C'.node.domain ∩ points V := by
    have h1 := congrArg (fun p : CellPattern => points p.domain) h
    have e : ∀ B : UnroutedCaller, ∀ q, points (restrictCaller B V q).domain = points B.node.domain ∩ points V :=
      fun B q => (B.node.domain.isOpen.inter V.isOpen).interior_eq
    simpa only [e] using h1
  have hD1 : points C.node.domain ∩ points V₁ = points C'.node.domain ∩ points V₁ := by
    rw [← inter_eq_self_of_subset_right hV, ← inter_assoc, ← inter_assoc, hD]
  have hr : closure (frontier (points C.node.domain) ∩ points V) = closure (frontier (points C'.node.domain) ∩ points V) :=
    congrArg (fun p : CellPattern => p.rim.trace) h
  have hr1 := cut_eq isClosed_frontier isClosed_frontier hr hV
  have hL : ∀ k, localLayer C V k = localLayer C' V k := fun k => congrFun (congrArg CellPattern.layers h) k
  have hT : ∀ k, stageTrace C k ∩ points V = stageTrace C' k ∩ points V := fun k =>
    cut_eq (stage_closed C k) (stage_closed C' k) (congrArg Layer.trace (hL k)) subset_rfl
  have hT1 : ∀ k, stageTrace C k ∩ points V₁ = stageTrace C' k ∩ points V₁ := fun k =>
    cut_eq (stage_closed C k) (stage_closed C' k) (congrArg Layer.trace (hL k)) hV
  have hG : componentGrouping C V = componentGrouping C' V := congrArg CellPattern.grouping h
  have mT : ∀ k z, z ∈ points V → (z ∈ stageTrace C k ↔ z ∈ stageTrace C' k) := fun k z hz =>
    ⟨fun hh => ((hT k).subset ⟨hh, hz⟩).1, fun hh => ((hT k).superset ⟨hh, hz⟩).1⟩
  have mD : ∀ z, z ∈ points V → (z ∈ points C.node.domain ↔ z ∈ points C'.node.domain) := fun z hz =>
    ⟨fun hh => (hD.subset ⟨hh, hz⟩).1, fun hh => (hD.superset ⟨hh, hz⟩).1⟩
  have e1 : (restrictCaller C V₁ []).domain = (restrictCaller C' V₁ []).domain := by
    show win _ = win _; rw [hD1]
  have e2 : (restrictCaller C V₁ []).rim = (restrictCaller C' V₁ []).rim := by
    show (⟨⟨closure _, _⟩, _⟩ : Layer) = ⟨⟨closure _, _⟩, _⟩
    simp only [hr1]
  have e3 : localLayer C V₁ = localLayer C' V₁ := by
    funext k
    unfold localLayer
    congr 1
    · simp only [hT1 k]
    · funext n
      by_cases hn : rationalPoint n ∈ (points V₁ ∩ points C.node.domain) \ stageTrace C k
      · have hnV := hV hn.1.1
        have hn' : rationalPoint n ∈ (points V₁ ∩ points C'.node.domain) \ stageTrace C' k :=
          ⟨⟨hn.1.1, (mD _ hnV).1 hn.1.2⟩, fun hh => hn.2 ((mT k _ hnV).2 hh)⟩
        rw [ite_eq_left hn, ite_eq_left hn']
        have := congrFun (congrArg Layer.label (hL k)) n
        change (if _ then _ else _) = if _ then _ else _ at this
        rwa [ite_eq_left ⟨⟨hnV, hn.1.2⟩, hn.2⟩, ite_eq_left ⟨⟨hnV, hn'.1.2⟩, hn'.2⟩] at this
      · have hn' : ¬ rationalPoint n ∈ (points V₁ ∩ points C'.node.domain) \ stageTrace C' k := fun hh =>
          hn ⟨⟨hh.1.1, (mD _ (hV hh.1.1)).2 hh.1.2⟩, fun h2 => hh.2 ((mT k _ (hV hh.1.1)).1 h2)⟩
        rw [ite_eq_right hn, ite_eq_right hn']
  have e4 : componentGrouping C V₁ = componentGrouping C' V₁ := by
    funext k i j
    have h2 := decide_eq_decide.1 (congrFun (congrFun (congrFun hG k) i) j)
    refine decide_eq_decide.2 ⟨fun hh => ?_, fun hh => ?_⟩
    · have := h2.1 ⟨⟨hV hh.1.1, hh.1.2⟩, ⟨hV hh.2.1.1, hh.2.1.2⟩, hh.2.2⟩
      exact ⟨⟨hh.1.1, this.1.2⟩, ⟨hh.2.1.1, this.2.1.2⟩, this.2.2⟩
    · have := h2.2 ⟨⟨hV hh.1.1, hh.1.2⟩, ⟨hV hh.2.1.1, hh.2.1.2⟩, hh.2.2⟩
      exact ⟨⟨hh.1.1, this.1.2⟩, ⟨hh.2.1.1, this.2.1.2⟩, this.2.2⟩
  have e5 : C.interiorSide = C'.interiorSide := congrArg CellPattern.side h
  have e6 : C.kind = C'.kind := congrArg CellPattern.kind h
  exact pattern_ext e1 e2 e3 e4 e5 e6 ((no_depth C V₁).trans (no_depth C' V₁).symm)

/-- The picture of a caller in the small ball B; O is the window of P6.11 around B. -/
def look (C : UnroutedCaller) (B O B' : Window) : Option (Option CellPattern) :=
  if CrossingCaller C (points O) (points B') then some (some (restrictCaller C B []))
  else if (points C.node.domain ∩ points B).Nonempty then some none else none

/-- Two callers agree in B. -/
structure Agrees (C C' : UnroutedCaller) (B : Window) : Prop where
  dom : points C.node.domain ∩ points B = points C'.node.domain ∩ points B
  lay : (hl C).trace ∩ points B = (hl C').trace ∩ points B
  pat : ((hl C).trace ∩ points B).Nonempty → restrictCaller C B [] = restrictCaller C' B []

theorem look_free {C : UnroutedCaller} {B O B' : Window} (hBO : B ≤ O) (hc : IsPreconnected (points B)) (f : Fine B C.node.domain C.node.mean C.node.field)
    (hbig : ¬ closure (points C.node.domain) ⊆ points B') (h : ¬ CrossingCaller C (points O) (points B')) :
    ((points C.node.domain ∩ points B).Nonempty → points B ⊆ points C.node.domain) ∧ (hl C).trace ∩ points B = ∅ := by
  have hBO' : points B ⊆ points O := hBO
  by_cases hD : (points C.node.domain ∩ points B).Nonempty
  · have h0 : ¬ ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩ points O).Nonempty := fun hh =>
      h ⟨hh, hD.mono (inter_subset_inter_right _ hBO'), hbig⟩
    have h1 : Disjoint (frontier (points C.node.domain)) (points B) := disjoint_left.2 fun z hz hzB => h0 ⟨z, Or.inl (Or.inl hz), hBO' hzB⟩
    refine ⟨fun _ => ?_, ?_⟩
    · rw [inter_comm] at hD
      refine hc.subset_left_of_subset_union C.node.domain.isOpen isClosed_closure.isOpen_compl
        (disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) (fun z hz => ?_) hD
      by_cases hzc : z ∈ closure (points C.node.domain)
      · by_contra hn
        rw [mem_union, not_or] at hn
        exact disjoint_left.1 h1 ⟨hzc, fun hh => hn.1 (interior_subset hh)⟩ hz
      · exact Or.inr hzc
    · refine eq_empty_iff_forall_notMem.2 fun z hz => h0 ⟨z, Or.inl (Or.inr ?_), hBO' hz.2⟩
      rw [stage_zero f.1.1]; exact hz.1
  · refine ⟨fun hh => absurd hh hD, eq_empty_iff_forall_notMem.2 fun z hz => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (f.1.2.1 hz.1) _ B.isOpen hz.2
    exact hD ⟨y, hy2, hy1⟩

theorem look_agree {C C' : UnroutedCaller} {B O B' : Window} (hBO : B ≤ O) (hc : IsPreconnected (points B))
    (f : Fine B C.node.domain C.node.mean C.node.field) (f' : Fine B C'.node.domain C'.node.mean C'.node.field)
    (hbig : ¬ closure (points C.node.domain) ⊆ points B') (hbig' : ¬ closure (points C'.node.domain) ⊆ points B')
    (h : look C B O B' = look C' B O B') : Agrees C C' B := by
  unfold look at h
  by_cases h1 : CrossingCaller C (points O) (points B') <;> by_cases h2 : CrossingCaller C' (points O) (points B')
  · rw [ite_eq_left h1, ite_eq_left h2] at h
    have h3 := Option.some.inj (Option.some.inj h)
    obtain ⟨p1, p2, -⟩ := pattern_read f f' h3
    exact ⟨p1, p2, fun _ => h3⟩
  · rw [ite_eq_left h1, ite_eq_right h2] at h
    split_ifs at h <;> simp at h
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    split_ifs at h <;> simp at h
  · rw [ite_eq_right h1, ite_eq_right h2] at h
    obtain ⟨a1, a2⟩ := look_free hBO hc f hbig h1
    obtain ⟨b1, b2⟩ := look_free hBO hc f' hbig' h2
    refine ⟨?_, by rw [a2, b2], fun hh => absurd (a2 ▸ hh) (by simp)⟩
    by_cases k : (points C.node.domain ∩ points B).Nonempty <;> by_cases k' : (points C'.node.domain ∩ points B).Nonempty
    · rw [inter_eq_self_of_subset_right (a1 k), inter_eq_self_of_subset_right (b1 k')]
    · rw [ite_eq_left k, ite_eq_right k'] at h; simp at h
    · rw [ite_eq_right k, ite_eq_left k'] at h; simp at h
    · rw [not_nonempty_iff_eq_empty.1 k, not_nonempty_iff_eq_empty.1 k']

theorem finite_of_key {ι K S : Type*} {I : Set ι} {k : ι → K} {f : ι → S} (h : (k '' I).Finite)
    (hf : ∀ i ∈ I, ∀ j ∈ I, k i = k j → f i = f j) : (f '' I).Finite := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have : Nonempty ι := ⟨i₀⟩
  choose! g hg using fun (x : K) (hx : x ∈ k '' I) => hx
  refine (h.image fun x => f (g x)).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  have h1 := hg (k i) ⟨i, hi, rfl⟩
  exact ⟨k i, ⟨i, hi, rfl⟩, hf _ h1.1 _ hi h1.2⟩

/-- Finitely many pictures in one ball. -/
theorem look_finite {d : DepthReader} {J : ExtensionArray} {roots : ℕ → ℕ} {K : Set ℂ} {B B' : Window} (h : FiniteCallerPatterns d J roots K B') (hBK : points B ⊆ K) :
    ∃ O : Window, B ≤ O ∧ O ≤ B' ∧ {r | ∃ s C, CanonicalCaller d (J s) (roots s) C ∧ r = look C B O B'}.Finite := by
  obtain ⟨O, h1, h2, o, -, l, hl⟩ := h
  have hBO : B ≤ O := fun z hz => h1 (hBK hz)
  refine ⟨O, hBO, fun z hz => h2 (subset_closure hz), ?_⟩
  let I : Set (ℕ × UnroutedCaller) := {x | CanonicalCaller d (J x.1) (roots x.1) x.2 ∧ CrossingCaller x.2 (points O) (points B')}
  have h3 : ((fun x : ℕ × UnroutedCaller => restrictCaller x.2 B []) '' I).Finite :=
    finite_of_key (k := fun x : ℕ × UnroutedCaller => restrictCaller x.2 O (o x.1)) (l.finite_toSet.subset (by rintro _ ⟨x, hx, rfl⟩; exact hl _ _ hx.1 hx.2))
      fun i _ j _ hij => restrict_smaller hBO hij
  refine (((h3.image fun P => some (some P)).insert (some none)).insert none).subset ?_
  rintro _ ⟨s, C, hC, rfl⟩
  unfold look
  split_ifs with k1 k2
  · exact Or.inr (Or.inr ⟨_, ⟨(s, C), ⟨hC, k1⟩, rfl⟩, rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

end CriticalFK.P227
#print axioms CriticalFK.P227.restrict_smaller
#print axioms CriticalFK.P227.look_agree
#print axioms CriticalFK.P227.look_finite
