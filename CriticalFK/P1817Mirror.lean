import CriticalFK.P72Dual
import CriticalFK.P192Relabel
import CriticalFK.S48DefsLevel

/-! P1817: duality on the flags. A `Mirror` from `x` to `y` is a bijection of the flags which exchanges the corners v and f
and the bits. It gives homeomorphisms of the flag spheres: one for every homeomorphism of the triangle which exchanges the
sides 0 and 2. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P1817
open ST1

variable {n : ℕ+}

structure Mirror (x y : Decorated n) where
  Q : ST1.Flag n ≃ ST1.Flag n
  bit : ∀ t, (Q t).2 = !t.2
  zero : ∀ t, Q (across x.1.val 0 t) = across y.1.val 2 (Q t)
  one : ∀ t, Q (across x.1.val 1 t) = across y.1.val 1 (Q t)
  two : ∀ t, Q (across x.1.val 2 t) = across y.1.val 0 (Q t)
  occ : ∀ t, (Q t).1.1 ∈ y.2 ↔ t.1.1 ∉ x.2

/-- The flags of the dual map. -/
def dualFlag (n : ℕ+) : ST1.Flag n ≃ ST1.Flag n where
  toFun t := (if t.2 then edgeFlip n t.1 else t.1, !t.2)
  invFun t := (if t.2 then t.1 else edgeFlip n t.1, !t.2)
  left_inv := by rintro ⟨d, b⟩; cases b <;> simp [P72.flip_flip]
  right_inv := by rintro ⟨d, b⟩; cases b <;> simp [P72.flip_flip]

theorem mirror_dual (x : Decorated n) : Nonempty (Mirror x (P72.dualMap x)) := by
  have hi : ∀ d, (faceRotation x.1.val).symm d = edgeFlip n (x.1.val d) := fun d => by
    rw [Equiv.symm_apply_eq, P72.face_apply, P72.flip_flip, Equiv.symm_apply_apply]
  refine ⟨⟨dualFlag n, fun t => rfl, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨d, b⟩
    rw [P70.across_zero, P70.across_two]
    cases b <;> simp [dualFlag, P72.flip_flip]
  · rintro ⟨d, b⟩
    rw [P70.across_one, P70.across_one]
    cases b
    · simpa [dualFlag] using (show edgeFlip n (x.1.val d) = (P72.dualMap x).1.val.symm d from (hi d).symm)
    · simp [dualFlag, P72.dualMap, P72.face_apply, P72.flip_flip]
  · rintro ⟨d, b⟩
    rw [P70.across_zero, P70.across_two]
    cases b <;> simp [dualFlag, P72.flip_flip]
  · rintro ⟨d, b⟩
    change _ ∈ x.2ᶜ ↔ _
    cases b <;> simp [dualFlag, P70.edgeFlip_apply]

/-- Relabelling of the target. -/
theorem Mirror.relabel {x y z : Decorated n} (m : Mirror x y) (h : Isom y z) : Nonempty (Mirror x z) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  let r : P70.MapRelabelling y z := ⟨p, h1, h2, h3, h4⟩
  refine ⟨⟨m.Q.trans r.flags, fun t => m.bit t, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩⟩
  · exact (congrArg r.flags (m.zero t)).trans (r.across_map 2 _)
  · exact (congrArg r.flags (m.one t)).trans (r.across_map 1 _)
  · exact (congrArg r.flags (m.two t)).trans (r.across_map 0 _)
  · exact (h4 _).symm.trans (m.occ t)

variable {x y : Decorated n} (m : Mirror x y)

/-- The mirror backwards. -/
def Mirror.back : Mirror y x where
  Q := m.Q.symm
  bit t := by obtain ⟨t, rfl⟩ := m.Q.surjective t; simp [m.bit]
  zero t := by obtain ⟨t, rfl⟩ := m.Q.surjective t; rw [← m.two]; simp
  one t := by obtain ⟨t, rfl⟩ := m.Q.surjective t; rw [← m.one]; simp
  two t := by obtain ⟨t, rfl⟩ := m.Q.surjective t; rw [← m.zero]; simp
  occ t := by obtain ⟨t, rfl⟩ := m.Q.surjective t; rw [m.occ]; simp

/-- A map of the triangle which exchanges the sides 0 and 2. -/
def Swaps (g : Triangle → Triangle) : Prop :=
  ∀ p, (barycentric p 0 = 0 → barycentric (g p) 2 = 0) ∧ (barycentric p 1 = 0 → barycentric (g p) 1 = 0) ∧
    (barycentric p 2 = 0 → barycentric (g p) 0 = 0)

theorem Mirror.glue {g : Triangle → Triangle} (hg : Swaps g) (a b : ST1.Flag n × Triangle)
    (h : Relation.EqvGen (FlagGluing x.1.val) a b) :
    Relation.EqvGen (FlagGluing y.1.val) (m.Q a.1, g a.2) (m.Q b.1, g b.2) := by
  induction h with
  | rel a b h =>
    obtain ⟨i, hi, rfl⟩ := h
    fin_cases i
    · exact .rel _ _ ⟨2, (hg _).1 hi, by simp only [← m.zero]; rfl⟩
    · exact .rel _ _ ⟨1, (hg _).2.1 hi, by simp only [← m.one]; rfl⟩
    · exact .rel _ _ ⟨0, (hg _).2.2 hi, by simp only [← m.two]; rfl⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem glue_continuous (R : ST1.Flag n ≃ ST1.Flag n) {g : Triangle → Triangle} (hg : Continuous g) :
    Continuous (fun a : ST1.Flag n × Triangle => (R a.1, g a.2)) :=
  ((continuous_of_discreteTopology (f := R)).comp continuous_fst).prodMk (hg.comp continuous_snd)

/-- The homeomorphism of the flag spheres. -/
def Mirror.lift (g : Triangle ≃ₜ Triangle) (hg : Swaps g) (hg' : Swaps g.symm) : FlagSphere x.1.val ≃ₜ FlagSphere y.1.val where
  toFun := Quotient.map (fun a => (m.Q a.1, g a.2)) (fun a b h => m.glue hg a b h)
  invFun := Quotient.map (fun a => (m.Q.symm a.1, g.symm a.2)) (fun a b h => m.back.glue hg' a b h)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk _) (by simp)
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk _) (by simp)
  continuous_toFun := (glue_continuous m.Q g.continuous).quotient_map' (fun a b h => m.glue hg a b h)
  continuous_invFun := (glue_continuous m.Q.symm g.symm.continuous).quotient_map' (fun a b h => m.back.glue hg' a b h)

theorem Mirror.lift_apply (g : Triangle ≃ₜ Triangle) (hg : Swaps g) (hg' : Swaps g.symm) (t : ST1.Flag n) (p : Triangle) :
    m.lift g hg hg' (flagInclusion x.1.val t p) = flagInclusion y.1.val (m.Q t) (g p) := rfl

/-- The reflection of the triangle. -/
def turn (p : Triangle) : Triangle := ⟨(p.val.1, 1 - p.val.1 - p.val.2), by
  obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
  change 0 ≤ a ∧ 0 ≤ 1 - a - b ∧ a + (1 - a - b) ≤ 1
  dsimp at h1 h2 h3
  refine ⟨h1, by linarith, by linarith⟩⟩

theorem turn_turn (p : Triangle) : turn (turn p) = p := by
  apply Subtype.ext
  change (p.val.1, 1 - p.val.1 - (1 - p.val.1 - p.val.2)) = p.val
  exact Prod.ext rfl (by simp)

theorem turn_continuous : Continuous turn := by unfold turn; fun_prop

def turnHomeo : Triangle ≃ₜ Triangle := ⟨⟨turn, turn, turn_turn, turn_turn⟩, turn_continuous, turn_continuous⟩

theorem turn_swaps : Swaps turn := by
  intro p
  refine ⟨fun h => h, fun h => h, fun h => ?_⟩
  change 1 - p.val.1 - (1 - p.val.1 - p.val.2) = 0
  change p.val.2 = 0 at h
  linarith

theorem bend_swaps : Swaps S48.swapCorners := fun p =>
  ⟨fun h => (S48.swapCorners_edges p).2.1.2 h, fun h => (S48.swapCorners_edges p).1.2 h, fun h => (S48.swapCorners_edges p).2.2.2 h⟩

/-- The conformal map onto the dual. -/
def Mirror.conf : FlagSphere x.1.val ≃ₜ FlagSphere y.1.val := m.lift turnHomeo turn_swaps turn_swaps

/-- The map onto the dual which carries interfaces to interfaces. -/
def Mirror.bend : FlagSphere x.1.val ≃ₜ FlagSphere y.1.val := m.lift S48.swapCornersHomeomorph bend_swaps bend_swaps

theorem Mirror.conf_apply (t : ST1.Flag n) (p : Triangle) :
    m.conf (flagInclusion x.1.val t p) = flagInclusion y.1.val (m.Q t) (turn p) := rfl

theorem Mirror.bend_apply (t : ST1.Flag n) (p : Triangle) :
    m.bend (flagInclusion x.1.val t p) = flagInclusion y.1.val (m.Q t) (S48.swapCorners p) := rfl

/-- Both maps send a point into the same flag, read in the source. -/
theorem Mirror.same_flag (z : FlagSphere x.1.val) : ∃ t p q, z = flagInclusion x.1.val t p ∧
    m.conf.symm (m.bend z) = flagInclusion x.1.val t q := by
  induction z using Quotient.inductionOn with
  | h a =>
    refine ⟨a.1, a.2, turn (S48.swapCorners a.2), rfl, ?_⟩
    rw [Homeomorph.symm_apply_eq]
    refine Eq.trans ?_ (m.conf_apply _ _).symm
    rw [turn_turn]; rfl

/-! The interfaces. -/

theorem Mirror.adj {t u : ST1.Flag n} (h : (interfaceGraph x.1.val x.2).Adj t u) :
    (interfaceGraph y.1.val y.2).Adj (m.Q t) (m.Q u) := by
  have key : ∀ t u, (across x.1.val 1 t = u ∨ across x.1.val (if t.1.1 ∈ x.2 then 0 else 2) t = u) →
      (across y.1.val 1 (m.Q t) = m.Q u ∨ across y.1.val (if (m.Q t).1.1 ∈ y.2 then 0 else 2) (m.Q t) = m.Q u) := by
    rintro t u (rfl | rfl)
    · exact Or.inl (m.one t).symm
    · right
      by_cases ht : t.1.1 ∈ x.2
      · rw [ite_eq_left ht, ite_eq_right fun h => (m.occ t).1 h ht, m.zero]
      · rw [ite_eq_right ht, ite_eq_left ((m.occ t).2 ht), m.two]
  exact ⟨fun e => h.1 (m.Q.injective e), h.2.imp (key _ _) (key _ _)⟩

def Mirror.graph : interfaceGraph x.1.val x.2 ≃g interfaceGraph y.1.val y.2 where
  toEquiv := m.Q
  map_rel_iff' {t u} := ⟨fun h => by simpa [Mirror.back] using m.back.adj h, m.adj⟩

def Mirror.loops : Interface x.1.val x.2 ≃ Interface y.1.val y.2 := m.graph.connectedComponentEquiv

theorem Mirror.loops_mk (t : ST1.Flag n) : m.loops ((interfaceGraph x.1.val x.2).connectedComponentMk t) =
    (interfaceGraph y.1.val y.2).connectedComponentMk (m.Q t) := rfl

theorem Mirror.loops_iff (t : ST1.Flag n) (c : Interface x.1.val x.2) :
    (interfaceGraph y.1.val y.2).connectedComponentMk (m.Q t) = m.loops c ↔
      (interfaceGraph x.1.val x.2).connectedComponentMk t = c := by
  rw [← m.loops_mk, m.loops.injective.eq_iff]

theorem Mirror.trace (c : Interface x.1.val x.2) :
    m.bend '' interfaceTrace x.1.val x.2 c = interfaceTrace y.1.val y.2 (m.loops c) := by
  have hs : ∀ t s, S48.swapCorners (segmentPoint x.2 t s) = segmentPoint y.2 (m.Q t) s := fun t s =>
    S48.swapCorners_segment t (m.Q t) (by rw [m.occ, not_not]) s
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, s, rfl⟩, rfl⟩
    exact ⟨m.Q t, (m.loops_iff t c).2 ht, s, by rw [m.bend_apply, hs]⟩
  · rintro ⟨u, hu, s, rfl⟩
    obtain ⟨t, rfl⟩ := m.Q.surjective u
    exact ⟨_, ⟨t, (m.loops_iff t c).1 hu, s, rfl⟩, by rw [m.bend_apply, hs]⟩

theorem Mirror.blue (c : Interface x.1.val x.2) :
    S03.bluePerimeter y (m.loops c) = S03.redPerimeter x c := by
  unfold S03.bluePerimeter S03.redPerimeter
  congr 1
  refine (Finset.card_bij (fun t _ => m.Q t) (fun t ht => ?_) (fun _ _ _ _ h => m.Q.injective h) fun u hu => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨(m.loops_iff t c).2 ht.1, (m.occ t).2 ht.2⟩
  · obtain ⟨t, rfl⟩ := m.Q.surjective u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨t, by simpa using ⟨(m.loops_iff t c).1 hu.1, (m.occ t).1 hu.2⟩, rfl⟩

theorem Mirror.red (c : Interface x.1.val x.2) :
    S03.redPerimeter y (m.loops c) = S03.bluePerimeter x c := by
  unfold S03.bluePerimeter S03.redPerimeter
  congr 1
  refine (Finset.card_bij (fun t _ => m.Q t) (fun t ht => ?_) (fun _ _ _ _ h => m.Q.injective h) fun u hu => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨(m.loops_iff t c).2 ht.1, fun h => (m.occ t).1 h ht.2⟩
  · obtain ⟨t, rfl⟩ := m.Q.surjective u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨t, by simpa using ⟨(m.loops_iff t c).1 hu.1, by_contra fun h => hu.2 ((m.occ t).2 h)⟩, rfl⟩

end CriticalFK.P1817
