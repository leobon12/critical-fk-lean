import CriticalFK.P1647Chain

/-! P1647: what one consuming interface reads: single slots and runs of heights at the first state of its piece. Such an interface has a settled transport
from the labels of a sweep. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514
open P873 (IsCentral)

theorem zipIdx_unique {l : List ℕ} (hl : l.Nodup) {v b b' : ℕ} (h : (v, b) ∈ l.zipIdx) (h' : (v, b') ∈ l.zipIdx) : b = b' := by
  rw [List.mem_zipIdx_iff_getElem?] at h h'
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 hl).1 (h.trans h'.symm)

/-- Exactly one number for each label. -/
def One (T : List (ℕ × ℕ)) : Prop := ∀ v b b', (v, b) ∈ T → (v, b') ∈ T → b = b'

theorem One.filter {T : List (ℕ × ℕ)} (h : One T) (q : ℕ × ℕ → Bool) : One (T.filter q) :=
  fun v b b' h1 h2 => h v b b' (List.mem_filter.1 h1).1 (List.mem_filter.1 h2).1

theorem one_side {b : SlotFrame} (hb : b.Valid) (s : F14.Side) : One (sideLabels b s) := by
  intro v d d' h1 h2
  refine zipIdx_unique ?_ h1 h2
  refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h)
    exact active_side hb hk rfl
  · have h3 := (List.nodup_cons.1 hb).2
    rw [List.nodup_append] at h3
    cases s with
    | left => exact List.nodup_reverse.2 (List.nodup_append.1 h3.1).1
    | right => exact h3.2.1

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

/-- Orientation and signature of the transport settle. -/
abbrev Settled (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  Fixed fun j => (transportReversed (S j) (T j), transportSignature (S j) (T j) (transportReversed (S j) (T j)))

/-- What an interface reads: perhaps the active slot, two runs of heights on the side `s`, perhaps one more height, perhaps the target. -/
structure Items where
  act : Prop
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  lo' : ℕ → ℤ
  hi' : ℕ → ℤ
  top : ℕ → ℤ
  one : Prop
  at1 : ℕ → ℤ
  tgt : Prop

/-- The interface `T` consists of the items `I` at the state `z`. -/
def Items.Of (I : Items) (s : F14.Side) (j : ℕ) {k : ℕ+} {M : ST1.Decorated k} (z : PeelState M) (T : List (ℕ × ℕ)) : Prop :=
  I.top j = (z.frame.sideList s).length ∧ ∀ v b : ℕ, (v, b) ∈ T ↔ (I.act ∧ v = z.frame.active ∧ b = 0) ∨
    (∃ k : ℕ, (z.frame.sideList s)[k]? = some v ∧ ((I.lo j ≤ k ∧ (k : ℤ) < I.hi j) ∨ (I.lo' j ≤ k ∧ (k : ℤ) < I.hi' j)) ∧ (b : ℤ) = I.top j + -1 * k) ∨
    (I.one ∧ (∃ k : ℕ, (z.frame.sideList s)[k]? = some v ∧ (k : ℤ) = I.at1 j) ∧ b = 0) ∨ (I.tgt ∧ v = z.frame.target ∧ (b : ℤ) = I.top j + 1)

theorem items_fixed (Z : Setting p ω h m) {t : MosaicTime} (hl : Live p ω h m n t)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (I : Items) (s : F14.Side)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hT : ∀ᶠ j in atTop, One (T j))
    (k1 : KK p ω h m n I.lo) (k2 : KK p ω h m n I.hi) (k3 : KK p ω h m n I.lo') (k4 : KK p ω h m n I.hi') (k5 : KK p ω h m n I.top) (k6 : KK p ω h m n I.at1)
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → I.Of s j z (T j)) : Settled S T := by
  have C := cls Z n
  rcases hA with hA | A
  · refine Arcs3.fixed C (.inl rfl) hS hT (.none ?_)
    filter_upwards [hA, hl, hI] with j h1 ⟨c, z, h2, h0, h3⟩ h4 d b ⟨v, d', b', h5, h6, _, _⟩
    refine h1 z h3 v (List.mem_map.2 ⟨_, h5, rfl⟩) ((mem_boundary (valid_state h2 h0 h3)).2 ?_)
    rcases ((h4 z h3).2 v b').1 h6 with ⟨-, h, -⟩ | ⟨k, h, -⟩ | ⟨-, ⟨k, h, -⟩, -⟩ | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inl h)
  · obtain ⟨τ, hτ, a⟩ := A.side s
    have hτρ : τ * -1 = 1 ∨ τ * -1 = -1 := by rcases hτ with rfl | rfl <;> simp
    have iff : ∀ (q : Prop) {R : ℕ → ℤ → ℤ → Prop}, Arcs3 (KK p ω h m n) (τ * -1) R → Arcs3 (KK p ω h m n) (τ * -1) fun j d b => q ∧ R j d b := by
      intro q R hR
      by_cases hq : q
      · exact hR.congr (.of_forall fun j d b => by simp [hq])
      · exact .none (.of_forall fun j d b h => hq h.1)
    have run : ∀ {lo hi}, KK p ω h m n lo → KK p ω h m n hi → _ := fun {lo hi} h1 h2 => ((a.ge C h1).lt C h2).comp C (.inr rfl) hτ k5
    refine Arcs3.fixed C hτρ hS hT ((((iff I.act (A.act _ _ hτρ (C.const 0))).or ((run k1 k2).or (run k3 k4))).or
      ((iff I.one (a.point C hτρ hτ k6 (C.const 0))).or (iff I.tgt (A.tgt _ _ hτρ (C.addc k5 1))))).congr ?_)
    filter_upwards [hl, hI] with j ⟨c, z, h2, h0, h3⟩ h4 d b
    obtain ⟨ht, h4⟩ := h4 z h3
    simp only [AtS.iff h3]
    constructor
    · rintro ((⟨h5, ⟨d', h6, h7⟩, h8⟩ | ⟨k, ⟨⟨⟨q, v, d', rfl, h6, h7, h8⟩, h9⟩, h10⟩, h11⟩ | ⟨k, ⟨⟨⟨q, v, d', rfl, h6, h7, h8⟩, h9⟩, h10⟩, h11⟩) |
        ⟨h5, ⟨q, v, d', h9, h6, h7, h8⟩, h10⟩ | ⟨h5, ⟨d', h6, h7⟩, h8⟩)
      · exact ⟨_, d', 0, h7, (h4 _ _).2 (.inl ⟨h5, rfl, rfl⟩), h6, by simp [h8]⟩
      · have := (List.getElem?_eq_some_iff.1 h7).1
        exact ⟨v, d', (z.frame.sideList s).length - q, h8, (h4 _ _).2 (.inr (.inl ⟨q, h7, .inl ⟨h9, h10⟩, by omega⟩)), h6, by omega⟩
      · have := (List.getElem?_eq_some_iff.1 h7).1
        exact ⟨v, d', (z.frame.sideList s).length - q, h8, (h4 _ _).2 (.inr (.inl ⟨q, h7, .inr ⟨h9, h10⟩, by omega⟩)), h6, by omega⟩
      · exact ⟨v, d', 0, h8, (h4 _ _).2 (.inr (.inr (.inl ⟨h5, ⟨q, h7, h9⟩, rfl⟩))), h6, by simp [h10]⟩
      · exact ⟨_, d', (z.frame.sideList s).length + 1, h7, (h4 _ _).2 (.inr (.inr (.inr ⟨h5, rfl, by omega⟩))), h6, by omega⟩
    · rintro ⟨v, d', b', h5, h6, rfl, rfl⟩
      rcases (h4 v b').1 h6 with ⟨h7, rfl, rfl⟩ | ⟨k, h7, h8, h9⟩ | ⟨h7, ⟨k, h8, h9⟩, rfl⟩ | ⟨h7, rfl, h8⟩
      · exact .inl (.inl ⟨h7, ⟨d', rfl, h5⟩, rfl⟩)
      · rcases h8 with h8 | h8
        · exact .inl (.inr (.inl ⟨k, ⟨⟨⟨k, v, d', rfl, rfl, h7, h5⟩, h8.1⟩, h8.2⟩, h9⟩))
        · exact .inl (.inr (.inr ⟨k, ⟨⟨⟨k, v, d', rfl, rfl, h7, h5⟩, h8.1⟩, h8.2⟩, h9⟩))
      · exact .inr (.inl ⟨h7, ⟨k, v, d', h9, rfl, h8, h5⟩, rfl⟩)
      · exact .inr (.inr ⟨h7, ⟨d', rfl, h5⟩, h8⟩)

/-- A fresh terminal at the start reads the rim. -/
theorem rim_fixed (Z : Setting p ω h m) (hA : Apart p ω h m S n .start ∨ RimOK p ω h m S n)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hI : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n 0 = some z ∧ T j = z.disk.boundary.zipIdx) : Settled S T := by
  have C := cls Z n
  have hT : ∀ᶠ j in atTop, One (T j) := by
    filter_upwards [hI] with j ⟨c, z, h1, h2, h3, h4⟩
    rw [h4]
    exact fun v b b' a a' => zipIdx_unique (P656.boundary_nodup _ (valid_state h1 h2 h3).1) a a'
  rcases hA with hA | A
  · refine Arcs3.fixed C (.inl rfl) hS hT (.none ?_)
    filter_upwards [hA, hI] with j h1 ⟨c, z, h2, h3, h4, h5⟩ d b ⟨v, d', b', h6, h7, _, _⟩
    rw [h5] at h7
    exact h1 z h4 v (List.mem_map.2 ⟨_, h6, rfl⟩) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h7))
  · obtain ⟨τ, hτ, a⟩ := A.rim
    have := a.comp C (.inl rfl) hτ (C.const 0)
    rw [mul_one] at this
    refine Arcs3.fixed C hτ hS hT (this.congr ?_)
    filter_upwards [hI] with j ⟨c, z, h2, h3, h4, h5⟩ d b
    obtain ⟨z', R, h6⟩ := rim_of h2 h3
    cases h4.symm.trans R.state
    rw [h5, h6]
    constructor
    · rintro ⟨k, ⟨c', h7, q, v, e, rfl, rfl, h8, h9⟩, rfl⟩
      cases h2.symm.trans h7
      exact ⟨v, e, q, h9, List.mem_zipIdx_iff_getElem?.2 h8, rfl, by simp⟩
    · rintro ⟨v, e, q, h9, h8, rfl, rfl⟩
      exact ⟨q, ⟨c, h2, q, v, e, rfl, rfl, List.mem_zipIdx_iff_getElem?.1 h8, h9⟩, by simp⟩

end CriticalFK.P1647
