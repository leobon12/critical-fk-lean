import CriticalFK.P266Uniform
import CriticalFK.P84Area

/-! P1315: which points of a flag surface coincide; the map between two flag surfaces which carries a
finite family of flags to another one with the same incidences. -/
noncomputable section
open Set Topology Relation
open scoped Classical
namespace CriticalFK.P1315
open ST1

variable {n m : ℕ+} (σ : Rotation n) (σ' : Rotation m)

theorem incl_iff {t t' : ST1.Flag n} {p q : ST1.Triangle} :
    flagInclusion σ t p = flagInclusion σ t' q ↔ EqvGen (FlagGluing σ) (t, p) (t', q) :=
  Quotient.eq (r := Relation.EqvGen.setoid (FlagGluing σ))

variable {σ}

theorem eqv_snd {x y : ST1.Flag n × ST1.Triangle} (h : EqvGen (FlagGluing σ) x y) : x.2 = y.2 := by
  induction h with
  | rel x y hr => obtain ⟨i, -, rfl⟩ := hr; rfl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem incl_snd {t t' : ST1.Flag n} {p q : ST1.Triangle}
    (h : flagInclusion σ t p = flagInclusion σ t' q) : p = q := eqv_snd ((incl_iff σ).1 h)

/-- Coincidence of two flags at a point depends only on the open cell of the point. -/
theorem incl_cell {t t' : ST1.Flag n} {p q : ST1.Triangle}
    (hpq : ∀ i, barycentric p i = 0 → barycentric q i = 0)
    (h : flagInclusion σ t p = flagInclusion σ t' p) : flagInclusion σ t q = flagInclusion σ t' q := by
  have key : ∀ x y : ST1.Flag n × ST1.Triangle, EqvGen (FlagGluing σ) x y → x.2 = p →
      EqvGen (FlagGluing σ) (x.1, q) (y.1, q) := by
    intro x y hxy
    induction hxy with
    | rel x y hr =>
      obtain ⟨i, hi, rfl⟩ := hr
      intro hx; exact .rel _ _ ⟨i, hpq i (hx ▸ hi), rfl⟩
    | refl x => exact fun _ => .refl _
    | symm x y hxy ih => exact fun hy => .symm _ _ (ih ((eqv_snd hxy).trans hy))
    | trans x y z hxy _ ih ih' => exact fun hx => .trans _ _ _ (ih hx) (ih' ((eqv_snd hxy).symm.trans hx))
  exact (incl_iff σ).2 (key _ _ ((incl_iff σ).1 h) rfl)

/-- Off the corners at most two flags meet, and they are neighbours. -/
theorem incl_regular {t t' : ST1.Flag n} {p : ST1.Triangle}
    (hp : ∀ i j, barycentric p i = 0 → barycentric p j = 0 → i = j)
    (h : flagInclusion σ t p = flagInclusion σ t' p) :
    t' = t ∨ ∃ i, barycentric p i = 0 ∧ t' = across σ i t := by
  have key : ∀ x y : ST1.Flag n × ST1.Triangle, EqvGen (FlagGluing σ) x y → x.2 = p →
      y.1 = x.1 ∨ ∃ i, barycentric p i = 0 ∧ y.1 = across σ i x.1 := by
    intro x y hxy
    induction hxy with
    | rel x y hr =>
      obtain ⟨i, hi, rfl⟩ := hr
      intro hx; exact Or.inr ⟨i, hx ▸ hi, rfl⟩
    | refl x => exact fun _ => Or.inl rfl
    | symm x y hxy ih =>
      intro hy
      rcases ih ((eqv_snd hxy).trans hy) with h | ⟨i, hi, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, hi, by rw [h, P70.across_involutive]⟩
    | trans x y z hxy _ ih ih' =>
      intro hx
      rcases ih hx with h | ⟨i, hi, h⟩ <;> rcases ih' ((eqv_snd hxy).symm.trans hx) with h' | ⟨j, hj, h'⟩
      · exact Or.inl (h'.trans h)
      · exact Or.inr ⟨j, hj, by rw [h', h]⟩
      · exact Or.inr ⟨i, hi, by rw [h', h]⟩
      · left; rw [h', h, hp j i hj hi, P70.across_involutive]
  exact key _ _ ((incl_iff σ).1 h) rfl

def center : ST1.Triangle := ⟨(1 / 3, 1 / 3), by norm_num [ST1.triangleSet]⟩

theorem center_pos (i : Fin 3) : barycentric center i ≠ 0 := by
  fin_cases i <;> norm_num [barycentric, center]

theorem center_iff {t t' : ST1.Flag n} :
    flagInclusion σ t center = flagInclusion σ t' center ↔ t = t' := by
  constructor
  · intro h
    rcases incl_regular (fun i _ hi => absurd hi (center_pos i)) h with h | ⟨i, hi, -⟩
    · exact h.symm
    · exact absurd hi (center_pos i)
  · rintro rfl; rfl

/-- A point with two vanishing coordinates is a corner. -/
theorem corner_of_two {p : ST1.Triangle} {i j : Fin 3} (hij : i ≠ j) (hi : barycentric p i = 0)
    (hj : barycentric p j = 0) : ∃ k, p = triangleCorner k := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  have key : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    fin_cases i <;> fin_cases j <;> simp [barycentric] at hi hj hij <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by simp [triangleCorner]⟩
  · exact ⟨1, by simp [triangleCorner]⟩
  · exact ⟨2, by simp [triangleCorner]⟩

theorem regular_of_notMem {t : ST1.Flag n} {p : ST1.Triangle} (h : flagInclusion σ t p ∉ conePoints σ)
    (i j : Fin 3) (hi : barycentric p i = 0) (hj : barycentric p j = 0) : i = j := by
  by_contra hij
  obtain ⟨k, rfl⟩ := corner_of_two hij hi hj
  exact h ⟨t, k, rfl⟩

theorem conePoints_countable : (conePoints σ).Countable := by
  have : conePoints σ = range fun x : ST1.Flag n × Fin 3 => flagInclusion σ x.1 (triangleCorner x.2) := by
    ext x; constructor
    · rintro ⟨t, i, rfl⟩; exact ⟨(t, i), rfl⟩
    · rintro ⟨⟨t, i⟩, rfl⟩; exact ⟨t, i, rfl⟩
  rw [this]; exact countable_range _

theorem exists_flag (x : FlagSphere σ) : ∃ t p, flagInclusion σ t p = x := by
  induction x using Quotient.inductionOn with
  | h x => exact ⟨x.1, x.2, rfl⟩

instance flag_t2 (σ : Rotation n) : T2Space (FlagSphere σ) := P70.flagSphere_t2 σ

theorem range_closed (t : ST1.Flag n) : IsClosed (range (flagInclusion σ t)) :=
  (isCompact_range (P84.inclusion_continuous σ t)).isClosed

/-! ### The map between two families -/

variable {J : Type}

def region (σ : Rotation n) (τ : J → ST1.Flag n) : Set (FlagSphere σ) := ⋃ j, range (flagInclusion σ (τ j))

def move (σ' : Rotation m) (τ : J → ST1.Flag n) (τ' : J → ST1.Flag m) (x : FlagSphere σ) : FlagSphere σ' :=
  if h : ∃ y : J × ST1.Triangle, flagInclusion σ (τ y.1) y.2 = x
  then flagInclusion σ' (τ' h.choose.1) h.choose.2 else
    flagInclusion σ' ((⟨0, m.pos⟩, false), false) center

variable {σ'} {τ : J → ST1.Flag n} {τ' : J → ST1.Flag m}

/-- The incidences of the first family hold in the second one. -/
def Keeps (σ : Rotation n) (σ' : Rotation m) (τ : J → ST1.Flag n) (τ' : J → ST1.Flag m) : Prop :=
  ∀ j k p, flagInclusion σ (τ j) p = flagInclusion σ (τ k) p →
    flagInclusion σ' (τ' j) p = flagInclusion σ' (τ' k) p

theorem move_apply (h : Keeps σ σ' τ τ') (j : J) (p : ST1.Triangle) :
    move σ' τ τ' (flagInclusion σ (τ j) p) = flagInclusion σ' (τ' j) p := by
  have hx : ∃ y : J × ST1.Triangle, flagInclusion σ (τ y.1) y.2 = flagInclusion σ (τ j) p := ⟨(j, p), rfl⟩
  unfold move
  rw [dite_eq_left hx]
  have h1 := hx.choose_spec
  have h2 := incl_snd h1
  rw [h2] at h1 ⊢
  exact h _ _ _ h1

theorem move_mem (h : Keeps σ σ' τ τ') {x : FlagSphere σ} (hx : x ∈ region σ τ) :
    move σ' τ τ' x ∈ region σ' τ' := by
  obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
  rw [move_apply h]; exact mem_iUnion.2 ⟨j, p, rfl⟩

theorem move_move (h : Keeps σ σ' τ τ') (h' : Keeps σ' σ τ' τ) {x : FlagSphere σ}
    (hx : x ∈ region σ τ) : move σ τ' τ (move σ' τ τ' x) = x := by
  obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
  rw [move_apply h, move_apply h']

theorem move_continuousOn [Finite J] (h : Keeps σ σ' τ τ') :
    ContinuousOn (move σ' τ τ') (region σ τ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let F : J × ST1.Triangle → region σ τ := fun y =>
    ⟨flagInclusion σ (τ y.1) y.2, mem_iUnion.2 ⟨y.1, y.2, rfl⟩⟩
  have hF : Continuous F := Continuous.subtype_mk
    (continuous_prod_of_discrete_left.2 fun j => P84.inclusion_continuous σ (τ j)) _
  have hs : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(j, p), rfl⟩
  have hq := hF.isClosedMap.isQuotientMap hF hs
  rw [hq.continuous_iff]
  have : (region σ τ).domRestrict (move σ' τ τ') ∘ F = fun y => flagInclusion σ' (τ' y.1) y.2 := by
    funext y; exact move_apply h y.1 y.2
  rw [this]
  exact continuous_prod_of_discrete_left.2 fun j => P84.inclusion_continuous σ' (τ' j)

/-- Neighbouring flags off the corners change orientation together. -/
theorem parity (h : Keeps σ σ' τ τ') (h' : Keeps σ' σ τ' τ) {j k : J} {p : ST1.Triangle}
    (hp : ∀ a b, barycentric p a = 0 → barycentric p b = 0 → a = b)
    (he : flagInclusion σ (τ j) p = flagInclusion σ (τ k) p) :
    ((τ j).2 = (τ' j).2 ↔ (τ k).2 = (τ' k).2) := by
  have e1 : τ j = τ k ↔ τ' j = τ' k := by
    rw [← center_iff (σ := σ), ← center_iff (σ := σ')]; exact ⟨h _ _ _, h' _ _ _⟩
  rcases incl_regular hp he with h1 | ⟨a, -, h1⟩
  · rw [h1, e1.1 h1.symm]
  · have hne : τ' j ≠ τ' k := fun h2 => P70.across_ne σ a (τ j) (by rw [← h1]; exact (e1.2 h2).symm)
    rcases incl_regular hp (h _ _ _ he) with h3 | ⟨b, -, h3⟩
    · exact absurd h3.symm hne
    · rw [h1, h3, P70.across_bit, P70.across_bit]
      cases (τ j).2 <;> cases (τ' j).2 <;> decide

end CriticalFK.P1315
