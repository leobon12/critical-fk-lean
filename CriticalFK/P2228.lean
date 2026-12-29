import CriticalFK.P2228Use
import CriticalFK.P2132Plan

/-! P2228: **`P2132.Gap5`**: at almost every sample of a stable chart two lines of one direction between one output port and one side of one consumer are equal
or at least ρ P apart. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2228
open I01 P1856 P2051 P2132 P1338

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- One creating port and one consumer. -/
theorem pair_sep (G : Good p ω h m) (i k i' y : ℕ) {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ σ w w', Wl p ω h m i k i' r' y j σ w → Wl p ω h m i k i' r' y j σ w' → w ≠ w' → ρ * p.scale j ≤ |(w : ℝ) - w'| := by
  have E := G.env
  have empty : (∀ᶠ j in atTop, ∀ σ w, ¬ Wl p ω h m i k i' r' y j σ w) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ σ w w', Wl p ω h m i k i' r' y j σ w →
      Wl p ω h m i k i' r' y j σ w' → w ≠ w' → ρ * p.scale j ≤ |(w : ℝ) - w'| := fun h =>
    ⟨1, one_pos, h.mono fun j hj σ w _ hw => (hj σ w hw).elim⟩
  have here : ∀ {n}, P1514.Named (mosaicRequests h) n → P1645.Here p ω n := fun hn => (P1647.trace_pos E hn).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  cases hi : (mosaicRequests h)[i]? with
  | none =>
    refine empty (.of_forall fun j σ w ⟨y', rev, z, _, hz, _⟩ => ?_)
    obtain ⟨v, a, b, h1, -⟩ := P1684.mem_values.1 hz
    simp only [chartInterface, P865.pieces_get, P865.pieceAt, hi, Option.map_none] at h1
    exact List.not_mem_nil h1
  | some r =>
    cases r' with
    | sweep n t u => exact (sweep_frm G hi hi').sep G (here (P1514.named_of_occurs (P1514.occurs_of hi' (by rintro ⟨_, _, h⟩; cases h))))
    | terminal n t => exact (terminal_frm G hi hi').sep G (here (P1514.named_of_occurs (P1514.occurs_of hi' (by rintro ⟨_, _, h⟩; cases h))))
    | _ => exact empty (.of_forall fun j σ w ⟨_, _, _, _, _, h⟩ => h)

/-- A line of the scene is a line of one creating port and one consumer. -/
theorem wl_of {C : Case} {j : ℕ} {s : C.Ω × MosaicMarks} {k y : ℕ} {q : ℕ × ℕ} {σ w : ℤ} (hl : Line (C.scene j s) k y q σ w) :
    k < (C.c.groups.getD C.b.val []).length ∧ q.1 < (C.c.groups.getD C.b.val []).length ∧ y < 2 ∧ q.2 < 2 ∧
      ∃ r', (mosaicRequests C.c.key.requests)[(C.c.groups.getD C.b.val []).getD k 0]? = some r' ∧
        Wl C.x.primary s.1 C.c.key.requests s.2 ((C.c.groups.getD C.b.val []).getD q.1 0) q.2 ((C.c.groups.getD C.b.val []).getD k 0) r' y j σ w := by
  obtain ⟨y', z, hz, hl⟩ := hl
  obtain ⟨v, a, b, h1, h2, -⟩ := P2051.mem_values.1 hz
  obtain ⟨hy, i, hi, e1⟩ := port_mem h1
  obtain ⟨hy', i', hi', e2⟩ := port_mem h2
  have hi0 : (C.c.groups.getD C.b.val [])[q.1]? = some i := hi
  have hi0' : (C.c.groups.getD C.b.val [])[k]? = some i' := hi'
  have g1 : (C.c.groups.getD C.b.val []).getD q.1 0 = i := by rw [List.getD_eq_getElem?_getD, hi0]; rfl
  have g2 : (C.c.groups.getD C.b.val []).getD k 0 = i' := by rw [List.getD_eq_getElem?_getD, hi0']; rfl
  rw [g1, g2]
  have k1 := (List.getElem?_eq_some_iff.1 hi0).1
  have k2 := (List.getElem?_eq_some_iff.1 hi0').1
  rw [e1, e2] at hz hl
  have hr : request (C.scene j s) k = (mosaicRequests C.c.key.requests)[i']? := by
    change (Option.bind ((C.c.groups.getD C.b.val [])[k]?) fun i => (mosaicRequests C.c.key.requests)[i]?) = _
    rw [hi0']; rfl
  have hpc : (C.scene j s).piece k = (mosaicRequests C.c.key.requests)[i']?.map fun r =>
      readMosaicPiece (C.x.primary.finite j s.1) (C.x.primary.scale j) (mosaicRequests C.c.key.requests) s.2 i' r := by
    change (Option.bind ((C.c.groups.getD C.b.val [])[k]?) fun i => (finiteMosaicPieces (C.x.primary.finite j s.1) (C.x.primary.scale j) C.c.key.requests s.2)[i]?) = _
    rw [hi0', Option.bind_some, P865.pieces_get]; rfl
  dsimp only at hl
  rw [hr] at hl
  cases e : (mosaicRequests C.c.key.requests)[i']? with
  | none => rw [e] at hl; exact hl.elim
  | some r' =>
    rw [e] at hl hpc
    cases r' with
    | sweep n t u =>
      obtain ⟨rfl, h3, h4⟩ := hl
      exact ⟨k2, k1, hy', hy, _, rfl, _, _, z, rfl, hz, rfl, h3, h4⟩
    | terminal n t =>
      obtain ⟨rfl, hl⟩ := hl
      refine ⟨k2, k1, by norm_num, hy, _, rfl, y', _, z, rfl, hz, hl.imp id ?_⟩
      rintro ⟨h3, h4, pc, D, h5, h6, h7⟩
      cases hpc.symm.trans h5
      exact ⟨h3, h4, D, h6, h7⟩
    | _ => exact hl.elim

/-- Finitely many properties which hold for a small ρ. -/
theorem unifP {ι : Type*} {s : Set ι} (hs : s.Finite) {Q : ι → ℕ → ℝ → Prop} (mono : ∀ᶠ j in atTop, ∀ x ρ ρ', ρ' ≤ ρ → Q x j ρ → Q x j ρ')
    (H : ∀ x ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, Q x j ρ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ x ∈ s, Q x j ρ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, .of_forall fun _ _ h => h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨ρ, h0, h1⟩ := ih fun x hx => H x (.inr hx)
    obtain ⟨ρ', h0', h1'⟩ := H a (.inl rfl)
    refine ⟨min ρ ρ', lt_min h0 h0', ?_⟩
    filter_upwards [h1, h1', mono] with j k1 k2 k3 x hx
    rcases hx with rfl | hx
    exacts [k3 _ _ _ (min_le_right _ _) k2, k3 _ _ _ (min_le_left _ _) (k1 x hx)]

/-- **`P2132.Gap5`.** -/
theorem Gap5_of : CriticalFK.P2132.Gap5 := by
  intro hB C _ bound
  filter_upwards [good_ae hB C bound] with s hs hst
  have G := hs hst
  let g := C.c.groups.getD C.b.val []
  have fin : ({x : (ℕ × ℕ) × ℕ × ℕ | x.1.1 < g.length ∧ x.1.2 < 2 ∧ x.2.1 < g.length ∧ x.2.2 < 2}).Finite :=
    (((finite_Iio g.length).prod (finite_Iio 2)).prod ((finite_Iio g.length).prod (finite_Iio 2))).subset fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, hx.2.2.2⟩
  have hP := G.line.ready.base.scale
  obtain ⟨ρ, h0, h1⟩ := unifP fin (Q := fun x j ρ => ∀ σ w w', Line (C.scene j s) x.2.1 x.2.2 x.1 σ w → Line (C.scene j s) x.2.1 x.2.2 x.1 σ w' → w ≠ w' →
      ρ * C.x.primary.scale j ≤ |(w : ℝ) - w'|)
    (by
      filter_upwards [hP.eventually_ge_atTop 0] with j hj x ρ ρ' hle H σ w w' a b c
      exact (mul_le_mul_of_nonneg_right hle hj).trans (H σ w w' a b c))
    (fun x _ => by
      cases hr : (mosaicRequests C.c.key.requests)[g.getD x.2.1 0]? with
      | none =>
        refine ⟨1, one_pos, .of_forall fun j σ w w' hw _ _ => ?_⟩
        obtain ⟨-, -, -, -, r', h2, -⟩ := wl_of hw
        cases hr.symm.trans h2
      | some r' =>
        obtain ⟨ρ, h2, h3⟩ := pair_sep G (g.getD x.1.1 0) x.1.2 (g.getD x.2.1 0) x.2.2 hr
        refine ⟨ρ, h2, h3.mono fun j hj σ w w' hw hw' => ?_⟩
        obtain ⟨-, -, -, -, r1, h4, h5⟩ := wl_of hw
        obtain ⟨-, -, -, -, r2, h6, h7⟩ := wl_of hw'
        cases hr.symm.trans h4
        cases hr.symm.trans h6
        exact hj σ w w' h5 h7)
  refine ⟨ρ, h0, h1.mono fun j hj k y q σ w w' hw hw' hne => ?_⟩
  obtain ⟨a1, a2, a3, a4, -⟩ := wl_of hw
  exact hj (q, k, y) ⟨a2, a4, a1, a3⟩ σ w w' hw hw' hne

end CriticalFK.P2228
#print axioms CriticalFK.P2228.Gap5_of
