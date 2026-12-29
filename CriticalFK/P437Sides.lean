import CriticalFK.P437Bead
import CriticalFK.P437Chain
import CriticalFK.P436Arcs
import MoT.S13R3M

/-! P437, part 4: the two chains of a configuration `Weldable2` are functions of their codes (`MoT.S13R3E` at `γ = 2`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.S05M5 MoT.Anc MoT.S12E1
open CriticalFK.S41 (Weldable2)
open MoT.S13C0 (single_eq)
open scoped NNReal ENNReal Real Classical

namespace CriticalFK.P437

variable {x : Weld} {s : Side} {p : Piece}

/-- **A chain which can be coded**: lengths positive, sums before each entry finite, labels different, normal forms exist. -/
def CodAt (r : RawChain (Bead 2)) : Prop :=
  S05M5.Tidy (leng .left) r ∧ ∀ i : Occ r, Bead.of 2 (nform .left (ob r i)) = ob r i
def Cod (c : Chain (Bead 2)) : Prop := ∃ r, CodAt r ∧ Chain.mk r = c

/-- Every list of such a chain has the property. -/
theorem Cod.at {r : RawChain (Bead 2)} (h : Cod (Chain.mk r)) : CodAt r := by
  obtain ⟨u, ⟨h1, h2⟩, e⟩ := h
  obtain ⟨i, e1, e2⟩ := exists_iso (Quotient.exact e : SameChain u r)
  refine ⟨tidy_iso i (fun j => by rw [e1]) e2 h1, fun j => ?_⟩
  obtain ⟨j, rfl⟩ := i.surjective j
  rw [← e1]; exact h2 j

theorem total_bank (h : HField) (t : Side) : tot t h = S41.bank 2 h t (Ioi 0) := by
  unfold tot S41.bank
  rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply measurableSet_Ioi, univ_inter, inter_self]

/-- **The rule of dilations for the banks of the pieces.** -/
theorem ruled_piece (hx : Weldable2 x) (hp : PieceOf x s p) (t : Side) : Ruled t (chg 2 hWin (localCoord p.F) x.h) := by
  have hA := P436.arc_all hx (arcOf s t)
  obtain ⟨h0, h1, h2⟩ := mem_times (t := t) hp
  obtain ⟨-, -, -, hc, hm, hi, -⟩ := (hp.2 t).2
  have hu : ∀ r, 0 < r → p.u t r ∈ Ioo (p.a t) (p.b t) := fun r hr => hi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
  refine ⟨fun a ha r hr => ?_, fun a ha => ?_, fun a b ha hab => ?_, fun l hl hl' => ?_⟩
  · unfold upto
    rw [← field_dil ha hp, P436.bank_part hx (piece_dil ha hp) t hr, P436.bank_part hx hp t (mul_pos ha hr)]; rfl
  · rw [total_bank, total_bank, ← field_dil ha hp, P436.bank_total hx (piece_dil ha hp) t, P436.bank_total hx hp t]; rfl
  · unfold upto
    have hb := ha.trans_lt hab
    rw [P436.bank_part hx hp t hb]
    rcases ha.eq_or_lt with rfl | ha
    · rw [Ioo_self, measure_empty]
      exact hA.pos _ _ h0 (hu b hb).1 ((hu b hb).2.le.trans h2)
    · rw [P436.bank_part hx hp t ha]
      exact S13R3.arc_lt hA h0 (hu a ha).1.le (hm ha hb hab) ((hu b hb).2.le.trans h2)
  · rw [total_bank, P436.bank_total hx hp t] at hl'
    set K := N x (arcOf s t); set C := G x (arcOf s t)
    have ha1 : p.a t < 1 := h1.trans_le h2
    have hf : S12E1.len K C (p.a t) ≠ ⊤ := (len_fin hA ha1).ne
    have hle : S12E1.len K C (p.a t) + l < S12E1.len K C (p.b t) := by
      rw [len_add hA h0 h1.le h2]; exact ENNReal.add_lt_add_left hf hl'
    have hbm : p.b t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h1.le, h2⟩
    have ham : p.a t ∈ Icc (0 : ℝ) 1 := ⟨h0, ha1.le⟩
    obtain ⟨v, hv, e⟩ := len_surj hA (hle.le.trans ((len_mono hA).monotoneOn hbm ⟨zero_le_one, le_rfl⟩ h2))
    have hv1 : p.a t < v := ((len_mono hA).lt_iff_lt ham hv).1 (by rw [e]; exact ENNReal.lt_add_right hf hl.ne')
    have hv2 : v < p.b t := ((len_mono hA).lt_iff_lt hv hbm).1 (by rw [e]; exact hle)
    obtain ⟨a, ha, rfl⟩ : v ∈ p.u t '' Ioi 0 := hi ▸ ⟨hv1, hv2⟩
    refine ⟨a, ha, ?_⟩
    unfold upto
    rw [P436.bank_part hx hp t ha]
    rw [len_add hA h0 hv1.le hv.2] at e
    exact (ENNReal.add_right_inj hf).1 e

/-- **A list of the pieces can be coded.** -/
theorem list_code (hx : Weldable2 x) {d : CutData} (hd : d.Of 2 half (walls (sideOf s)) x.raw) : Cod (plainBeads 2 d.out) := by
  have info : ∀ i : Occ d.out, d.idx i = 0 ∧ PieceOf x s (d.piece i) ∧ ob d.out i = chg 2 hWin (localCoord (d.piece i).F) x.h := by
    intro i
    obtain ⟨l', h', c, h1, h2, h3⟩ := hd.1 _ _ _ (eq_some d.out i)
    obtain ⟨i0, e⟩ := single_eq h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨i0, h2, h3⟩
  have ord : ∀ i j : Occ d.out, lab d.out i < lab d.out j ↔ (d.piece i).a s.opp < (d.piece j).a s.opp := by
    intro i j
    rw [hd.2.2.2 i j i.2 j.2, (info i).1, (info j).1, ← P436.piece_order hx (info i).2.1 (info j).2.1 .left]
    simp
  have inj : InjOn (fun m => (d.piece m).U) {m | (d.out m).isSome} := fun m hm m' hm' h =>
    hd.2.1 m m' hm hm' ((info ⟨m, hm⟩).1.trans (info ⟨m', hm'⟩).1.symm) h
  have hr : ∀ i : Occ d.out, Ruled .left (ob d.out i) := fun i => (info i).2.2 ▸ ruled_piece hx (info i).2.1 .left
  have H : S05M5.Tidy (tot .left) d.out := by
    refine ⟨fun i => (hr i).pos, fun i => ?_, fun i j hij => ?_⟩
    · have h := P436.contact_sum hx (J := {m | (d.out m).isSome}) (P := d.piece) (s := s) (fun m hm => (info ⟨m, hm⟩).2.1) (fun p' hp' => ?_) inj
        (contact_a (info i).2.1) .left
      · have h1 : S12E1.len (N x (arcOf s .left)) (G x (arcOf s .left)) ((d.piece i).a .left) < ⊤ :=
          len_fin (P436.arc_all hx _) ((mem_times (info i).2.1).2.1.trans_le (mem_times (info i).2.1).2.2)
        rw [h] at h1
        refine lt_of_eq_of_lt ?_ h1
        rw [pre_occ, ← tsum_subtype_eq_of_support_subset (s := {j : Occ d.out | (d.piece j).a s.opp < (d.piece i).a s.opp}) fun j hj => ?_]
        · refine tsum_congr fun j => ?_
          rw [ite_eq_left ((ord j.1 i).2 j.2), total_bank, (info j.1).2.2, P436.bank_total hx (info j.1).2.1 .left]
        · by_contra h2
          exact hj (ite_eq_right fun h3 => h2 ((ord j i).1 h3))
      · obtain ⟨m, hm, -, e⟩ := hd.2.2.1 0 0 x.h (fun _ => x.c) rfl p' hp'
        exact ⟨m, hm, e⟩
    · have h1 := (ord i j).not.1 (by rw [hij]; exact lt_irrefl _)
      have h2 := (ord j i).not.1 (by rw [hij]; exact lt_irrefl _)
      have h3 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      have hi := mem_times (t := s.opp) (info i).2.1
      have hj := mem_times (t := s.opp) (info j).2.1
      obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hi.2.1 (h3 ▸ hj.2.1))
      refine Subtype.ext (inj i.2 j.2 (P436.piece_overlap hx (info i).2.1 (info j).2.1 ⟨hv1, hv2.trans_le (min_le_left _ _)⟩
        ⟨h3 ▸ hv1, hv2.trans_le (min_le_right _ _)⟩))
  refine ⟨_, ⟨tidy_map (Bead.of 2) d.out (fun j => (hr j).leng_eq.symm) H, fun i => ?_⟩, rfl⟩
  obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) d.out).surjective i
  rw [ob_map]; exact (hr j).of_nform

/-- **The two chains of a configuration can be coded.** -/
theorem sides_cod (hx : Weldable2 x) : Cod (x.sides 2).1 ∧ Cod (x.sides 2).2 := by
  obtain ⟨⟨d, hd⟩, h, -⟩ := P436.weld_chain hx
  rw [h d hd]
  exact ⟨list_code hx (hd .left), list_code hx (hd .right)⟩

/-- The code of an ordered chain at `γ = 2`. -/
def code2 : Chain (Bead 2) → RawChain HField := codeOf (leng .left) (nform .left)
theorem measurable_code2 : Measurable code2 := measurable_codeOf measurable_leng measurable_nform

theorem Cod.eq {c : Chain (Bead 2)} (h : Cod c) : plainBeads 2 (code2 c) = c := by
  obtain ⟨r, ⟨h1, h2⟩, rfl⟩ := h
  exact codeOf_spec h1 h2

/-- The codes of two chains. -/
def two2 (s : Chain (Bead 2) × Chain (Bead 2)) : S13R3.Two := (code2 s.1, code2 s.2)
theorem meas_two2 : Measurable two2 := (measurable_code2.comp measurable_fst).prodMk (measurable_code2.comp measurable_snd)

theorem eq_of_two2 {s s' : Chain (Bead 2) × Chain (Bead 2)} (h : Cod s.1 ∧ Cod s.2) (h' : Cod s'.1 ∧ Cod s'.2) (e : two2 s = two2 s') : s = s' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact Prod.ext (by rw [← h.1.eq, ← h'.1.eq, e1]) (by rw [← h.2.eq, ← h'.2.eq, e2])

end CriticalFK.P437
