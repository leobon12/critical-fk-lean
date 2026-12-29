import CriticalFK.P439Glue
import CriticalFK.S41StatementsWeld

/-! P439, part 8: the lists of the pieces of two cuts with the same chains, up to one entry. The charts are chosen such that the fields of the
corresponding pieces are EQUAL, except at the entry which was left out. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 (PieceOf dil piece_dil field_dil)
open CriticalFK.S41 (Weldable2 bank PairRem)
open scoped ENNReal Classical

namespace CriticalFK.P439

variable {x y : Weld} {t : Side}

theorem dil_one (p : Piece) : dil 1 p = p := by
  have h : dilation 1 = id := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]
  cases p with
  | mk U F a b u => simp only [dil, h, Function.comp_id, one_mul]

/-- What a list of one side says. -/
theorem list_info {d : CutData} (hd : d.Of 2 half (walls (sideOf t)) x.raw) :
    (∀ m l g, d.out m = some (l, g) → d.idx m = 0 ∧ PieceOf x t (d.piece m) ∧
      g = chg 2 hWin (localCoord (d.piece m).F) x.h) ∧
    (∀ p', PieceOf x t p' → ∃ m, (d.out m).isSome ∧ (d.piece m).U = p'.U) := by
  refine ⟨fun m l g hm => ?_, fun p' hp' => ?_⟩
  · obtain ⟨l', h', c, h1, h2, h3⟩ := hd.1 _ _ _ hm
    obtain ⟨i0, e⟩ := single_eq h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨i0, h2, h3⟩
  · obtain ⟨m, hm, -, e⟩ := hd.2.2.1 0 0 x.h (fun _ => x.c) rfl p' hp'
    exact ⟨m, hm, e⟩

theorem list_ord (hx : Weldable2 x) {d : CutData} (hd : d.Of 2 half (walls (sideOf t)) x.raw) (m m' : ℕ)
    (hm : (d.out m).isSome) (hm' : (d.out m').isSome) :
    lab d.out m < lab d.out m' ↔ (d.piece m).a t.opp < (d.piece m').a t.opp := by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨⟨l', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 hm'
  obtain ⟨z, h1, -⟩ := (list_info hd).1 _ _ _ hg
  obtain ⟨z', h1', -⟩ := (list_info hd).1 _ _ _ hg'
  rw [hd.2.2.2 m m' hm hm', z, z', ← P436.piece_order hx h1 h1' .left]
  simp

/-- The bijection behind an equality of chains, for entries with values which depend on the place. -/
theorem unchain {T : Type} {r r' : RawChain HField} {F F' : ℕ → HField → T}
    (h : Chain.mk (fun j => (r j).map fun q => (q.1, F j q.2)) = Chain.mk (fun j => (r' j).map fun q => (q.1, F' j q.2))) :
    ∃ e : {m // (r m).isSome} ≃ {m // (r' m).isSome},
      (∀ m : {m // (r m).isSome}, ∀ l g l' g', r m = some (l, g) → r' (e m) = some (l', g') → F m g = F' (e m) g') ∧
      ∀ m m' : {m // (r m).isSome}, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m') := by
  obtain ⟨e, h1, h2⟩ := Quotient.exact h
  have hs : ∀ (r : RawChain HField) (F : ℕ → HField → T) (m : ℕ),
      (((r m).map fun q => (q.1, F m q.2) : Option (ℝ × T))).isSome ↔ (r m).isSome := fun r F m => by simp
  have hl : ∀ (r : RawChain HField) (F : ℕ → HField → T) (m : ℕ)
      (hm : (((r m).map fun q => (q.1, F m q.2) : Option (ℝ × T))).isSome),
      (((r m).map fun q => (q.1, F m q.2) : Option (ℝ × T)).get hm).1 = lab r m := fun r F m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs r F m).1 hm)
    simp [lab, hg]
  let e' : {m // (r m).isSome} ≃ {m // (r' m).isSome} :=
    (Equiv.subtypeEquivRight fun m => (hs r F m).symm).trans (e.trans (Equiv.subtypeEquivRight fun m => hs r' F' m))
  refine ⟨e', fun m l g l' g' hm hm' => ?_, fun m m' => ?_⟩
  · have h3 := h1 ⟨m.1, (hs r F m).2 m.2⟩
    have h4 : ((r m.1).map fun q => (q.1, F m.1 q.2) : Option (ℝ × T)) = some (l, F m g) := by rw [hm]; rfl
    have h5 : ((r' (e' m).1).map fun q => (q.1, F' (e' m).1 q.2) : Option (ℝ × T)) = some (l', F' (e' m) g') := by rw [hm']; rfl
    have h6 := (congrArg Prod.snd (Option.get_of_eq_some _ h4)).symm.trans (h3.trans (congrArg Prod.snd (Option.get_of_eq_some _ h5)))
    exact h6
  · have h3 := h2 ⟨m.1, (hs r F m).2 m.2⟩ ⟨m'.1, (hs r F m').2 m'.2⟩
    exact (iff_of_eq (congrArg₂ (· < ·) (hl r F _ _) (hl r F _ _)).symm).trans
      (h3.trans (iff_of_eq (congrArg₂ (· < ·) (hl r' F' _ _) (hl r' F' _ _))))

/-- **The lists of one side.** `R` marks the entries which are not compared by their beads. -/
theorem lists_side (hx : Weldable2 x) (hy : Weldable2 y) {d d' : CutData} (hd : d.Of 2 half (walls (sideOf t)) x.raw)
    (hd' : d'.Of 2 half (walls (sideOf t)) y.raw) {T : Type} {F F' : ℕ → HField → T}
    (h : Chain.mk (fun j => (d.out j).map fun q => (q.1, F j q.2)) = Chain.mk (fun j => (d'.out j).map fun q => (q.1, F' j q.2)))
    (R : ℕ → ℕ → Prop) (hR : ∀ k l g g', F k g = F' l g' → R k l ∨ (¬ (∃ l, R k l) ∧ Bead.of 2 g = Bead.of 2 g'))
    (hT : ∀ k l, R k l → ∀ u, bank 2 (chg 2 hWin (localCoord (d.piece k).F) x.h) u (Ioi 0) =
      bank 2 (chg 2 hWin (localCoord (d'.piece l).F) y.h) u (Ioi 0)) :
    ∃ (J : Set ℕ) (P Q : ℕ → Piece), J = {k | (d.out k).isSome} ∧ Lists x y t J P Q ∧
      (∀ k ∈ J, (∃ l, R k l) → P k = d.piece k ∧ ∃ l, R k l ∧ Q k = d'.piece l) ∧
      ∀ k ∈ J, (¬ ∃ l, R k l) → chg 2 hWin (localCoord (P k).F) x.h = chg 2 hWin (localCoord (Q k).F) y.h := by
  obtain ⟨i1, i2⟩ := list_info hd
  obtain ⟨i1', i2'⟩ := list_info hd'
  obtain ⟨e, he1, he2⟩ := unchain h
  have hdil : ∀ m : {m // (d.out m).isSome}, ∃ a : ℝ, 0 < a ∧ PieceOf x t (d.piece m) ∧ PieceOf y t (d'.piece (e m)) ∧
      ((a = 1 ∧ R m (e m)) ∨ ((¬ ∃ l, R m l) ∧ chg 2 hWin (localCoord (d'.piece (e m)).F) y.h =
        chg 2 hWin (mulChart a) (chg 2 hWin (localCoord (d.piece m).F) x.h))) := by
    intro m
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨⟨l', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 (e m).2
    obtain ⟨-, h4, rfl⟩ := i1 _ _ _ hg
    obtain ⟨-, h4', rfl⟩ := i1' _ _ _ hg'
    rcases hR _ _ _ _ (he1 m _ _ _ _ hg hg') with h2 | ⟨h0, h2⟩
    · exact ⟨1, one_pos, h4, h4', Or.inl ⟨rfl, h2⟩⟩
    · obtain ⟨a, ha, h3⟩ := (DBead.mk_eq_iff 2 _ _).1 h2
      exact ⟨a, ha, h4, h4', Or.inr ⟨h0, congrArg Prod.fst h3⟩⟩
  choose a ha hp hq hf using hdil
  let J : Set ℕ := {m | (d.out m).isSome}
  let P : ℕ → Piece := fun m => if hm : m ∈ J then dil (a ⟨m, hm⟩) (d.piece m) else default
  let Q : ℕ → Piece := fun m => if hm : m ∈ J then d'.piece (e ⟨m, hm⟩) else default
  have hP : ∀ m (hm : m ∈ J), P m = dil (a ⟨m, hm⟩) (d.piece m) := fun m hm => dite_eq_left hm
  have hQ : ∀ m (hm : m ∈ J), Q m = d'.piece (e ⟨m, hm⟩) := fun m hm => dite_eq_left hm
  have hEq : ∀ k ∈ J, (¬ ∃ l, R k l) → chg 2 hWin (localCoord (P k).F) x.h = chg 2 hWin (localCoord (Q k).F) y.h := by
    intro k hk hn
    rcases hf ⟨k, hk⟩ with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact absurd ⟨_, h2⟩ hn
    · rw [hP k hk, hQ k hk, h2]; exact field_dil (ha _) (hp ⟨k, hk⟩) x.h
  have hHole : ∀ k ∈ J, (∃ l, R k l) → P k = d.piece k ∧ ∃ l, R k l ∧ Q k = d'.piece l := by
    intro k hk hn
    rcases hf ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [hP k hk, h1, dil_one]; exact ⟨rfl, _, h2, hQ k hk⟩
    · exact absurd hn h1
  refine ⟨J, P, Q, rfl, ?_, hHole, hEq⟩
  exact
    { left := fun m hm => by rw [hP m hm]; exact piece_dil (ha _) (hp ⟨m, hm⟩)
      right := fun m hm => by rw [hQ m hm]; exact hq _
      tot := fun m hm u => by
        by_cases hn : ∃ l, R m l
        · obtain ⟨e1, l, hl, e2⟩ := hHole m hm hn
          rw [e1, e2]; exact hT _ _ hl u
        · rw [hEq m hm hn]
      allL := fun p' hp' => by
        obtain ⟨m, hm, hU⟩ := i2 p' hp'
        exact ⟨m, hm, by rw [hP m hm]; exact hU⟩
      allR := fun q' hq' => by
        obtain ⟨n, hn, hU⟩ := i2' q' hq'
        refine ⟨(e.symm ⟨n, hn⟩).1, (e.symm ⟨n, hn⟩).2, ?_⟩
        rw [hQ _ (e.symm ⟨n, hn⟩).2]
        simpa using hU
      injL := fun m hm m' hm' hU => by
        have hU' : (d.piece m).U = (d.piece m').U := by
          have h1 : (P m).U = (P m').U := hU
          rw [hP m hm, hP m' hm'] at h1; exact h1
        have hz : ∀ m ∈ J, d.idx m = 0 := fun m hm => by
          obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
          exact (i1 _ _ _ hg).1
        exact hd.2.1 m m' hm hm' ((hz m hm).trans (hz m' hm').symm) hU'
      injR := fun m hm m' hm' hU => by
        have hU' : (d'.piece (e ⟨m, hm⟩)).U = (d'.piece (e ⟨m', hm'⟩)).U := by
          have h1 : (Q m).U = (Q m').U := hU
          rw [hQ m hm, hQ m' hm'] at h1; exact h1
        have hz : ∀ n, (d'.out n).isSome → d'.idx n = 0 := fun n hn => by
          obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hn
          exact (i1' _ _ _ hg).1
        have h2 := hd'.2.1 _ _ (e ⟨m, hm⟩).2 (e ⟨m', hm'⟩).2 ((hz _ (e ⟨m, hm⟩).2).trans (hz _ (e ⟨m', hm'⟩).2).symm) hU'
        exact congrArg Subtype.val (e.injective (Subtype.ext h2))
      ord := fun m hm m' hm' => by
        rw [hP m hm, hP m' hm', hQ m hm, hQ m' hm']
        show (d.piece m).a t.opp < (d.piece m').a t.opp ↔ _
        rw [← list_ord hx hd m m' hm hm', ← list_ord hy hd' _ _ (e ⟨m, hm⟩).2 (e ⟨m', hm'⟩).2]
        exact he2 ⟨m, hm⟩ ⟨m', hm'⟩ }

/-- **The lists of the two cuts of `S41.U4_outside`.** At the entry `m` of the side `s` stand the given pieces; at all others the fields are equal. -/
theorem lists_all (hx : Weldable2 x) (hy : Weldable2 y) {d e : Side → CutData} (hd : S41.IsCut 2 x.raw d) (he : S41.IsCut 2 y.raw e)
    {s : Side} {m n : ℕ} (hm : ((d s).out m).isSome) (hh : S41.holed (d s).out m = S41.holed (e s).out n)
    (ho : plainBeads 2 (d s.opp).out = plainBeads 2 (e s.opp).out)
    (hT : ∀ u, bank 2 (chg 2 hWin (localCoord ((d s).piece m).F) x.h) u (Ioi 0) =
      bank 2 (chg 2 hWin (localCoord ((e s).piece n).F) y.h) u (Ioi 0)) :
    ∃ (J : Side → Set ℕ) (P Q : Side → ℕ → Piece), (∀ t, Lists x y t (J t) (P t) (Q t)) ∧ m ∈ J s ∧
      P s m = (d s).piece m ∧ Q s m = (e s).piece n ∧
      ∀ t, ∀ k ∈ J t, ¬ (t = s ∧ k = m) → chg 2 hWin (localCoord (P t k).F) x.h = chg 2 hWin (localCoord (Q t k).F) y.h := by
  have key : ∀ t, ∃ (J : Set ℕ) (P Q : ℕ → Piece), Lists x y t J P Q ∧
      (t = s → m ∈ J ∧ P m = (d s).piece m ∧ Q m = (e s).piece n) ∧
      ∀ k ∈ J, ¬ (t = s ∧ k = m) → chg 2 hWin (localCoord (P k).F) x.h = chg 2 hWin (localCoord (Q k).F) y.h := by
    intro t
    rcases S12E1.side_cases s t with rfl | rfl
    · obtain ⟨J, P, Q, hJ, h1, h2, h3⟩ := lists_side hx hy (hd t) (he t)
        (F := fun j g => if j = m then none else some (Bead.of 2 g)) (F' := fun j g => if j = n then none else some (Bead.of 2 g)) hh
        (fun k l => k = m ∧ l = n)
        (fun k l g g' e => by
          by_cases h1 : k = m <;> by_cases h2 : l = n
          · exact Or.inl ⟨h1, h2⟩
          · simp [h1, h2] at e
          · simp [h1, h2] at e
          · simp only [h1, h2, ite_false, Option.some.injEq] at e
            exact Or.inr ⟨fun ⟨_, h, _⟩ => h1 h, e⟩)
        (by rintro k l ⟨rfl, rfl⟩; exact hT)
      have hmJ : m ∈ J := hJ ▸ hm
      refine ⟨J, P, Q, h1, fun _ => ?_, fun k hk hn => h3 k hk fun ⟨_, h, _⟩ => hn ⟨rfl, h⟩⟩
      obtain ⟨e1, l, ⟨-, rfl⟩, e2⟩ := h2 m hmJ ⟨n, rfl, rfl⟩
      exact ⟨hmJ, e1, e2⟩
    · obtain ⟨J, P, Q, -, h1, -, h3⟩ := lists_side hx hy (hd s.opp) (he s.opp)
        (F := fun _ => Bead.of 2) (F' := fun _ => Bead.of 2) ho (fun _ _ => False)
        (fun k l g g' e => Or.inr ⟨fun ⟨_, h⟩ => h, e⟩) (fun _ _ h => h.elim)
      exact ⟨J, P, Q, h1, fun h => absurd h (by cases s <;> simp [Side.opp]), fun k hk _ => h3 k hk fun ⟨_, h⟩ => h⟩
  choose J P Q h1 h2 h3 using key
  exact ⟨J, P, Q, h1, (h2 s rfl).1, (h2 s rfl).2.1, (h2 s rfl).2.2, h3⟩

end CriticalFK.P439
