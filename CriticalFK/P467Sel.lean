import CriticalFK.P467Good
import CriticalFK.P467Nrm
import CriticalFK.P435Mark
import CriticalFK.P289Geom
import CriticalFK.S44DefsNest
import MoT.S13C2

/-! P467, part 9: the list `S44.cutList` of the pieces is a Borel function of surface and line. `rawd` is a Borel list of the pieces with both fields,
`row` its canonical list; `row_of`: every list with `Numbered` is `row`; `exists_num`: such a list exists. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-! ## The line -/

theorem exists_Gc : ∃ G : Set Curve, MeasurableSet G ∧ (∀ c ∈ G, Good c) ∧ ∀ l r, Force l → Force r → ∀ᵐ c ∂adjLaw 4 l r, c ∈ G := by
  have h : ∀ l r, Force l → Force r → ∃ G : Set Curve, MeasurableSet G ∧ (∀ c ∈ G, Good c) ∧ ∀ᵐ c ∂adjLaw 4 l r, c ∈ G := fun l r hl hr => by
    have h1 : ∀ᵐ c ∂adjLaw 4 l r, Good c := (P289.Q5_geometry_of.1 l r hl hr).mono fun c hc => ⟨hc.2.1, hc.2.2.1⟩
    obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
    exact ⟨Nᶜ, hNm.compl, fun c hc => by by_contra hn; exact hc (hN hn), compl_mem_ae_iff.2 h0⟩
  have f0 : Force 0 := Or.inl rfl
  have f1 : Force (-1) := Or.inr rfl
  obtain ⟨A, a1, a2, a3⟩ := h _ _ f0 f0
  obtain ⟨B, b1, b2, b3⟩ := h _ _ f0 f1
  obtain ⟨C, c1, c2, c3⟩ := h _ _ f1 f0
  obtain ⟨D, d1, d2, d3⟩ := h _ _ f1 f1
  refine ⟨A ∪ B ∪ C ∪ D, ((a1.union b1).union c1).union d1, ?_, ?_⟩
  · rintro c (((h | h) | h) | h)
    exacts [a2 c h, b2 c h, c2 c h, d2 c h]
  · rintro l r (rfl | rfl) (rfl | rfl)
    exacts [a3.mono fun c h => Or.inl (Or.inl (Or.inl h)), b3.mono fun c h => Or.inl (Or.inl (Or.inr h)), c3.mono fun c h => Or.inl (Or.inr h), d3.mono fun c h => Or.inr h]

/-- A Borel set of good curves, of full measure for all lines. -/
def Gc : Set Curve := exists_Gc.choose
theorem meas_Gc : MeasurableSet Gc := exists_Gc.choose_spec.1
theorem good_Gc {c : Curve} (h : c ∈ Gc) : Good c := exists_Gc.choose_spec.2.1 c h
theorem ae_Gc {l r : ℝ} (hl : Force l) (hr : Force r) : ∀ᵐ c ∂adjLaw 4 l r, c ∈ Gc := exists_Gc.choose_spec.2.2 l r hl hr

/-! ## Pieces -/

abbrev PieceAt (s : Side) (c : Curve) (p : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ => c) p

theorem chg_zero (f : ℂ → ℂ) (ψ : HField) : chg 0 hWin f ψ = pullAdd hWin f (fun _ => 0) ψ := by
  unfold chg
  congr 1
  funext z
  simp [corr, MoT.Q, QuantumZipper.Qc]

/-- Two charts of one piece differ by a dilation, for both fields. -/
theorem charts {s : Side} {c : Curve} (hc : Good c) {p q : Piece} (hp : PieceAt s c p) (hq : PieceAt s c q) (hU : p.U = q.U) :
    ∃ a : ℝ, 0 < a ∧ p.a = q.a ∧ ∀ γ : ℝ, ∀ h : HField, chg γ hWin (localCoord p.F) h = chg γ hWin (mulChart a) (chg γ hWin (localCoord q.F) h) := by
  obtain ⟨a, ha, h1, -, -, h3, -⟩ := S13C0.determined (S13R3.wl_good ⟨hc.1, hc.2⟩ s) hp hq hU S13C1.pole_notMem_half
  refine ⟨a, ha, h3, fun γ h => ?_⟩
  rw [← S12E1.field_dil (x := ⟨0, c, 0, 0⟩) (s := s) ha hq h]
  refine S13C0.chg_congr h fun z hz => ?_
  show value (p.F (pt z)) = value (q.F (pt (a * z)))
  rw [h1 z hz]

/-- The two fields of a piece. -/
def pc (p : Piece) (x : Duo) : Duo := (chg 2 hWin (localCoord p.F) x.1, psiIn p x.2)

theorem pc_dd {s : Side} {c : Curve} (hc : Good c) {p q : Piece} (hp : PieceAt s c p) (hq : PieceAt s c q) (hU : p.U = q.U) (x : Duo) :
    ∃ a : ℝ, 0 < a ∧ pc p x = dd a (pc q x) := by
  obtain ⟨a, ha, -, h⟩ := charts hc hp hq hU
  refine ⟨a, ha, Prod.ext (h 2 x.1) ?_⟩
  have := h 0 x.2
  rw [chg_zero, chg_zero, chg_zero] at this
  exact this

theorem pc_dil {s : Side} {c : Curve} {a : ℝ} (ha : 0 < a) {p : Piece} (hp : PieceAt s c p) (x : Duo) : pc (S12E1.dil a p) x = dd a (pc p x) := by
  refine Prod.ext (S12E1.field_dil (x := ⟨0, c, 0, 0⟩) (s := s) ha hp x.1) ?_
  have := S12E1.field_dil (γ := 0) (x := ⟨0, c, 0, 0⟩) (s := s) ha hp x.2
  rw [chg_zero, chg_zero, chg_zero] at this
  exact this

theorem piece_dil {s : Side} {c : Curve} {a : ℝ} (ha : 0 < a) {p : Piece} (hp : PieceAt s c p) : PieceAt s c (S12E1.dil a p) :=
  S12E1.piece_dil (x := ⟨0, c, 0, 0⟩) ha hp

/-! ## Lists of the pieces of one surface -/

/-- `d` lists the pieces of `(x, c)` on the side `s`. -/
abbrev Lst (s : Side) (x : Duo) (c : Curve) (d : CutData) : Prop := d.Of 2 half (walls (sideOf s)) (Cut.raw (x.1, c))

/-- The list with both fields. -/
def duos (d : CutData) (ψ : HField) : RawChain Duo := fun m => (d.out m).map fun p => (p.1, (p.2, psiIn (d.piece m) ψ))

variable {s t : Side} {x : Duo} {c : Curve} {d d' : CutData}

theorem Lst.entry (h : Lst s x c d) {m : ℕ} {p : ℝ × HField} (hm : d.out m = some p) :
    d.idx m = 0 ∧ PieceAt s c (d.piece m) ∧ p.2 = chg 2 hWin (localCoord (d.piece m).F) x.1 := by
  obtain ⟨l, h', c', h1, h2, h3⟩ := h.1 m p.1 p.2 hm
  obtain ⟨e1, e2⟩ := S13C0.single_eq h1
  rw [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  exact ⟨e1, h2, h3⟩

theorem Lst.duo (h : Lst s x c d) {m : ℕ} {q : ℝ × Duo} (hm : duos d x.2 m = some q) :
    ∃ p, d.out m = some p ∧ q = (p.1, pc (d.piece m) x) ∧ PieceAt s c (d.piece m) ∧ p.2 = (pc (d.piece m) x).1 := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨-, h2, h3⟩ := h.entry hp
  exact ⟨p, hp, by rw [h3]; rfl, h2, h3⟩

theorem duos_some {d : CutData} {ψ : HField} {m : ℕ} : (duos d ψ m).isSome ↔ (d.out m).isSome := by simp [duos]

theorem lab_eq {X : Type} {r : RawChain X} {n : ℕ} {p : ℝ × X} (h : r n = some p) : lab r n = p.1 := by simp [lab, h]

theorem raw_zero (x : Duo) (c : Curve) : Cut.raw (x.1, c) 0 = some (0, x.1, fun _ => c) := by simp [Cut.raw, RawChain.single]

theorem Lst.order (h : Lst s x c d) {m n : ℕ} {p q : ℝ × HField} (hm : d.out m = some p) (hn : d.out n = some q) :
    p.1 < q.1 ↔ (d.piece m).a .left < (d.piece n).a .left := by
  have := h.2.2.2 m n (by rw [hm]; rfl) (by rw [hn]; rfl)
  rw [lab_eq hm, lab_eq hn, (h.entry hm).1, (h.entry hn).1] at this
  rw [this]
  exact ⟨fun h => h.elim (fun h => absurd h (lt_irrefl _)) fun h => h.2, fun h => Or.inr ⟨rfl, h⟩⟩

/-- Two lists of the same pieces: the entries correspond. -/
theorem Lst.corr (h : Lst s x c d) (h' : Lst s x c d') (hc : Good c) {m : ℕ} {p : ℝ × HField} (hm : d.out m = some p) :
    ∃ n q, d'.out n = some q ∧ (d'.piece n).U = (d.piece m).U ∧ (d'.piece n).a = (d.piece m).a ∧ ∃ a : ℝ, 0 < a ∧ pc (d'.piece n) x = dd a (pc (d.piece m) x) := by
  have h2 := (h.entry hm).2.1
  obtain ⟨n, h3, -, h5⟩ := h'.2.2.1 0 _ _ _ (raw_zero x c) _ h2
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3
  have h6 := (h'.entry hq).2.1
  obtain ⟨a, -, ha, -⟩ := charts hc h6 h2 h5
  exact ⟨n, q, hq, h5, ha, pc_dd hc h6 h2 h5 x⟩

theorem Lst.inj (h : Lst s x c d) {m n : ℕ} {p q : ℝ × HField} (hm : d.out m = some p) (hn : d.out n = some q) (hU : (d.piece m).U = (d.piece n).U) : m = n :=
  h.2.1 m n (by rw [hm]; rfl) (by rw [hn]; rfl) ((h.entry hm).1.trans (h.entry hn).1.symm) hU

/-- **The canonical fields and their order do not depend on the list.** -/
theorem Lst.same (h : Lst s x c d) (h' : Lst s x c d') (hc : Good c) : SameChain ((duos d x.2).map nrmD) ((duos d' x.2).map nrmD) := by
  have is : ∀ (d : CutData) m, ((duos d x.2).map nrmD m).isSome ↔ (d.out m).isSome := fun d m => by simp [RawChain.map, duos]
  have gt : ∀ {d : CutData}, Lst s x c d → ∀ {m : ℕ} (hm : ((duos d x.2).map nrmD m).isSome), ∃ p, d.out m = some p ∧ ((duos d x.2).map nrmD m).get hm = (p.1, nrmD (pc (d.piece m) x)) := fun {d} h {m} hm => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((is d m).1 hm)
    refine ⟨p, hp, Option.get_of_eq_some _ ?_⟩
    have := (h.entry hp).2.2
    simp only [RawChain.map, duos, hp, Option.map_some]
    rw [this]; rfl
  have ex : ∀ {d d' : CutData}, Lst s x c d → Lst s x c d' → ∀ m : {m // ((duos d x.2).map nrmD m).isSome}, ∃ n : {n // ((duos d' x.2).map nrmD n).isSome},
      (d'.piece n).U = (d.piece m).U ∧ (d'.piece n).a = (d.piece m).a ∧ ∃ a : ℝ, 0 < a ∧ pc (d'.piece n) x = dd a (pc (d.piece m) x) := fun {d d'} h h' m => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((is d m).1 m.2)
    obtain ⟨n, q, hq, h1, h2, h3⟩ := h.corr h' hc hp
    exact ⟨⟨n, (is d' n).2 (by rw [hq]; rfl)⟩, h1, h2, h3⟩
  choose f hf using ex h h'
  choose g hg using ex h' h
  have in1 : ∀ {d : CutData}, Lst s x c d → ∀ m n : {m // ((duos d x.2).map nrmD m).isSome}, (d.piece m).U = (d.piece n).U → m = n := fun {d} h m n hU => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((is d m).1 m.2)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((is d n).1 n.2)
    exact Subtype.ext (h.inj hp hq hU)
  refine ⟨⟨f, g, fun m => in1 h _ _ ((hg _).1.trans (hf _).1), fun n => in1 h' _ _ ((hf _).1.trans (hg _).1)⟩, fun m => ?_, fun m n => ?_⟩
  · obtain ⟨p, -, e1⟩ := gt h m.2
    obtain ⟨q, -, e2⟩ := gt h' (f m).2
    obtain ⟨a, ha, e⟩ := (hf m).2.2
    show _ = (((duos d' x.2).map nrmD (f m)).get _).2
    rw [e1, e2, e, nrmD_dd ha]
  · obtain ⟨p, hp, e1⟩ := gt h m.2
    obtain ⟨q, hq, e2⟩ := gt h n.2
    obtain ⟨p', hp', e1'⟩ := gt h' (f m).2
    obtain ⟨q', hq', e2'⟩ := gt h' (f n).2
    show _ ↔ (((duos d' x.2).map nrmD (f m)).get _).1 < (((duos d' x.2).map nrmD (f n)).get _).1
    rw [e1, e2, e1', e2']
    show p.1 < q.1 ↔ p'.1 < q'.1
    rw [h.order hp hq, h'.order hp' hq', (hf m).2.1, (hf n).2.1]

/-! ## Numbered lists -/

theorem start_before {r : RawChain HField} {k : ℕ} {p : ℝ × HField} (h : r k = some p) : chainStart 2 r t k = before (len 2 t) r p.1 := by
  unfold chainStart before
  rw [lab_eq h]
  refine tsum_congr fun j => ?_
  cases hj : r j with
  | none => simp
  | some q => simp [lab, fieldAt, hj]

theorem num_iff {d : CutData} : Numbered t d ↔ (∀ k p, d.out k = some p → md p.2 = 1) ∧ Nb (len 2 t) d.out := by
  have fa : ∀ {k p}, d.out k = some p → fieldAt d.out k = p.2 := fun h => by simp [fieldAt, h]
  constructor
  · intro h
    refine ⟨fun k p hp => ?_, fun k p hp => ⟨?_, fun j hj => ?_⟩⟩
    · have := (h k (by rw [hp]; rfl)).1; rwa [fa hp] at this
    · have := (h k (by rw [hp]; rfl)).2.1; rwa [lab_eq hp, start_before hp] at this
    · obtain ⟨h1, h2⟩ := (h k (by rw [hp]; rfl)).2.2 j hj
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h1
      rw [fa hp, fa hq] at h2
      exact ⟨q, hq, h2⟩
  · rintro ⟨h1, h2⟩ k hk
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
    rw [fa hp, lab_eq hp, start_before hp]
    refine ⟨h1 k p hp, (h2 k p hp).1, fun j hj => ?_⟩
    obtain ⟨q, hq, h3⟩ := (h2 k p hp).2 j hj
    rw [fa hq, hq]; exact ⟨rfl, h3⟩

theorem Nb.map {X Y : Type} {ℓ : X → ℝ≥0∞} {ℓ' : Y → ℝ≥0∞} {g : X → Y} {r : RawChain X} (hr : Nb ℓ r) (h : ∀ n p, r n = some p → ℓ' (g p.2) = ℓ p.2) : Nb ℓ' (r.map g) := by
  intro k q hq
  obtain ⟨p, hp, rfl⟩ := map_some hq
  obtain ⟨h1, h2⟩ := hr k p hp
  have e : before ℓ' (r.map g) p.1 = before ℓ r p.1 := tsum_congr fun n => by
    rw [elim_map]; exact elim_congr fun q hq => by simp only [h n q hq]
  refine ⟨by rw [e]; exact h1, fun j hj => ?_⟩
  obtain ⟨q, hq, h3⟩ := h2 j hj
  exact ⟨(q.1, g q.2), map_eq hq, by rw [h j q hq, h k p hp]; exact h3⟩

theorem out_map {ψ : HField} : (duos d ψ).map Prod.fst = d.out := by
  funext m
  show ((d.out m).map _).map _ = _
  cases d.out m <;> rfl

theorem nb_duos {ψ : HField} (h : Nb (len 2 t) d.out) : Nb (fun y : Duo => len 2 t y.1) (duos d ψ) := by
  intro k q hq
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨h1, h2⟩ := h k p hp
  have e : before (fun y : Duo => len 2 t y.1) (duos d ψ) p.1 = before (len 2 t) d.out p.1 := tsum_congr fun n => by
    show ((d.out n).map _).elim _ _ = _
    cases d.out n <;> rfl
  refine ⟨by rw [e]; exact h1, fun j hj => ?_⟩
  obtain ⟨q, hq, h3⟩ := h2 j hj
  exact ⟨(q.1, (q.2, psiIn (d.piece j) ψ)), by simp [duos, hq], h3⟩

/-- **Uniqueness**: a numbered list is the canonical list of any list. -/
theorem num_unique (h : Lst s x c d) (h' : Lst s x c d') (hc : Good c) (hG : ∀ m p, d'.out m = some p → p.2 ∈ G0) (hn : Numbered t d) :
    duos d x.2 = (cl (fun y : Duo => len 2 t y.1) (duos d' x.2)).map nrmD := by
  obtain ⟨h1, h2⟩ := num_iff.1 hn
  have hG' : ∀ m p, d.out m = some p → p.2 ∈ G0 := fun m p hp => by
    obtain ⟨n, q, hq, -, -, a, ha, e⟩ := h.corr h' hc hp
    have e1 := hG n q hq
    rw [(h'.entry hq).2.2] at e1
    rw [(h.entry hp).2.2]
    have e2 : (pc (d'.piece n) x).1 = dl a (pc (d.piece m) x).1 := congrArg Prod.fst e
    exact (dl_G0 ha).1 (e2 ▸ e1)
  have e : (duos d x.2).map nrmD = duos d x.2 := by
    funext m
    cases hm : duos d x.2 m with
    | none => exact map_none hm
    | some q =>
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [map_eq hm]
      exact congrArg some (Prod.ext rfl (nrmD_of_md (hG' m p hp) (h1 m p hp)))
  have k1 := cl_same (ℓ := fun y : Duo => len 2 t y.1) (h.same h' hc)
  rw [e, cl_of_nb (nb_duos h2), cl_map (ℓ := fun y : Duo => len 2 t y.1) fun n q hq => ?_] at k1
  · exact k1
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
    show len 2 t (nrmD _).1 = _
    rw [nrmD_fst]; exact len_nrm (hG n p hp) t

/-- **Existence** of the numbered list. -/
theorem exists_num (h : Lst s x c d) (hG : ∀ m p, d.out m = some p → p.2 ∈ G0) (hT : Tame (len 2 t) d.out) :
    ∃ e : CutData, Lst s x c e ∧ Numbered t e ∧ e.out = (cl (len 2 t) d.out).map nrm := by
  let ix : ℕ → ℕ := fun k => if h : ∃ m, At (len 2 t) d.out k m then h.choose else 0
  have hix : ∀ {k m}, At (len 2 t) d.out k m → ix k = m := fun {k m} hm => by
    have H : ∃ m, At (len 2 t) d.out k m := ⟨m, hm⟩
    have : ix k = H.choose := dite_eq_left H
    rw [this]; exact hT.uniq H.choose_spec hm
  let e : CutData := ⟨fun _ => 0, fun k => S12E1.dil (md (fieldAt d.out (ix k))) (d.piece (ix k)), (cl (len 2 t) d.out).map nrm⟩
  -- an entry of the new list
  have en : ∀ {k q}, e.out k = some q → ∃ p, d.out (ix k) = some p ∧ At (len 2 t) d.out k (ix k) ∧ q = ((before (len 2 t) d.out p.1).toReal, nrm p.2) ∧ p.2 ∈ G0 ∧
      PieceAt s c (d.piece (ix k)) ∧ e.piece k = S12E1.dil (md p.2) (d.piece (ix k)) := fun {k q} hq => by
    obtain ⟨q', hq', rfl⟩ := map_some hq
    obtain ⟨m, p, hp, ha, -, rfl⟩ := cl_some hq'
    have := hix ha
    subst this
    refine ⟨p, hp, ha, rfl, hG _ p hp, (h.entry hp).2.1, ?_⟩
    show S12E1.dil (md (fieldAt d.out (ix k))) _ = _
    rw [show fieldAt d.out (ix k) = p.2 by simp [fieldAt, hp]]
  refine ⟨e, ⟨fun k l g hk => ?_, fun k k' hk hk' _ hU => ?_, fun i l h' c' hi p hp => ?_, fun k k' hk hk' => ?_⟩, num_iff.2 ⟨fun k q hq => ?_, ?_⟩, rfl⟩
  · obtain ⟨p, hp, -, e1, hg, h2, h3⟩ := en hk
    rw [Prod.mk.injEq] at e1
    refine ⟨0, x.1, fun _ => c, raw_zero x c, ?_, ?_⟩
    · rw [h3]; exact piece_dil (md_pos hg) h2
    · rw [e1.2, h3, nrm_eq hg, (h.entry hp).2.2]
      exact (congrArg Prod.fst (pc_dil (md_pos (h := chg 2 hWin (localCoord (d.piece (ix k)).F) x.1) ((h.entry hp).2.2 ▸ hg)) h2 x)).symm
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hk'
    obtain ⟨p, hp, a1, -, -, -, h3⟩ := en hq
    obtain ⟨p', hp', a2, -, -, -, h3'⟩ := en hq'
    rw [h3, h3'] at hU
    have e1 : ix k = ix k' := h.inj hp hp' hU
    rw [← e1] at a2
    rw [at_some hp] at a1 a2
    exact_mod_cast a1.symm.trans a2
  · obtain ⟨e1, e2⟩ := S13C0.single_eq hi
    rw [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    obtain ⟨m, h1, -, h3⟩ := h.2.2.1 0 _ _ _ (raw_zero x c) p hp
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h1
    have h4 := hT.cl_rk hq
    refine ⟨rk (len 2 t) d.out (len 2 t q.2), ?_, e1.symm, ?_⟩
    · show ((cl (len 2 t) d.out).map nrm _).isSome
      rw [map_eq h4]; rfl
    · show (d.piece (ix _)).U = _
      rw [hix (hT.at_rk hq)]; exact h3
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hk'
    obtain ⟨p, hp, a1, e1, -, -, h3⟩ := en hq
    obtain ⟨p', hp', a2, e2, -, -, h3'⟩ := en hq'
    rw [lab_eq hq, lab_eq hq', e1, e2, h3, h3']
    show (before (len 2 t) d.out p.1).toReal < (before (len 2 t) d.out p'.1).toReal ↔ _ ∨ (0 = 0 ∧ (d.piece (ix k)).a .left < (d.piece (ix k')).a .left)
    rw [← hT.before_iff hp hp', h.order hp hp']
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (lt_irrefl _)) fun h => h.2⟩
  · obtain ⟨p, -, -, e1, hg, -, -⟩ := en hq
    rw [e1]; exact md_nrm hg
  · exact hT.nb_cl.map fun k q hq => by
      obtain ⟨m, p, hp, -, -, rfl⟩ := cl_some hq
      exact len_nrm (hG m p hp) t

end CriticalFK.P467
