import CriticalFK.P1039Chart
import CriticalFK.P467Base
import CriticalFK.P432Nest

/-! P1039, part 2: the canonical list of the pieces with their charts, `rowC`, is a Borel function of surface and line, and `S44.cutList` is this list.
The proofs follow `P467Sel`, `P467Row`, with the chart as one more component of the entries. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1039
open S41 S44 P467
open P990 (K Chart DiskCode chartMap chartMap_coe chartMap_cont chartMap_maps)

variable {s t : Side} {x : Duo} {c : Curve} {d d' : CutData}

theorem piece_ok {p : Piece} (hp : PieceAt s c p) : ContinuousOn p.F K ∧ MapsTo p.F K K := by
  have h := (hp.2 .left).1.1
  refine ⟨h.2, fun z hz => ?_⟩
  have h1 := h.2.image_closure ⟨z, hz, rfl⟩
  exact closure_mono (h.1.2.2.1.image_eq.subset.trans (S13S1.sub_half hp)) h1

/-- Two charts of one piece differ by a dilation, on the closed half-plane; the fields differ by the same dilation. -/
theorem charts_K (hc : Good c) {p q : Piece} (hp : PieceAt s c p) (hq : PieceAt s c q) (hU : p.U = q.U) (x : Duo) :
    ∃ a : ℝ, 0 < a ∧ p.a = q.a ∧ EqOn p.F (q.F ∘ dilation a) K ∧ pc p x = dd a (pc q x) := by
  obtain ⟨a, ha, h1, -, -, h3, -⟩ := S13C0.determined (S13R3.wl_good ⟨hc.1, hc.2⟩ s) hp hq hU S13C1.pole_notMem_half
  have h4 : EqOn p.F (q.F ∘ dilation a) half := by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz
  have o := dil_ok (Real.log a)
  rw [Real.exp_log ha] at o
  refine ⟨a, ha, h3, h4.of_subset_closure (piece_ok hp).1 ((piece_ok hq).1.comp o.1 o.2) subset_closure subset_rfl, ?_⟩
  have k : ∀ γ : ℝ, ∀ h : HField, chg γ hWin (localCoord p.F) h = chg γ hWin (mulChart a) (chg γ hWin (localCoord q.F) h) := fun γ h => by
    rw [← S12E1.field_dil (x := ⟨0, c, 0, 0⟩) (s := s) ha hq h]
    refine S13C0.chg_congr h fun z hz => ?_
    show value (p.F (pt z)) = value (q.F (pt (a * z)))
    rw [h1 z hz]
  refine Prod.ext (k 2 x.1) ?_
  have := k 0 x.2
  rw [chg_zero, chg_zero, chg_zero] at this
  exact this

/-! ## Normalization -/

/-- Chart and fields in the canonical dilation. -/
def nrmC (p : DiskCode) : DiskCode := (p.1.comp (dilE (Real.log (md p.2.1))), nrmD p.2)

theorem measurable_nrmC : Measurable nrmC :=
  (measurable_comp.comp (measurable_fst.prodMk (measurable_dilE.comp (Real.measurable_log.comp (measurable_md.comp measurable_snd.fst))))).prodMk
    (measurable_nrmD.comp measurable_snd)

theorem nrmC_of_md {p : DiskCode} (hh : p.2.1 ∈ G0) (h1 : md p.2.1 = 1) : nrmC p = p := by
  refine Prod.ext ?_ (nrmD_of_md hh h1)
  show p.1.comp (dilE (Real.log (md p.2.1))) = p.1
  rw [h1, Real.log_one]
  refine ContinuousMap.ext fun z => ?_
  show p.1 (dilE 0 z) = p.1 z
  congr 1
  refine Subtype.ext ?_
  show (ch _ z : Sph) = z
  rw [ch_apply (dil_ok 0), Real.exp_zero, P609.dil_one]; rfl

/-- The pair of a piece with its chart. -/
def cc (p : Piece) (x : Duo) : DiskCode := (ch p.F, pc p x)

theorem nrmC_cc (hc : Good c) {p q : Piece} (hp : PieceAt s c p) (hq : PieceAt s c q) (hU : p.U = q.U) (hG : (pc q x).1 ∈ G0) :
    nrmC (cc p x) = nrmC (cc q x) := by
  obtain ⟨a, ha, -, h1, h2⟩ := charts_K hc hp hq hU x
  refine Prod.ext (ContinuousMap.ext fun z => Subtype.ext ?_) ?_
  · show (ch p.F (dilE (Real.log (md (pc p x).1)) z) : Sph) = ch q.F (dilE (Real.log (md (pc q x).1)) z)
    have m0 : 0 < md (pc q x).1 := md_pos hG
    have e : md (pc p x).1 = a⁻¹ * md (pc q x).1 := by rw [h2]; exact md_dl hG ha
    have m1 : 0 < md (pc p x).1 := by rw [e]; exact mul_pos (inv_pos.2 ha) m0
    rw [ch_apply (piece_ok hp), ch_apply (piece_ok hq), h1 (Subtype.property _)]
    show q.F (dilation a (ch _ z : Sph)) = q.F (ch _ z : Sph)
    rw [ch_apply (dil_ok _), ch_apply (dil_ok _), Real.exp_log m0, Real.exp_log m1]
    congr 1
    show (dilation a ∘ dilation _) (z : Sph) = _
    rw [P609.dil_comp, e, mul_inv_cancel_left₀ ha.ne']
  · show nrmD (pc p x) = nrmD (pc q x)
    rw [h2, nrmD_dd ha]

/-! ## Lists with charts -/

/-- The list with charts and both fields. -/
def chd (d : CutData) (ψ : HField) : RawChain DiskCode := fun m => (d.out m).map fun p => (p.1, (ch (d.piece m).F, (p.2, psiIn (d.piece m) ψ)))

theorem chd_eq (h : Lst s x c d) {m : ℕ} {p : ℝ × HField} (hm : d.out m = some p) : chd d x.2 m = some (p.1, cc (d.piece m) x) := by
  unfold chd; rw [hm]
  show some (p.1, (ch (d.piece m).F, (p.2, psiIn (d.piece m) x.2))) = _
  rw [(h.entry hm).2.2]; rfl

theorem chd_some {m : ℕ} {q : ℝ × DiskCode} (h : Lst s x c d) (hq : chd d x.2 m = some q) : ∃ p, d.out m = some p ∧ q = (p.1, cc (d.piece m) x) := by
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hq
  exact ⟨p, hp, Option.some.inj (hq.symm.trans (chd_eq h hp))⟩

theorem sameC (h : Lst s x c d) (h' : Lst s x c d') (hc : Good c) (hG : ∀ m p, d'.out m = some p → p.2 ∈ G0) :
    SameChain ((chd d x.2).map nrmC) ((chd d' x.2).map nrmC) := by
  have is : ∀ (d : CutData) m, ((chd d x.2).map nrmC m).isSome ↔ (d.out m).isSome := fun d m => by simp [RawChain.map, chd]
  have gt : ∀ {d : CutData}, Lst s x c d → ∀ {m : ℕ} (hm : ((chd d x.2).map nrmC m).isSome), ∃ p, d.out m = some p ∧ ((chd d x.2).map nrmC m).get hm = (p.1, nrmC (cc (d.piece m) x)) := fun {d} h {m} hm => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((is d m).1 hm)
    exact ⟨p, hp, Option.get_of_eq_some _ (map_eq (chd_eq h hp))⟩
  have ex : ∀ {d d' : CutData}, Lst s x c d → Lst s x c d' → ∀ m : {m // ((chd d x.2).map nrmC m).isSome}, ∃ n : {n // ((chd d' x.2).map nrmC n).isSome},
      (d'.piece n).U = (d.piece m).U ∧ (d'.piece n).a = (d.piece m).a := fun {d d'} h h' m => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((is d m).1 m.2)
    obtain ⟨n, q, hq, h1, h2, -⟩ := h.corr h' hc hp
    exact ⟨⟨n, (is d' n).2 (by rw [hq]; rfl)⟩, h1, h2⟩
  choose f hf using ex h h'
  choose g hg using ex h' h
  have in1 : ∀ {d : CutData}, Lst s x c d → ∀ m n : {m // ((chd d x.2).map nrmC m).isSome}, (d.piece m).U = (d.piece n).U → m = n := fun {d} h m n hU => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((is d m).1 m.2)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((is d n).1 n.2)
    exact Subtype.ext (h.inj hp hq hU)
  refine ⟨⟨f, g, fun m => in1 h _ _ ((hg _).1.trans (hf _).1), fun n => in1 h' _ _ ((hf _).1.trans (hg _).1)⟩, fun m => ?_, fun m n => ?_⟩
  · obtain ⟨p, hp, e1⟩ := gt h m.2
    obtain ⟨q, hq, e2⟩ := gt h' (f m).2
    show _ = (((chd d' x.2).map nrmC (f m)).get _).2
    rw [e1, e2]
    refine nrmC_cc hc (h.entry hp).2.1 (h'.entry hq).2.1 (hf m).1.symm ?_
    have := hG _ q hq
    rwa [(h'.entry hq).2.2] at this
  · obtain ⟨p, hp, e1⟩ := gt h m.2
    obtain ⟨q, hq, e2⟩ := gt h n.2
    obtain ⟨p', hp', e1'⟩ := gt h' (f m).2
    obtain ⟨q', hq', e2'⟩ := gt h' (f n).2
    show _ ↔ (((chd d' x.2).map nrmC (f m)).get _).1 < (((chd d' x.2).map nrmC (f n)).get _).1
    rw [e1, e2, e1', e2']
    show p.1 < q.1 ↔ p'.1 < q'.1
    rw [h.order hp hq, h'.order hp' hq', (hf m).2, (hf n).2]

/-- The length by which the pieces are numbered. -/
def lC (t : Side) (p : DiskCode) : ℝ≥0∞ := len 2 t p.2.1
theorem measurable_lC (t : Side) : Measurable (lC t) := (P291.measurable_len t).comp measurable_snd.fst

theorem nb_chd {ψ : HField} (h : Nb (len 2 t) d.out) : Nb (lC t) (chd d ψ) := by
  intro k q hq
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨h1, h2⟩ := h k p hp
  have e : before (lC t) (chd d ψ) p.1 = before (len 2 t) d.out p.1 := tsum_congr fun n => by
    show ((d.out n).map _).elim _ _ = _
    cases d.out n <;> rfl
  refine ⟨by rw [e]; exact h1, fun j hj => ?_⟩
  obtain ⟨q, hq, h3⟩ := h2 j hj
  exact ⟨(q.1, (ch (d.piece j).F, (q.2, psiIn (d.piece j) ψ))), by simp [chd, hq], h3⟩

/-- **Uniqueness**: a numbered list is the canonical list of any list, charts included. -/
theorem num_uniqueC (h : Lst s x c d) (h' : Lst s x c d') (hc : Good c) (hG : ∀ m p, d'.out m = some p → p.2 ∈ G0) (hn : Numbered t d) :
    chd d x.2 = (cl (lC t) (chd d' x.2)).map nrmC := by
  obtain ⟨h1, h2⟩ := num_iff.1 hn
  have hG' : ∀ m p, d.out m = some p → p.2 ∈ G0 := fun m p hp => by
    obtain ⟨n, q, hq, -, -, a, ha, e⟩ := h.corr h' hc hp
    have e1 := hG n q hq
    rw [(h'.entry hq).2.2] at e1
    rw [(h.entry hp).2.2]
    have e2 : (pc (d'.piece n) x).1 = dl a (pc (d.piece m) x).1 := congrArg Prod.fst e
    exact (dl_G0 ha).1 (e2 ▸ e1)
  have e : (chd d x.2).map nrmC = chd d x.2 := by
    funext m
    cases hm : chd d x.2 m with
    | none => exact map_none hm
    | some q =>
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [map_eq hm]
      exact congrArg some (Prod.ext rfl (nrmC_of_md (hG' m p hp) (h1 m p hp)))
  have k1 := cl_same (ℓ := lC t) (sameC h h' hc hG)
  rw [e, cl_of_nb (nb_chd h2), cl_map (ℓ := lC t) fun n q hq => ?_] at k1
  · exact k1
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
    show len 2 t (nrmD _).1 = _
    rw [nrmD_fst]; exact len_nrm (hG n p hp) t

/-! ## The Borel list -/

/-- The list `rawd` with the charts of the measurable uniformizations. -/
def rawc (s : Side) (q : Duo × Curve) : RawChain DiskCode := fun m =>
  (rawd s q m).map fun p => (p.1, (toK ((Sl s).σ m.unpair.2 fun _ => q.2).2.2.1, p.2))

theorem measurable_rawc (s : Side) : Measurable (rawc s) := by
  have mc : Measurable fun q : Duo × Curve => (fun _ : Fin 1 => q.2) := measurable_pi_iff.2 fun _ => measurable_snd
  refine measurable_pi_iff.2 fun m => ?_
  have h1 : Measurable fun q : Duo × Curve => toK ((Sl s).σ m.unpair.2 fun _ => q.2).2.2.1 :=
    measurable_toK.comp (((Sl s).measσ _).comp mc).snd.snd.fst
  have h := meas_elim (o := fun q => rawd s q m) (c := fun _ => (none : Option (ℝ × DiskCode)))
    (f := fun r : (ℝ × Duo) × (Duo × Curve) => some (r.1.1, (toK ((Sl s).σ m.unpair.2 fun _ => r.2.2).2.2.1, r.1.2)))
    ((measurable_pi_apply m).comp (measurable_rawd s)) measurable_const
    (measurable_some.comp (measurable_fst.fst.prodMk ((h1.comp measurable_snd).prodMk measurable_fst.snd)))
  refine (congrArg Measurable (funext fun q => ?_)).mp h
  show _ = (rawd s q m).map _
  cases rawd s q m <;> rfl

theorem rawc_eq (hc : c ∈ Gc) : rawc s (x, c) = chd (dt s x c) x.2 := by
  funext m
  show (rawd s (x, c) m).map _ = _
  rw [rawd_eq]
  unfold duos chd
  cases hm : (dt s x c).out m with
  | none => rfl
  | some p =>
    have hO : (Sl s).Occ (Cut.raw (x.1, c)) m := by
      by_contra hn
      have : (dt s x c).out m = none := ite_eq_right hn
      rw [this] at hm; cases hm
    obtain ⟨h1, -⟩ := (Sl s).some_of hO
    obtain ⟨-, e⟩ := S13C0.single_eq h1
    have e2 : ((Sl s).dat (Cut.raw (x.1, c)) m).2.2 = fun _ => c := congrArg Prod.snd e.symm
    have h2 := piece_ok ((dt_lst hc).entry hm).2.1
    have h3 : ch ((dt s x c).piece m).F = toK ((Sl s).σ m.unpair.2 fun _ => c).2.2.1 := by
      refine ch_toK h2 _ fun z => ?_
      show ((Sl s).σ m.unpair.2 ((Sl s).dat (Cut.raw (x.1, c)) m).2.2).map z = _
      rw [e2]; exact S13C2.Code.map_eq _ z.2
    show some _ = some _
    rw [h3]

/-- **The canonical list of the pieces with their charts.** -/
def rowC (s t : Side) (q : Duo × Curve) : RawChain DiskCode := (cl (lC t) (rawc s q)).map nrmC
theorem measurable_rowC (s t : Side) : Measurable (rowC s t) :=
  (RawChain.measurable_map measurable_nrmC).comp ((measurable_cl (measurable_lC t)).comp (measurable_rawc s))

/-- **`S44.cutList` with its charts is `rowC`.** -/
theorem cutList_rowC (hc : c ∈ Gc) (hT : Cut.side 2 s (x.1, c) ∈ T0 t) : chd (cutList s t x c) x.2 = rowC s t (x, c) := by
  obtain ⟨h1, h2, -⟩ := cutList_row hc hT
  rw [side_dt hc x.1 x.2, mem_T0] at hT
  rw [num_uniqueC h1 (dt_lst hc) (good_Gc hc) hT.1 h2]
  unfold rowC; rw [rawc_eq hc]

end CriticalFK.P1039
