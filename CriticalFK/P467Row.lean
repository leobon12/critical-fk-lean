import CriticalFK.P467Sel
import CriticalFK.P467Fam

/-! P467, part 10: the Borel map `row s t (x, c)`: canonical list of the pieces of `x` on the side `s` of `c`, numbered by the bank `t`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S13C2 (gap)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- The good curves as families with one member. -/
def G1 : Set (Fin 1 → Curve) := {f | f 0 ∈ Gc}
theorem meas_G1 : MeasurableSet G1 := (measurable_pi_apply 0) meas_Gc

theorem G1_walls (s : Side) {f : Fin 1 → Curve} (h : f ∈ G1) : S13C0.GoodWalls (walls (sideOf s) f) := by
  have e : f = fun _ => f 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hg := good_Gc h
  rw [e]; exact S13R3.wl_good ⟨hg.1, hg.2⟩ s

def Sl (s : Side) : S13C2.Sel 2 hWin (walls (sideOf s)) G1 := Classical.choice (S13C2.exists_Sel 2 (S13C2.measurable_walls _) meas_G1 fun _ h => G1_walls s h)

theorem exists_psi (s : Side) (j : ℕ) : ∃ Φ : HField × (Fin 1 → Curve) → HField, Measurable Φ ∧ ∀ g, ∀ c ∈ (Sl s).D j, Φ (g, c) = chg 0 hWin (localCoord ((Sl s).σ j c).map) g :=
  S13C2.exists_field 0 ((Sl s).measD j) ((Sl s).measσ j) ((Sl s).code j)
/-- ψ in the piece number `j`. -/
def Ps (s : Side) (j : ℕ) : HField × (Fin 1 → Curve) → HField := (exists_psi s j).choose
theorem measurable_Ps (s : Side) (j : ℕ) : Measurable (Ps s j) := (exists_psi s j).choose_spec.1
theorem Ps_eq (s : Side) (j : ℕ) (g : HField) {c : Fin 1 → Curve} (hc : c ∈ (Sl s).D j) : Ps s j (g, c) = chg 0 hWin (localCoord ((Sl s).σ j c).map) g :=
  (exists_psi s j).choose_spec.2 g c hc

theorem measurable_raw : Measurable fun q : Duo × Curve => Cut.raw (q.1.1, q.2) := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold Cut.raw RawChain.single
  by_cases hn : n = 0
  · subst hn; simp only [ite_true]
    exact measurable_some.comp (measurable_const.prodMk (measurable_fst.fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)))
  · simp only [hn, ite_false]; exact measurable_const

/-- A Borel list of the pieces with both fields. -/
def rawd (s : Side) (q : Duo × Curve) : RawChain Duo := fun m =>
  if (Sl s).Occ (Cut.raw (q.1.1, q.2)) m then
    some ((Sl s).L (Cut.raw (q.1.1, q.2)) m, ((Sl s).Φ m.unpair.2 (q.1.1, fun _ => q.2), Ps s m.unpair.2 (q.1.2, fun _ => q.2))) else none

theorem measurable_rawd (s : Side) : Measurable (rawd s) := by
  have hw := S13C2.measurable_walls (n := 1) (sideOf s)
  have mc : Measurable fun q : Duo × Curve => (fun _ : Fin 1 => q.2) := measurable_pi_iff.2 fun _ => measurable_snd
  refine measurable_pi_iff.2 fun m => Measurable.ite (measurable_raw ((Sl s).meas_Occ hw m)) (measurable_some.comp ?_) measurable_const
  exact (((Sl s).meas_L hw m).comp measurable_raw).prodMk ((((Sl s).measΦ _).comp (measurable_fst.fst.prodMk mc)).prodMk ((measurable_Ps s _).comp (measurable_fst.snd.prodMk mc)))

/-- The list of the library. -/
def dt (s : Side) (x : Duo) (c : Curve) : CutData := (Sl s).data (Cut.raw (x.1, c))

theorem gap_ne (s : Side) (c : Fin 1 → Curve) : points (gap hWin (walls (sideOf s) c)) ≠ univ := fun h => by
  have h0 : (0 : ℂ) ∈ points (gap hWin (walls (sideOf s) c)) := h ▸ mem_univ _
  have h1 : 0 < (0 : ℂ).im := h0.1
  simp at h1

variable {s t : Side} {x : Duo} {c : Curve}

theorem dt_lst (hc : c ∈ Gc) : Lst s x c (dt s x c) := by
  refine (Sl s).data_of (S13C0.labelled_single _) (fun j l h c' hj => ?_) fun c' _ => gap_ne s c'
  obtain ⟨-, e⟩ := S13C0.single_eq hj
  rw [Prod.mk.injEq] at e
  rw [← e.2]; exact hc

theorem rawd_eq : rawd s (x, c) = duos (dt s x c) x.2 := by
  funext m
  show (if (Sl s).Occ (Cut.raw (x.1, c)) m then _ else _) = ((Sl s).out (Cut.raw (x.1, c)) m).map _
  unfold S13C2.Sel.out
  split_ifs with hO
  · obtain ⟨h1, h2⟩ := (Sl s).some_of hO
    obtain ⟨-, e⟩ := S13C0.single_eq h1
    show some _ = some _
    have e1 : ((Sl s).dat (Cut.raw (x.1, c)) m).2.1 = x.1 := congrArg Prod.fst e.symm
    have e2 : ((Sl s).dat (Cut.raw (x.1, c)) m).2.2 = fun _ => c := congrArg Prod.snd e.symm
    refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
    · show (Sl s).Φ _ _ = (Sl s).Φ _ (((Sl s).dat (Cut.raw (x.1, c)) m).2.1, ((Sl s).dat (Cut.raw (x.1, c)) m).2.2)
      rw [e1, e2]
    · have h3 := h2.1
      show Ps s _ _ = pullAdd hWin (localCoord ((Sl s).σ m.unpair.2 ((Sl s).dat (Cut.raw (x.1, c)) m).2.2).map) (fun _ => 0) x.2
      rw [e2] at h3 ⊢
      rw [Ps_eq s _ _ h3, chg_zero]
  · rfl

/-- **The canonical list of the pieces.** -/
def row (s t : Side) (q : Duo × Curve) : RawChain Duo := (cl (fun y : Duo => len 2 t y.1) (rawd s q)).map nrmD
theorem measurable_row (s t : Side) : Measurable (row s t) :=
  (RawChain.measurable_map measurable_nrmD).comp ((measurable_cl ((P291.measurable_len t).comp measurable_fst)).comp (measurable_rawd s))

theorem side_dt (hc : c ∈ Gc) (h : HField) (ψ : HField) : Cut.side 2 s (h, c) = plainBeads 2 (dt s (h, ψ) c).out :=
  P291.side_eq (p := (h, c)) (good_Gc hc) (d := fun s => dt s (h, ψ) c) (fun s => dt_lst (x := (h, ψ)) hc) s

/-- **For good cuts**: one numbered list, for all ψ. -/
theorem row_spec (hc : c ∈ Gc) {h : HField} (hT : Cut.side 2 s (h, c) ∈ T0 t) : ∃ e : CutData, (∀ ψ, Lst s (h, ψ) c e) ∧ Numbered t e ∧
    (∀ ψ, row s t ((h, ψ), c) = duos e ψ) ∧ can t (Cut.side 2 s (h, c)) = e.out ∧ ∀ m p, e.out m = some p → p.2 ∈ G0 := by
  rw [side_dt hc h 0, mem_T0] at hT
  obtain ⟨e, h1, h2, h3⟩ := exists_num (dt_lst (x := (h, 0)) hc) hT.1 hT.2
  refine ⟨e, fun ψ => h1, h2, fun ψ => ?_, ?_, fun m p hp => ?_⟩
  · have := num_unique (x := (h, ψ)) h1 (dt_lst hc) (good_Gc hc) hT.1 h2
    rw [this]; unfold row; rw [rawd_eq]
  · rw [side_dt hc h 0, can_plain t hT.1, h3]
  · rw [h3] at hp
    obtain ⟨q, hq, rfl⟩ := map_some hp
    exact nrm_mem (cl_mem hT.1 hq)

/-- **`S44.cutList` is `row`.** -/
theorem cutList_row (hc : c ∈ Gc) (hT : Cut.side 2 s (x.1, c) ∈ T0 t) : Lst s x c (cutList s t x c) ∧ Numbered t (cutList s t x c) ∧ duos (cutList s t x c) x.2 = row s t (x, c) := by
  obtain ⟨e, h1, h2, h3, -⟩ := row_spec hc hT
  have H : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧ Numbered t d := ⟨e, h1 x.2, h2⟩
  have e1 : cutList s t x c = H.choose := dite_eq_left H
  rw [e1]
  refine ⟨H.choose_spec.1, H.choose_spec.2, ?_⟩
  rw [side_dt hc x.1 x.2, mem_T0] at hT
  rw [num_unique H.choose_spec.1 (dt_lst hc) (good_Gc hc) hT.1 H.choose_spec.2]
  unfold row; rw [rawd_eq]

/-- The vertices of S44. -/
theorem piece_row {v : Node} (hc : c ∈ Gc) (hT : Cut.side 2 s (v.duo.1, c) ∈ T0 t) (k : ℕ) :
    (v.piece s t c k).map (fun w => (w.label, w.duo)) = row s t (v.duo, c) k := by
  rw [← (cutList_row (x := v.duo) hc hT).2.2]
  show Option.map _ (((cutList s t v.duo c).out k).map _) = ((cutList s t v.duo c).out k).map _
  cases (cutList s t v.duo c).out k <;> rfl

end CriticalFK.P467
