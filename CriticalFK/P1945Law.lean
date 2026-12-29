import CriticalFK.P1945Birth

/-! P1945, part 8: **the clause `birth`** (`birth_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open S44 (levelLaw)
open P1854 P650 P1940
open K13 (depth)

variable {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ}

/-- The chart which is picked is that of a cell with this caller. -/
theorem first_cell (h : firstCell S τ n = some A) : BornAt S τ A ∧ Cell S τ A n ∧ pick S τ n = P1854.chartAt S τ A :=
  ⟨(first_iff.1 h).1.1, (first_iff.1 h).1.2, by unfold pick; rw [h]⟩

theorem first_some (g : Good S τ) (h : K13.Met S.bare n) : ∃ A, firstCell S τ n = some A := by
  obtain ⟨A, hA⟩ := g.callers.onto n h
  cases e : firstCell S τ n with
  | some B => exact ⟨B, rfl⟩
  | none =>
    exfalso
    have g' : ∃ k : ℕ, ∃ A : Adr, Encodable.encode A = k ∧ BornAt S τ A ∧ Cell S τ A n := ⟨_, A, rfl, hA⟩
    have h2 : firstCell S τ n = some (Nat.find_spec g').choose := dite_eq_left g'
    exact Option.some_ne_none _ (h2.symm.trans e)

/-- The scalar field of a caller in its own chart. -/
theorem pick_scalar (h : firstCell S τ n = some A) : S11.unitScalar depth (pairBase S τ) 0 n =
    shift (giftAt S τ A).field ((K13.caller S.bare n).node.mean * S10.heightGap) := by
  obtain ⟨-, hc, hp⟩ := first_cell h
  refine Eq.trans ?_ hc.scalar
  show (pick S τ n).pull 0 (K13.caller S.bare n).node.field = (P1854.chartAt S τ A).pull 0 (K13.caller S.bare n).node.field
  rw [hp]

theorem meta_eq (S : Scene) (τ : Tapes) (n : ℕ) : S11.callerMetadata depth (pairBase S τ) 0 n =
    (per (pick S τ n).disk,(K13.caller S.bare n).node.mean * S10.heightGap) := rfl
theorem quantum_eq (S : Scene) (τ : Tapes) (n : ℕ) : (pairBase S τ).quantum 0 n = pick S τ n := rfl

section
variable {Λ : Measure Scene} {M : ℕ → Set Scene} {D : ℕ → Scene → Window} {m : ℕ → Scene → ℝ} (H : Setting Λ M D m)
include H

theorem met_null (n : ℕ) : NullMeasurableSet {p : Scene × Tapes | K13.Met p.1.bare n} (Λ.prod tapesLaw) :=
  (measurable_fst (H.readers.met n)).nullMeasurableSet.congr (H.spec.mono fun p hp => propext (hp n).1.symm)

theorem pair_meas : AEMeasurable (fun p : Scene × Tapes => pairBase p.1 p.2) (Λ.prod tapesLaw) := by
  have h1 : Measurable fun d : K13.Base => (K13.alone (K13.withBase d)).1 :=
    K13.alone_measurable.comp (f := fun d : K13.Base => ((K13.withBase d,pole) : K13.Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  exact h1.comp_aemeasurable (base_ae H)

theorem meta_meas (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => S11.callerMetadata depth (pairBase p.1 p.2) 0 n)
    ((Λ.prod tapesLaw).restrict {p | K13.Met p.1.bare n}) := by
  have h1 : AEMeasurable (fun p : Scene × Tapes => (per (pick p.1 p.2 n).disk,m n p.1 * S10.heightGap)) (Λ.prod tapesLaw) :=
    ((per_meas.comp P231.measurable_disk).comp_aemeasurable (picks_meas H n)).prodMk (((H.readers.mean n).comp measurable_fst).mul_const _).aemeasurable
  refine h1.restrict.congr ((ae_restrict_iff'₀ (met_null H n)).2 ?_)
  filter_upwards [H.spec] with p s hp
  rw [meta_eq, ((s n).2 hp).2]

theorem scalar_meas (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => S11.unitScalar depth (pairBase p.1 p.2) 0 n)
    ((Λ.prod tapesLaw).restrict {p | K13.Met p.1.bare n}) := by
  let g : Adr → Scene × Tapes → Fld dWin := fun A p => shift (fieldAt A p) (m n p.1 * S10.heightGap)
  have hg : ∀ A, AEMeasurable (g A) (Λ.prod tapesLaw) := fun A => Lib.N25_2.measurable_shiftMap.comp_aemeasurable
    ((fieldAt_meas H.scene H.known A).prodMk (((H.readers.mean n).comp measurable_fst).mul_const _).aemeasurable)
  have h1 : AEMeasurable (fun p : Scene × Tapes => (firstCell p.1 p.2 n).elim 0 fun A => g A p) (Λ.prod tapesLaw) :=
    first_glue H n (g := g) (g₀ := fun _ => 0) hg aemeasurable_const (fun A => .of_forall fun _ hp => by rw [hp]; rfl) (.of_forall fun p hp => by rw [hp]; rfl)
  refine h1.restrict.congr ((ae_restrict_iff'₀ (met_null H n)).2 ?_)
  filter_upwards [H.spec, H.good] with p s q hp
  obtain ⟨A, hA⟩ := first_some q hp
  rw [pick_scalar hA, ((s n).2 hp).2, hA]
  rfl

theorem disk_unit : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ A, S04.CircleLength (giftAt p.1 p.2 A).disk.1.2.2 1 := by
  refine ae_all_iff.2 fun A => (seed_pres H.scene A.1).quasiMeasurePreserving.ae (p := fun ζ : P1854.Seed => S04.CircleLength (P1940.disk A.2 ζ).1.2.2 1) ?_
  have C := (all_ae H.known A.2).1
  have := C.probi
  have e : seedLaw.map (P1940.disk A.2) = S05.K 2 1 := by
    have e := congrArg (Measure.map Prod.snd) C.dsk
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (C.mi.prodMk C.md), Measure.map_snd_prod, measure_univ, one_smul] at e
    exact e
  exact ae_of_ae_map C.md (by rw [e]; exact unit_length)

/-- **The clause `birth`.** -/
theorem birth_law (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) (n : ℕ) :
    K13.BirthMarginal ((Λ.prod tapesLaw).map fun p => (K13.alone (K13.withBase (baseOf p.1 p.2))).1) n := by
  have := H.scene.prob
  have := scene_borel
  have := P227.quantum_standard
  refine birth_of_sample (g := fun p : Scene × Tapes => pairBase p.1 p.2) (pair_meas H) n (T := {p | K13.Met p.1.bare n}) rfl (met_null H n) (meta_meas H n)
    (scalar_meas H n) (fun N mN => ?_) (fun N mN => ?_)
  · -- the disk
    let F : ℤ → (ℝ × Info) × S05.D → S11.CallerMetadata × S04.DiskState := fun z x =>
      ((|x.1.1 * x.1.2.1.2.1|,z * S10.heightGap),S08.scaleDisk ((x.1.1 * x.1.2.1.2.1) ^ 2) x.2.1)
    have mF : ∀ z, Measurable (F z) := fun z => by
      have h1 : Measurable fun x : (ℝ × Info) × S05.D => x.1.1 * x.1.2.1.2.1 := measurable_fst.fst.mul measurable_fst.snd.fst.snd.fst
      exact (h1.abs.prodMk measurable_const).prodMk (P494.measurable_scaleDisk.comp ((h1.pow_const 2).prodMk measurable_snd.fst))
    have key : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ (A : Adr) (z : ℤ), S05.K 2 1 {y | (lenInfo A p,y) ∈ F z ⁻¹' N} = 0 → (lenInfo A p,diskOf A p) ∉ F z ⁻¹' N := by
      refine ae_all_iff.2 fun A => ae_all_iff.2 fun z => ?_
      have C := (all_ae H.known A.2).1
      have q := (seed_pres H.scene A.1).quasiMeasurePreserving
      exact avoid ((measurable_fst.snd.fst).aemeasurable.prodMk (C.mi.comp_quasiMeasurePreserving q)) (C.md.comp_quasiMeasurePreserving q)
        (disk_fresh H.scene H.known A) (mF z mN)
    filter_upwards [key, H.good, hN, disk_unit H] with p k q hn hu hp h0
    obtain ⟨A, hA⟩ := first_some q hp
    obtain ⟨hb, hc, he⟩ := first_cell hA
    obtain ⟨z, hz⟩ := mean_int q.field hp
    have hr : lenAt p.1 p.2 A ≠ 0 := fun h => absurd (len_ne (born_good hn hb).1) (by rw [h]; norm_num)
    have e1 : (pick p.1 p.2 n).disk = S08.scaleDisk (lenAt p.1 p.2 A ^ 2) (diskOf A p).1 := by rw [he]; rfl
    have e2 : S11.callerMetadata depth (pairBase p.1 p.2) 0 n = (|lenAt p.1 p.2 A|,z * S10.heightGap) := by
      rw [meta_eq, hz, e1]
      exact congrArg (fun t => (t,(z : ℝ) * S10.heightGap)) (per_scale hr (hu A))
    have e3 : ((pairBase p.1 p.2).quantum 0 n).disk = S08.scaleDisk (lenAt p.1 p.2 A ^ 2) (diskOf A p).1 := e1
    rw [e2] at h0 ⊢
    rw [e3]
    refine k A z ?_
    have m1 : Measurable fun d : S05.D => S08.scaleDisk (lenAt p.1 p.2 A ^ 2) d.1 := (P494.measurable_scaleAt _).comp measurable_fst
    change S04.criticalDisk |lenAt p.1 p.2 A| _ = 0 at h0
    have m2 : MeasurableSet {y : S04.DiskState | ((|lenAt p.1 p.2 A|,(z : ℝ) * S10.heightGap),y) ∈ N} := measurable_prodMk_left mN
    rw [scaled_law hr, Measure.map_apply m1 m2] at h0
    exact h0
  · -- the field
    let F : Adr → ℤ → Shown × Fld dWin → (S11.CallerMetadata × S11.QuantumChart) × Fld dWin := fun A z x =>
      (((per (chartOf A.1 x.1).disk,z * S10.heightGap),chartOf A.1 x.1),shift x.2 (z * S10.heightGap))
    have mF : ∀ A z, Measurable (F A z) := fun A z => by
      have h1 : Measurable fun x : Shown × Fld dWin => chartOf A.1 x.1 := (chartOf_meas A.1).comp measurable_fst
      exact ((((per_meas.comp P231.measurable_disk).comp h1).prodMk measurable_const).prodMk h1).prodMk
        (Lib.N25_2.measurable_shiftMap.comp (measurable_snd.prodMk measurable_const))
    have key : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ (A : Adr) (z : ℤ), levelLaw 0 {y | (shownAt A p,y) ∈ F A z ⁻¹' N} = 0 → (shownAt A p,fieldAt A p) ∉ F A z ⁻¹' N :=
      ae_all_iff.2 fun A => ae_all_iff.2 fun z => avoid (shown_meas H.scene H.known A) (fieldAt_meas H.scene H.known A) (field_fresh H.scene H.known A) (mF A z mN)
    filter_upwards [key, H.good, ae_all_iff.2 fun A => chart_eq H.scene H.known A] with p k q hc' hp h0
    obtain ⟨A, hA⟩ := first_some q hp
    obtain ⟨hb, hc, he⟩ := first_cell hA
    obtain ⟨z, hz⟩ := mean_int q.field hp
    have e1 : pick p.1 p.2 n = chartOf A.1 (shownAt A p) := he.trans (hc' A)
    have e2 : S11.callerMetadata depth (pairBase p.1 p.2) 0 n = (per (chartOf A.1 (shownAt A p)).disk,z * S10.heightGap) := by rw [meta_eq, hz, e1]
    have e3 : (pairBase p.1 p.2).quantum 0 n = chartOf A.1 (shownAt A p) := e1
    have e4 : S11.unitScalar depth (pairBase p.1 p.2) 0 n = shift (fieldAt A p) (z * S10.heightGap) := by rw [pick_scalar hA, hz]; rfl
    rw [e2, e3] at h0 ⊢
    rw [e4]
    refine k A z ?_
    have m1 : Measurable fun k : Fld dWin => shift k (z * S10.heightGap) := Lib.N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    change levelLaw (z * S10.heightGap) _ = 0 at h0
    have m2 : MeasurableSet {y : Fld dWin | (((per (chartOf A.1 (shownAt A p)).disk,(z : ℝ) * S10.heightGap),chartOf A.1 (shownAt A p)),y) ∈ N} :=
      measurable_prodMk_left mN
    rw [← shift_free, Measure.map_apply m1 m2] at h0
    exact h0
end

end CriticalFK.P1945
#print axioms CriticalFK.P1945.birth_law
