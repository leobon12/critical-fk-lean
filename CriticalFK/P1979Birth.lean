import CriticalFK.P1979Charts

/-! P1979: **the clause `birth` for the scene with the new length** (`birth_unit`), as `P1945.birth_law`: the disk at an address is a critical disk given the new length
(`change_len`), its field is free given the frame of the scene, which knows the new length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open S44 (levelLaw)
open P1854 P650 P1940
open P1945 (Setting Shown shownAt fieldAt diskOf frameOf chartOf chartOf_meas per per_meas per_scale avoid seedAt birth_of_sample met_null scalar_meas scaled_law shift_free
  first_some first_cell pick_scalar meta_eq mean_int disk_unit disk_fresh field_fresh shown_meas fieldAt_meas chart_eq)
open K13 (depth)
open S11 (QuantumChart)

/-- The scalar field of a caller does not see the length. -/
theorem scalar_same {S : Scene} {τ : Tapes} {s : ℝ} (hs : 0 < s) (h0 : 0 < S.len) (hN : NodesAt S τ) (n : ℕ) :
    S11.unitScalar depth (pairBase (resize s S) τ) 0 n = S11.unitScalar depth (pairBase S τ) 0 n := by
  show (pick (resize s S) τ n).pull 0 (K13.caller S.bare n).node.field = (pick S τ n).pull 0 (K13.caller S.bare n).node.field
  rw [pick_eq hs h0 hN]
  unfold regrow
  split_ifs <;> rfl

/-- The new length, read from the frame. -/
def frameLen (x : P1945.Frame) : ℝ := 1 / Real.sqrt (((x.2.1 false).1.2.1 univ : ℝ) + ((x.2.1 true).1.2.1 univ : ℝ))
theorem frameLen_meas : Measurable frameLen := by
  have h : ∀ b, Measurable fun x : P1945.Frame => ((x.2.1 b).1.2.1 univ : ℝ) := fun b => by
    have h1 : Measurable fun x : P1945.Frame => (x.2.1 b).1.2.1 := ((measurable_pi_apply b).comp measurable_snd.fst).fst.snd.fst
    exact (((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp h1)).ennreal_toNNReal).coe_nnreal_real
  exact (by fun_prop : Measurable fun x : ℝ => 1 / Real.sqrt x).comp ((h false).add (h true))
theorem frameLen_eq (S : Scene) : frameLen (frameOf S) = unitLen S := rfl

/-- The chart of the new scene, read from frame and state. -/
def newChart (b : Bool) (x : Shown) : QuantumChart := regrow (frameLen x.1 / x.1.1) (chartOf b x)
theorem newChart_meas (b : Bool) : Measurable (newChart b) :=
  regrow_meas.comp (((frameLen_meas.comp measurable_fst).div measurable_fst.fst).prodMk (chartOf_meas b))

section
variable {Λ Λ' : Measure Scene} {M : ℕ → Set Scene} {D : ℕ → Scene → Window} {m : ℕ → Scene → ℝ} (H : Setting Λ M D m) (hs : IsSeen Λ Λ')
  (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2)
include H hs hN

theorem scalar_seen (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => S11.unitScalar depth (pairBase (unit p.1) p.2) 0 n)
    ((Λ'.prod tapesLaw).restrict {p | K13.Met p.1.bare n}) := by
  refine ((scalar_meas H n).mono_ac (hs.two.restrict _)).congr (ae_restrict_of_ae ?_)
  filter_upwards [old_ae H.scene hs hN] with p a
  exact (scalar_same a.1 a.2.1 a.2.2 n).symm

variable (hC : ChartLaws Λ)
include hC

theorem pair_seen : AEMeasurable (fun p : Scene × Tapes => pairBase (unit p.1) p.2) (Λ'.prod tapesLaw) := by
  have h1 : Measurable fun d : K13.Base => (K13.alone (K13.withBase d)).1 :=
    K13.alone_measurable.comp (f := fun d : K13.Base => ((K13.withBase d,pole) : K13.Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have h2 : AEMeasurable (fun p : Scene × Tapes => baseOf (unit p.1) p.2) (Λ'.prod tapesLaw) :=
    ((P1945.field_meas.comp unit_meas).comp measurable_fst).aemeasurable.prodMk (((P1854.real_meas.comp unit_meas).comp measurable_fst).aemeasurable.prodMk
      (((P1945.wall_meas.comp unit_meas).comp measurable_fst).aemeasurable.prodMk (aemeasurable_pi_iff.2 (picks_seen H.scene hs hN hC))))
  exact h1.comp_aemeasurable h2

theorem meta_seen (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => S11.callerMetadata depth (pairBase (unit p.1) p.2) 0 n)
    ((Λ'.prod tapesLaw).restrict {p | K13.Met p.1.bare n}) := by
  have h1 : AEMeasurable (fun p : Scene × Tapes => (per (pick (unit p.1) p.2 n).disk,m n p.1 * S10.heightGap)) (Λ'.prod tapesLaw) :=
    ((per_meas.comp P231.measurable_disk).comp_aemeasurable (picks_seen H.scene hs hN hC n)).prodMk (((H.readers.mean n).comp measurable_fst).mul_const _).aemeasurable
  refine h1.restrict.congr ((ae_restrict_iff'₀ ((met_null H n).mono_ac hs.two)).2 ?_)
  filter_upwards [hs.two.ae_le H.spec] with p s hp
  have e : (K13.caller (unit p.1).bare n).node.mean = m n p.1 := ((s n).2 hp).2
  rw [meta_eq, e]

/-- **The disk and the field of a caller, with the new length.** -/
theorem birth_seen (n : ℕ) : K13.BirthMarginal ((Λ'.prod tapesLaw).map fun p => pairBase (unit p.1) p.2) n := by
  have := hs.prob
  have := sample_borel
  have := P227.quantum_standard
  refine birth_of_sample (g := fun p : Scene × Tapes => pairBase (unit p.1) p.2) (pair_seen H hs hN hC) n (T := {p | K13.Met p.1.bare n}) rfl
    ((met_null H n).mono_ac hs.two) (meta_seen H hs hN hC n) (scalar_seen H hs hN n) (fun N mN => ?_) (fun N mN => ?_)
  · -- the disk
    let F : ℤ → (ℝ × Info) × S05.D → S11.CallerMetadata × S04.DiskState := fun z x =>
      ((|x.1.1 * x.1.2.1.2.1|,z * S10.heightGap),S08.scaleDisk ((x.1.1 * x.1.2.1.2.1) ^ 2) x.2.1)
    have mF : ∀ z, Measurable (F z) := fun z => by
      have h1 : Measurable fun x : (ℝ × Info) × S05.D => x.1.1 * x.1.2.1.2.1 := measurable_fst.fst.mul measurable_fst.snd.fst.snd.fst
      exact (h1.abs.prodMk measurable_const).prodMk (P494.measurable_scaleDisk.comp ((h1.pow_const 2).prodMk measurable_snd.fst))
    let Q : Adr → ℤ → ℝ → P1854.Seed → Prop := fun A z l ζ => S05.K 2 1 {y | ((l,info A.2 ζ),y) ∈ F z ⁻¹' N} = 0 → ((l,info A.2 ζ),P1940.disk A.2 ζ) ∉ F z ⁻¹' N
    have key : ∀ᵐ p ∂Λ'.prod tapesLaw, ∀ (A : Adr) (z : ℤ), Q A z (unitLen p.1) (seedAt A.1 p) := by
      refine ae_all_iff.2 fun A => ae_all_iff.2 fun z => change_len H.scene hs A.1 (Q := Q A z) ?_
      have C := (all_ae H.known A.2).1
      have q := (P1945.seed_pres H.scene A.1).quasiMeasurePreserving
      exact avoid ((measurable_fst.snd.fst).aemeasurable.prodMk (C.mi.comp_quasiMeasurePreserving q)) (C.md.comp_quasiMeasurePreserving q)
        (disk_fresh H.scene H.known A) (mF z mN)
    filter_upwards [key, hs.two.ae_le H.good, nodes_seen H.scene hs hN, old_ae H.scene hs hN, hs.two.ae_le (disk_unit H)] with p k q hn ho hu hp h0
    obtain ⟨A, hA0⟩ := first_some q hp
    have hA : firstCell (unit p.1) p.2 n = some A := (first_eq ho.1 ho.2.1 ho.2.2 n).trans hA0
    obtain ⟨hb, hc, he⟩ := first_cell hA
    obtain ⟨z, hz⟩ := mean_int q.field hp
    have hz' : (K13.caller (unit p.1).bare n).node.mean = z := hz
    have hr : lenAt (unit p.1) p.2 A ≠ 0 := born_len hn hb
    have e1 : (pick (unit p.1) p.2 n).disk = S08.scaleDisk (lenAt (unit p.1) p.2 A ^ 2) (diskOf A p).1 := by rw [he]; rfl
    have e2 : S11.callerMetadata depth (pairBase (unit p.1) p.2) 0 n = (|lenAt (unit p.1) p.2 A|,z * S10.heightGap) := by
      rw [meta_eq, hz', e1]
      exact congrArg (fun t => (t,(z : ℝ) * S10.heightGap)) (per_scale hr (hu A))
    have e3 : ((pairBase (unit p.1) p.2).quantum 0 n).disk = S08.scaleDisk (lenAt (unit p.1) p.2 A ^ 2) (diskOf A p).1 := e1
    rw [e2] at h0 ⊢
    rw [e3]
    refine k A z ?_
    have m1 : Measurable fun d : S05.D => S08.scaleDisk (lenAt (unit p.1) p.2 A ^ 2) d.1 := (P494.measurable_scaleAt _).comp measurable_fst
    change S04.criticalDisk |lenAt (unit p.1) p.2 A| _ = 0 at h0
    have m2 : MeasurableSet {y : S04.DiskState | ((|lenAt (unit p.1) p.2 A|,(z : ℝ) * S10.heightGap),y) ∈ N} := measurable_prodMk_left mN
    rw [scaled_law hr, Measure.map_apply m1 m2] at h0
    exact h0
  · -- the field
    let F : Adr → ℤ → Shown × Fld dWin → (S11.CallerMetadata × S11.QuantumChart) × Fld dWin := fun A z x =>
      (((per (newChart A.1 x.1).disk,z * S10.heightGap),newChart A.1 x.1),shift x.2 (z * S10.heightGap))
    have mF : ∀ A z, Measurable (F A z) := fun A z => by
      have h1 : Measurable fun x : Shown × Fld dWin => newChart A.1 x.1 := (newChart_meas A.1).comp measurable_fst
      exact ((((per_meas.comp P231.measurable_disk).comp h1).prodMk measurable_const).prodMk h1).prodMk
        (Lib.N25_2.measurable_shiftMap.comp (measurable_snd.prodMk measurable_const))
    have key : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ (A : Adr) (z : ℤ), levelLaw 0 {y | (shownAt A p,y) ∈ F A z ⁻¹' N} = 0 → (shownAt A p,fieldAt A p) ∉ F A z ⁻¹' N :=
      ae_all_iff.2 fun A => ae_all_iff.2 fun z => avoid (shown_meas H.scene H.known A) (fieldAt_meas H.scene H.known A) (field_fresh H.scene H.known A) (mF A z mN)
    filter_upwards [hs.two.ae_le key, hs.two.ae_le H.good, old_ae H.scene hs hN, hs.two.ae_le (ae_all_iff.2 fun A => chart_eq H.scene H.known A)] with p k q ho hc' hp h0
    obtain ⟨A, hA⟩ := first_some q hp
    obtain ⟨hb, hc, he⟩ := first_cell hA
    obtain ⟨z, hz⟩ := mean_int q.field hp
    have hz' : (K13.caller (unit p.1).bare n).node.mean = z := hz
    have e1 : pick (unit p.1) p.2 n = newChart A.1 (shownAt A p) := by
      have e := pick_eq (s := unitLen p.1) ho.1 ho.2.1 ho.2.2 n
      rw [he, hc' A] at e
      exact e
    have e2 : S11.callerMetadata depth (pairBase (unit p.1) p.2) 0 n = (per (newChart A.1 (shownAt A p)).disk,z * S10.heightGap) := by rw [meta_eq, hz', e1]
    have e3 : (pairBase (unit p.1) p.2).quantum 0 n = newChart A.1 (shownAt A p) := e1
    have e4 : S11.unitScalar depth (pairBase (unit p.1) p.2) 0 n = shift (fieldAt A p) (z * S10.heightGap) := by
      refine (scalar_same ho.1 ho.2.1 ho.2.2 n).trans ?_
      rw [pick_scalar hA, hz]; rfl
    rw [e2, e3] at h0 ⊢
    rw [e4]
    refine k A z ?_
    have m1 : Measurable fun k : Fld dWin => shift k (z * S10.heightGap) := Lib.N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    change levelLaw (z * S10.heightGap) _ = 0 at h0
    have m2 : MeasurableSet {y : Fld dWin | (((per (newChart A.1 (shownAt A p)).disk,(z : ℝ) * S10.heightGap),newChart A.1 (shownAt A p)),y) ∈ N} :=
      measurable_prodMk_left mN
    rw [← shift_free, Measure.map_apply m1 m2] at h0
    exact h0

/-- **The clause `birth`.** -/
theorem birth_unit (n : ℕ) : K13.BirthMarginal (((Λ'.map unit).prod tapesLaw).map fun p => (K13.alone (K13.withBase (baseOf p.1 p.2))).1) n := by
  have := hs.prob
  have h1 : Measurable fun d : K13.Base => (K13.alone (K13.withBase d)).1 :=
    K13.alone_measurable.comp (f := fun d : K13.Base => ((K13.withBase d,pole) : K13.Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have h2 := h1.comp_aemeasurable (base_unit H.scene hs hN hC)
  rw [← (unitT_pres (Λ' := Λ')).map_eq] at h2 ⊢
  have e := AEMeasurable.map_map_of_aemeasurable h2 unitT_meas.aemeasurable
  exact Eq.mpr (congrArg (fun μ => K13.BirthMarginal μ n) e) (birth_seen H hs hN hC n)
end

end CriticalFK.P1979
