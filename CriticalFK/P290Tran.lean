import CriticalFK.P290Disk
import CriticalFK.P290Sect
import CriticalFK.P289Geom
import CriticalFK.P287Main
import CriticalFK.S41StatementsFirst

/-! P290, 13: below 4. All pieces of the big chain and of one cut disk are good beads, and a rare kind of beads is rare among the pieces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (sumOf)

variable {γ : ℝ} {M : NSet γ}

theorem below_near (h : NearBelow γ) : Near γ := ⟨h.1, h.2.le⟩

/-- Almost every trunk is a good chord. -/
theorem ae_chord (hγ : Near γ) : ∀ᵐ c ∂trunkLaw γ, Good c := by
  have h0 := gpos hγ
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h1 : 3 < γ ^ 2 := by nlinarith [hγ.1, Real.sqrt_nonneg 3]
  have hw : -2 < chainWeight γ - 2 := by unfold chainWeight; linarith
  filter_upwards [P289.chord_geometry (k := γ ^ 2) ⟨by positivity, by nlinarith [hγ.2]⟩ hw hw] with c hc
  exact ⟨hc.simple, hc.chord⟩

/-- A Borel set of good curves. -/
theorem exists_curves (hγ : Near γ) : ∃ G : Set (Fin 1 → Curve), MeasurableSet G ∧ (∀ c ∈ G, Good (c 0)) ∧ ∀ᵐ c ∂trunkLaw γ, (fun _ : Fin 1 => c) ∈ G := by
  obtain ⟨A, h1, h2, h3⟩ := MoT.ae_iff_exists_measurableSet_conull (ae_chord hγ)
  exact ⟨(fun c => c 0) ⁻¹' A, measurable_pi_apply 0 h2, fun c hc => h1 _ hc, mem_ae_iff.2 h3⟩

theorem sf_two (h1 : Q3_lengths) (hγ : NearBelow γ) : SigmaFinite (beadLaw γ 2) := by
  have hn := below_near hγ
  have hs := h1 (fun _ => 2) (Or.inl rfl) γ hn .left
  exact P287.sigmaFinite_bead (gpos hn) (P287.hom_len γ .left) hs.1
    (by rw [rate_disk (gpos hn).ne', sub_pos, lt_div_iff₀ (by have := gpos hn; positivity)]; nlinarith [hγ.2, gpos hn]) hs.2.2.1

/-- What almost all cut disks have, all beads of the big chain have. -/
theorem ae_disks (h1 : Q3_lengths) (hγ : NearBelow γ) {p : Cut → Prop} (hp : ∀ᵐ x ∂(beadLaw γ 2).prod (trunkLaw γ), p x) :
    ∀ᵐ r ∂disksUpTo γ, ∀ n x, r n = some x → p (x.2.1, x.2.2 0) := by
  have := sf_two h1 hγ
  have := P287.trunk_prob hγ
  obtain ⟨A, a1, a2, a3⟩ := MoT.ae_iff_exists_measurableSet_conull hp
  let f : P287.D1Bead → ℝ≥0∞ := fun x => Aᶜ.indicator 1 (x.1, x.2 0)
  have mf : Measurable f := (measurable_one.indicator a2.compl).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have h2 := P287.lint_disks hγ (P287.measurable_len γ) mf (g := fun _ => 1) measurable_const
  have h3 : ∀ᵐ y ∂beadLaw γ 2, P287.avg γ f y = 0 := by
    have : ∫⁻ y, P287.avg γ f y ∂beadLaw γ 2 = 0 := by
      have h4 := lintegral_prod (μ := beadLaw γ 2) (ν := trunkLaw γ) (fun x : Cut => Aᶜ.indicator (1 : Cut → ℝ≥0∞) x) (measurable_one.indicator a2.compl).aemeasurable
      rw [lintegral_indicator_one a2.compl, show ((beadLaw γ 2).prod (trunkLaw γ)) Aᶜ = 0 from a3] at h4
      exact h4.symm
    refine (lintegral_eq_zero_iff ?_).1 this
    exact Measurable.lintegral_prod_right' (ν := trunkLaw γ) (f := fun q : HField × Curve => f (q.1, fun _ => q.2)) (mf.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)))
  rw [lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) (h3.mono fun y hy => by simp [hy]), lintegral_zero,
    lintegral_eq_zero_iff (P287.measurable_count (P287.measurable_len γ) mf measurable_const)] at h2
  filter_upwards [h2] with r hr n x hx
  have h5 := ENNReal.tsum_eq_zero.1 hr n
  rw [hx] at h5
  refine a1 _ ?_
  by_contra k
  have h6 : Aᶜ.indicator (1 : Cut → ℝ≥0∞) (x.2.1, x.2.2 0) * 1 = 0 := h5
  rw [indicator_of_mem k] at h6
  simp at h6

theorem measurableSet_labelled {X : Type} [MeasurableSpace X] : MeasurableSet {r : RawChain X | S13C0.Labelled r} := by
  have e : {r : RawChain X | S13C0.Labelled r} = ⋂ i, ⋂ j, {r | (r i).isSome}ᶜ ∪ {r | (r j).isSome}ᶜ ∪ {r | lab r i = lab r j}ᶜ ∪ {_r | i = j} := by
    ext r
    simp only [S13C0.Labelled, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    tauto
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => (((S15A4.meas_isSome i).compl.union (S15A4.meas_isSome j).compl).union
    (measurableSet_eq_fun (S15A4.meas_lab i) (S15A4.meas_lab j)).compl).union (MeasurableSet.const _)

theorem ae_labels (h1 : Q3_lengths) (hγ : NearBelow γ) : ∀ᵐ r ∂disksUpTo γ, S13C0.Labelled r := by
  have := sf_two h1 hγ
  have := P287.trunk_prob hγ
  have p1 : IsProbabilityMeasure (oneCurve (trunkLaw γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance
  have ew : chainLaw γ (2 * chainWeight γ) = poissonSeq (S04J0.labelled (beadLaw γ 2)) := by
    unfold chainLaw
    have : γ ^ 2 - 2 * chainWeight γ = 2 := by unfold chainWeight; ring
    simp only [this]
  have ma : Measurable (attach (U := hWin) (n := 1)) := S15O1.measurable_attach
  have mL : MeasurableSet {r : RawChain (Dec hWin 1) | S13C0.Labelled r} := measurableSet_labelled
  have p2 : IsProbabilityMeasure (disksLaw γ) := by
    unfold disksLaw; exact (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).2 inferInstance
  unfold disksUpTo
  refine (ae_map_iff P287.measurable_upTo.aemeasurable mL).2 ?_
  have h2 : ∀ᵐ r ∂disksLaw γ, S13C0.Labelled r := by
    unfold disksLaw
    refine (ae_map_iff ma.aemeasurable mL).2 (Measure.quasiMeasurePreserving_fst.ae (p := fun r => ∀ c, S13C0.Labelled (attach (r, c))) ?_ |>.mono fun q hq => hq q.2)
    rw [ew]
    filter_upwards [S04J0.ae_labels_ne (beadLaw γ 2)] with r hr c i j hi hj hl
    cases h : r i with
    | none => simp [attach, h] at hi
    | some a =>
      cases h' : r j with
      | none => simp [attach, h'] at hj
      | some b =>
        obtain ⟨s, x⟩ := a
        obtain ⟨t, y⟩ := b
        have e : s = t := by simpa [lab, attach, h, h'] using hl
        subst e
        exact hr i j s x y h h'
  refine (Measure.quasiMeasurePreserving_snd.ae h2).mono fun q hq i j hi hj hl => ?_
  have e : ∀ i, (upTo q.1 q.2 i).isSome → (q.2 i).isSome ∧ lab (upTo q.1 q.2) i = lab q.2 i := fun i hi => by
    unfold upTo at hi ⊢
    unfold lab at hi ⊢
    dsimp only at hi ⊢
    split_ifs at hi ⊢ with h
    · exact ⟨hi, rfl⟩
    · simp at hi
  exact hq i j (e i hi).1 (e j hj).1 (by rw [← (e i hi).2, ← (e j hj).2]; exact hl)

/-! ## The two sides of the big chain -/

/-- What the first cut says, with the constant. -/
structure Weld (γ : ℝ) (c : ℝ≥0∞) : Prop where
  meas : AEMeasurable (fun r => (sector γ 0 r, sector γ 1 r)) (disksUpTo γ)
  pos : 0 < c
  fin : c < ⊤
  eq : ∀ F : Chain (Bead γ) × Chain (Bead γ) → ℝ≥0∞, Measurable F → ∫⁻ r, F (sector γ 0 r, sector γ 1 r) ∂disksUpTo γ =
    c * weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left) fun r r' => F (plainBeads γ r, plainBeads γ r')

theorem exists_weld (hQ1 : Q1) (hγ : NearBelow γ) : ∃ c, Weld γ c := by
  obtain ⟨a, c, h1, h2, h3⟩ := hQ1 γ hγ
  exact ⟨c, a, h1, h2, h3⟩

theorem ae_sides {c : ℝ≥0∞} (hW : Weld γ c) (hL : Q3_lengths) (hC : Q3_chain) (hγ : NearBelow γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) :
    ∀ᵐ r ∂disksUpTo γ, sumOf (badB M) (sector γ 0 r) = 0 ∧ sumOf (badB M) (sector γ 1 r) = 0 := by
  have mb := S13V.meas_sumOf (measurable_badB M)
  have mF : Measurable fun q : Chain (Bead γ) × Chain (Bead γ) => sumOf (badB M) q.1 + sumOf (badB M) q.2 := (mb.comp measurable_fst).add (mb.comp measurable_snd)
  have h := hW.eq _ mF
  have h0 : weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left)
      (fun r r' => sumOf (badB M) (plainBeads γ r) + sumOf (badB M) (plainBeads γ r')) = 0 := by
    unfold weldInt
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_by hL hC (below_near hγ) hM .right, ae_by hL hC (below_near hγ) hM .left] with T a b
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [a] with r hr
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [b] with r' hr'
    rw [(allIn_iff r).1 hr, (allIn_iff r').1 hr', add_zero]
  dsimp only at h
  rw [h0, mul_zero] at h
  have h := (lintegral_eq_zero_iff' (f := fun r => sumOf (badB M) (sector γ 0 r) + sumOf (badB M) (sector γ 1 r)) (mF.comp_aemeasurable hW.meas)).1 h
  filter_upwards [h] with r hr
  exact add_eq_zero.1 hr

/-- **Lengths of the big chain are read from the pieces.** -/
theorem ae_lens {c : ℝ≥0∞} (hW : Weld γ c) (hL : Q3_lengths) (hC : Q3_chain) (hm : Q1_match) (hγ : NearBelow γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) :
    ∀ᵐ r ∂disksUpTo γ, (∀ n x, r n = some x → GoodCut γ (x.2.1, x.2.2 0)) ∧ S13C0.Labelled r ∧
      ∀ s, sumOf (badB M) (sector γ (sideOf s) r) = 0 ∧ sumOf (lenB M s) (sector γ (sideOf s) r) = chainLen γ s (fields r) := by
  filter_upwards [ae_sides hW hL hC hγ hM, ae_labels hL hγ, ae_disks hL hγ (hm γ hγ)] with r h1 h2 h3
  have h1' : ∀ s, sumOf (badB M) (sector γ (sideOf s) r) = 0 := fun s => by cases s; exacts [h1.1, h1.2]
  have hg : ∀ n x, r n = some x → Good (x.2.2 0) := fun n x hx => (outer_of (h3 n x hx)).good
  have hA : ∀ s : Side, ∀ j l h c, r j = some (l, h, c) → S13C0.GoodWalls (walls (sideOf s) c) := fun s j l h c hj => by
    rw [const_one c]; exact goodWalls_of (hg j _ hj) _
  refine ⟨h3, h2, fun s => ⟨h1' s, ?_⟩⟩
  have hb := h1' s
  rw [sum_sector _ h2 _ (hA s), ENNReal.tsum_eq_zero] at hb
  rw [sum_sector _ h2 _ (hA s)]
  refine tsum_congr fun n => ?_
  have hbn := hb n
  unfold fields RawChain.map
  cases hn : r n with
  | none => rfl
  | some x =>
    obtain ⟨l, h, c⟩ := x
    rw [hn] at hbn
    simp only [Option.elim_some, Option.map_some] at hbn ⊢
    have e : RawChain.single (h, c) = Cut.raw (h, c 0) := by unfold Cut.raw; rw [← const_one c]
    rw [e] at hbn ⊢
    obtain ⟨⟨d, hd⟩, h4⟩ := S13C0.sector_chain (γ := γ) (r := Cut.raw (h, c 0)) (S13C0.labelled_single _) (sideOf s) fun j l' h' c' e' => by
      rw [(P291.raw_some e').2.2.2]; exact goodWalls_of (hg n _ hn) _
    rw [h4 d hd] at hbn ⊢
    have hin := (allIn_iff (M := M) d.out).2 hbn
    rw [sum_len hin, outer_total (outer_of (h3 n _ hn)) hd]

end CriticalFK.P290
