import CriticalFK.P661Data
import CriticalFK.P660Redraw

/-! P661: the clauses of `S12.D7_1`: births, sources and the independence of a new source from the past of its address. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}

/-- A good sample: version, sides, length. -/
structure GoodAt (Φ : FanSpace T Z) (R : Raw Z Y) (y : Y) : Prop where
  version : ∀ A, R.tree Φ y A = R.node Φ A y
  side : ∀ s, GoodSide Φ ((R.q y).2.2 s)
  pos : 0 < (R.q y).2.1

section meas
variable {Φ : FanSpace T Z} {R : Raw Z Y}

theorem tree_measurable (hN : ∀ A, AEMeasurable (R.node Φ A) R.law) : Measurable (R.tree Φ) := by
  refine Measurable.of_eval fun A => ?_
  have : (fun y => R.tree Φ y A) = (hN A).mk _ := by funext y; simp only [Raw.tree, dite_eq_left (hN A)]
  rw [this]; exact (hN A).measurable_mk

theorem tree_version (hN : ∀ A, AEMeasurable (R.node Φ A) R.law) : ∀ᵐ y ∂(R.law), ∀ A, R.tree Φ y A = R.node Φ A y := by
  refine ae_all_iff.2 fun A => ?_
  filter_upwards [(hN A).ae_eq_mk] with y hy
  simp only [Raw.tree, dite_eq_left (hN A)]
  exact hy.symm

theorem eval_measurable (t : ℝ≥0) (i : Fin 2) : Measurable fun w : S12.SidePath => w t i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp (GMCTilings.CadlagPath.measurable_eval t)

/-- The path coordinate of a node. -/
theorem path_measurable : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 := by fun_prop

theorem perimeter_measurable (hT : Measurable (R.tree Φ)) (A : S12.Address) : Measurable fun y => (R.limit Φ y).perimeter A := by
  have e : (fun y => (R.limit Φ y).perimeter A) = fun y => Sum.elim (fun _ : Unit => (0 : ℝ))
      (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1) (R.tree Φ y A) := by
    funext y
    unfold PrimaryLimit.perimeter PrimaryLimit.node
    change _ = Sum.elim _ _ ((R.limit Φ y).tree A)
    cases (R.limit Φ y).tree A <;> rfl
  rw [e]
  exact (measurable_const.sumElim (((eval_measurable 0 0).comp path_measurable).add ((eval_measurable 0 1).comp path_measurable))).comp
    ((measurable_pi_apply A).comp hT)

theorem area_measurable (hT : Measurable (R.tree Φ)) (A : S12.Address) : Measurable fun y => (R.limit Φ y).area A := by
  have e : (fun y => (R.limit Φ y).area A) = fun y => Sum.elim (fun _ : Unit => (0 : ℝ≥0∞))
      (fun v : S12.PrimaryNode => v.2.2.2.2.2.1) (R.tree Φ y A) := by
    funext y
    unfold PrimaryLimit.area PrimaryLimit.node
    change _ = Sum.elim _ _ ((R.limit Φ y).tree A)
    cases (R.limit Φ y).tree A <;> rfl
  rw [e]
  exact (measurable_const.sumElim (by fun_prop)).comp ((measurable_pi_apply A).comp hT)

theorem positive_measurable (hT : Measurable (R.tree Φ)) (A : S12.Address) : Measurable fun y => (R.limit Φ y).positive A := by
  have e : (fun y => (R.limit Φ y).positive A) = fun y => Sum.elim (fun _ : Unit => false)
      (fun v : S12.PrimaryNode => v.2.1) (R.tree Φ y A) := by
    funext y
    unfold PrimaryLimit.positive PrimaryLimit.node
    change _ = Sum.elim _ _ ((R.limit Φ y).tree A)
    cases (R.limit Φ y).tree A <;> rfl
  rw [e]
  exact (measurable_const.sumElim (by fun_prop)).comp ((measurable_pi_apply A).comp hT)

/-- The coordinate of the past which tells whether the rim is inherited; for any sigma algebra on the target. -/
theorem inherited_measurable {γ : Type} [MeasurableSpace γ] (g : Option (S11.TargetInterval ℝ) → γ) (hT : Measurable (R.tree Φ))
    (A : S12.Address) : Measurable fun y => g ((R.limit Φ y).inherited A) := by
  have e : (fun y => g ((R.limit Φ y).inherited A)) = fun y => Sum.elim (fun _ : Unit => g none)
      (fun v : S12.PrimaryNode => if v.2.2.2.1 = 0 then g (some ⟨0, 1⟩) else g none) (R.tree Φ y A) := by
    funext y
    change g (inheritedOf (R.tree Φ y A)) = _
    cases R.tree Φ y A with
    | inl _ => rfl
    | inr v => simp only [inheritedOf, Sum.elim_inr]; split_ifs <;> rfl
  rw [e]
  refine (measurable_const.sumElim (Measurable.ite ?_ measurable_const measurable_const)).comp ((measurable_pi_apply A).comp hT)
  have : Measurable fun v : S12.PrimaryNode => v.2.2.2.1 := by fun_prop
  exact this (measurableSet_singleton 0)

end meas

theorem seed_open {B : Set ℝ} (hB : MeasurableSet B) : I01.seedLaw B = volume (B ∩ Ioo 0 1) := by
  unfold I01.seedLaw
  rw [← Measure.restrict_apply hB, Measure.restrict_congr_set Ioo_ae_eq_Ico]

/-- **The source at `A` is independent of the past of `A`.** -/
theorem source_free [StandardBorelSpace Ω] [StandardBorelSpace Z] [StandardBorelSpace Y] {Φ : FanSpace T Z} {R : Raw Z Y} (h : IsFan Φ)
    (h0 : Φ.start = none) {m : Measure ℝ} [IsProbabilityMeasure m] (hq : Measurable R.q)
    (hl : R.law.map R.q = fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law)))
    (hN : ∀ A, AEMeasurable (R.node Φ A) R.law) (hg : ∀ᵐ y ∂(R.law), GoodAt Φ R y) (A : S12.Address) (S : Set Y)
    (hS : MeasurableSet[primaryPast (R.data Φ) A] S)
    (hf : ∀ y ∈ S, S12.FreshBirth (primaryExperiment (R.data Φ)) y A ∧ 0 < (R.limit Φ y).perimeter A) (B : Set ℝ) (hB : MeasurableSet B) :
    R.law (S ∩ {y | ∃ u ∈ B, (R.limit Φ y).source A = some u}) = R.law S * volume (B ∩ Ioo 0 1) := by
  have hT := tree_measurable hN
  have := P660.standard_loopDisk
  obtain ⟨C, hC, rfl⟩ := hS
  -- the coordinates of the past
  have hSm : MeasurableSet ((fun y => ((fun j : ℕ => if j < A.length then (R.limit Φ y).tree (A.take j) else .inl ()),
      (R.limit Φ y).perimeter A, (R.limit Φ y).positive A,
      (R.limit Φ y).inherited A |>.map (fun q => (q.left, q.right)))) ⁻¹' C) := by
    refine Measurable.prodMk (Measurable.of_eval fun j => ?_) ((perimeter_measurable hT A).prodMk ((positive_measurable hT A).prodMk
      (inherited_measurable (fun o => o.map fun q => (q.left, q.right)) hT A))) hC
    by_cases hj : j < A.length
    · simp only [hj, ite_true]; exact (measurable_pi_apply (A.take j)).comp hT
    · simp only [hj, ite_false]; exact measurable_const
  have e : ((fun y => ((fun j : ℕ => if j < A.length then (R.limit Φ y).tree (A.take j) else .inl ()),
      (R.limit Φ y).perimeter A, (R.limit Φ y).positive A,
      (R.limit Φ y).inherited A |>.map (fun q => (q.left, q.right)))) ⁻¹' C) ∩ {y | ∃ u ∈ B, (R.limit Φ y).source A = some u} =
      ((fun y => ((fun j : ℕ => if j < A.length then (R.limit Φ y).tree (A.take j) else .inl ()),
      (R.limit Φ y).perimeter A, (R.limit Φ y).positive A,
      (R.limit Φ y).inherited A |>.map (fun q => (q.left, q.right)))) ⁻¹' C) ∩
        (fun y => Φ.marks ((R.q y).2.2 (sideOf A).1) (sideOf A).2 0) ⁻¹' B := by
    ext y
    refine and_congr_right fun hy => ?_
    obtain ⟨h1, h2⟩ := hf y hy
    have h3 : (R.limit Φ y).source A = some (Φ.marks ((R.q y).2.2 (sideOf A).1) (sideOf A).2 0) := by
      have h4 : (R.limit Φ y).fresh A := h1
      unfold PrimaryLimit.source S12.sourceFraction
      rw [ite_eq_left h4, ite_eq_left h2, R.sources_encode]
    change (∃ u ∈ B, (R.limit Φ y).source A = some u) ↔ _
    rw [h3]
    simp
  have hfree := free_pair (m := m) h (sideOf A).1 (sideOf A).2
  rw [← hl] at hfree
  have hX := aboveAll_measurable h (sideOf A).1 (sideOf A).2
  have ht : Measurable fun p : Bool × ℝ × (Bool → Z) => Φ.marks (p.2.2 (sideOf A).1) (sideOf A).2 0 :=
    (mark_measurable h _ 0).comp ((measurable_pi_apply _).comp measurable_snd.snd)
  have hfree := Free.of_map hq hX ht hfree
  rw [← seed_open hB]
  refine (congrArg R.law e).trans ?_
  refine hfree.event (hX.comp hq) hSm hg (fun y hy y' hy' hxy hm => ?_) hB
  simp only [mem_preimage] at hm ⊢
  convert hm using 1
  obtain ⟨a1, a2, a3, -⟩ := limit_facts hy.version h0 hy.side A
  obtain ⟨b1, b2, b3, -⟩ := limit_facts hy'.version h0 hy'.side A
  obtain ⟨c1, c2, c3⟩ := frame_above (A := A) hxy
  refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · dsimp only
    split_ifs with hj
    · change R.tree Φ y' _ = R.tree Φ y _
      rw [hy.version, hy'.version]
      unfold Raw.node
      rw [ancestors_above hxy (List.take_prefix j A) fun h => by
        have := congrArg List.length h; rw [List.length_take] at this; omega]
    · rfl
  · exact b1.trans (c1.symm.trans a1.symm)
  · exact b2.trans (c2.symm.trans a2.symm)
  · dsimp only
    rw [a3, b3]
    simp only [c3]

/-- **D7.1 for the limit coordinates.** -/
theorem data_D7_1 [StandardBorelSpace Ω] [StandardBorelSpace Z] [StandardBorelSpace Y] {Φ : FanSpace T Z} {R : Raw Z Y} (h : IsFan Φ)
    (h0 : Φ.start = none) {m : Measure ℝ} [IsProbabilityMeasure m] (hp : IsProbabilityMeasure R.law) (hq : Measurable R.q)
    (hl : R.law.map R.q = fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law)))
    (hN : ∀ A, AEMeasurable (R.node Φ A) R.law) (hg : ∀ᵐ y ∂(R.law), GoodAt Φ R y) : S12.D7_1 (primaryExperiment (R.data Φ)) := by
  have hT := tree_measurable hN
  refine ⟨hp, hT, ?_, fun _ _ => ⟨hT, rfl⟩, ?_, ?_⟩
  · filter_upwards [hg] with y hy
    refine ⟨⟨_, hy.version []⟩, ?_, fun A v hv => ?_⟩
    · change 0 < (R.limit Φ y).perimeter []
      rw [(limit_facts hy.version h0 hy.side []).1]
      change 0 < _ * (1 : ℝ)
      rw [mul_one]; exact hy.pos
    · have h1 : (Sum.inr v : Unit ⊕ S12.PrimaryNode) = R.node Φ A y := (Eq.symm hv).trans (hy.version A)
      refine ⟨by rw [Sum.inr.inj h1]; rfl, ?_⟩
      change _ = (R.limit Φ y).area A
      have h2 : (R.limit Φ y).tree A = .inr v := hv
      unfold PrimaryLimit.area PrimaryLimit.node
      rw [h2]; rfl
  · filter_upwards [hg] with y hy
    refine ⟨fun A j _ => ⟨_, hy.version A⟩, fun A => ?_⟩
    change (R.limit Φ y).source A = _
    unfold PrimaryLimit.source
    congr
  · exact fun A S hS hf B hB => source_free h h0 hq hl hN hg A S hS hf B hB

end CriticalFK.P661
