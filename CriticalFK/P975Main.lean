import CriticalFK.P975Label
import CriticalFK.P975Index
import CriticalFK.P975Chart
import MoT.Sk11JoinC

/-! `P928.Gap1`: the seed of an indexed child is almost everywhere measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P975
open S05 S07 P474 P928

attribute [local irreducible] S10.cellIndexAt

/-- Values for an absent child. -/
def noChild : PinchDisk S05.D :=
  ⟨((0, 0, 0), 0), 0, false, false, 0, 0, fun _ => 0, fun _ => 0, 0⟩

def childAt (s : LaunchState) (n : ℕ) : PinchDisk S05.D :=
  (s.branch.exploration.offspring n).getD noChild

theorem fine_childAt {s : LaunchState} (hs : Shaped s) (n : ℕ) : Fine (childAt s n).chart := by
  unfold childAt
  cases h : s.branch.exploration.offspring n with
  | none => exact Or.inr rfl
  | some ch =>
    obtain ⟨d, hd⟩ := hs
    rw [hd] at h
    exact fine_child h

theorem complete_code {s : LaunchState} (hs : Shaped s) (t : ℝ≥0) :
    s.branch.exploration.geometry.complete t = inverseCode
      (s.branch.exploration.lifetime,
        fun n => s.branch.exploration.geometry.complete (rationalTime n)) t := by
  obtain ⟨d, hd⟩ := hs
  rw [hd]
  exact completeAt_code _ _ _ _

theorem childStep_seed (b : BranchSeed) (s : LaunchState) (n : ℕ) (u : ℝ) :
    stateSeed (childStep b s n u) =
      if (s.branch.exploration.offspring n).isSome then
        (freshMarked (childAt s n).disk u, S44.inheritedConstant s (childAt s n),
          pullAdd dWin (childAt s n).chart (fun _ => 0) s.auxiliary)
      else b := by
  unfold childStep childAt
  cases s.branch.exploration.offspring n <;> rfl

variable {X : Type} [MeasurableSpace X]

theorem complete_meas {s : X → LaunchState} (hs : ∀ x, Shaped (s x))
    (hb : Measurable fun x => (s x).branch) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => (s x).branch.exploration.geometry.complete (T x) := by
  have he : Measurable fun x => (s x).branch.exploration :=
    ((comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd).comp hb
  have hg : Measurable fun x => (s x).branch.exploration.geometry :=
    P114.measurable_parts.fst.comp he
  have hc : Measurable fun x => (s x).branch.exploration.geometry.complete :=
    (comap_measurable (fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver),
      decide (Continuous g.force)))).snd.snd.snd.snd.snd.fst.comp hg
  have hv : Measurable fun x => ((s x).branch.exploration.lifetime,
      fun n => (s x).branch.exploration.geometry.complete (rationalTime n)) :=
    (P114.measurable_lifetime.comp he).prodMk
      (measurable_pi_iff.2 fun n => (measurable_pi_apply (rationalTime n)).comp hc)
  have hm := inverseCode_measurable.comp (hv.prodMk hT)
  convert hm using 1
  funext x
  exact complete_code (hs x) (T x)

theorem fixed_meas {b : X → BranchSeed} {s : X → LaunchState} {u : X → ℝ}
    (hb : Measurable b) (hs : ∀ x, Shaped (s x)) (hr : Measurable fun x => (s x).branch)
    (hq : Measurable fun x => stateSeed (s x)) (hu : Measurable u) (n : ℕ) :
    Measurable fun x => stateSeed (childStep (b x) (s x) n (u x)) := by
  have ho : Measurable fun x => (s x).branch.exploration.offspring n :=
    (P114.measurable_offspring n).comp
      (((comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd).comp hr)
  have hc : Measurable fun x => childAt (s x) n :=
    (MoT.Sk11.measurable_getD noChild).comp ho
  have hp := (comap_measurable (fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
    c.perimeter, c.root, c.chart, c.prime, c.boundary))).comp hc
  have hd : Measurable fun x => (childAt (s x) n).disk := hp.fst
  have ht : Measurable fun x => (childAt (s x) n).time := hp.snd.fst
  have hpos : Measurable fun x => (childAt (s x) n).positive := hp.snd.snd.snd.fst
  have hf : Measurable fun x => (childAt (s x) n).chart := hp.snd.snd.snd.snd.snd.snd.fst
  have hS : MeasurableSet {x | ((s x).branch.exploration.offspring n).isSome} := by
    have hn : MeasurableSet ({none} : Set (Option (PinchDisk S05.D))) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    convert (ho hn).compl using 1
    ext x
    cases h : (s x).branch.exploration.offspring n <;> simp [h]
  have hJ : Measurable fun x => (s x).auxiliary := hq.snd.snd
  have hcst : Measurable fun x => (s x).constant := hq.snd.fst
  have hraw : Measurable fun x => (((s x).constant, (s x).branch.parent.disk.2,
      (s x).branch.parent.target, (s x).auxiliary) : Raw) :=
    hcst.prodMk (hq.fst.fst.snd.prodMk (hq.fst.snd.prodMk hJ))
  have hA := signed_joint.comp (hraw.prodMk (complete_meas hs hr ht))
  have hlab := label_read dWin hA ((measurable_pi_apply (0 : ℂ)).comp hf)
  have hi : Measurable fun x => S44.inheritedConstant (s x) (childAt (s x) n) :=
    Measurable.ite (hpos (measurableSet_singleton true)) hlab hcst
  have e : (fun x => stateSeed (childStep (b x) (s x) n (u x))) = fun x =>
      if ((s x).branch.exploration.offspring n).isSome then
        (freshMarked (childAt (s x) n).disk (u x), S44.inheritedConstant (s x) (childAt (s x) n),
          pullAdd dWin (childAt (s x) n).chart (fun _ => 0) (s x).auxiliary)
      else b x := funext fun x => childStep_seed _ _ _ _
  rw [e]
  exact Measurable.ite hS ((measurable_fresh.comp (hd.prodMk hu)).prodMk
    (hi.prodMk (pull_meas hf (fun x => fine_childAt (hs x) n) hJ))) hb

theorem child_meas {b : X → BranchSeed} {s : X → LaunchState} {k : X → ℕ} {u : X → ℝ}
    (hb : Measurable b) (hs : ∀ x, Shaped (s x)) (hr : Measurable fun x => (s x).branch)
    (hq : Measurable fun x => stateSeed (s x)) (hk : Measurable k) (hu : Measurable u) :
    Measurable fun x => stateSeed (childStep (b x) (s x) (k x) (u x)) := by
  have h : Measurable fun p : ℕ × X =>
      stateSeed (childStep (b p.2) (s p.2) p.1 (u p.2)) :=
    measurable_from_prod_countable_right fun n => fixed_meas hb hs hr hq hu n
  exact h.comp (hk.prodMk measurable_id)

/-- Measurability on a measurable set of full measure. -/
theorem aemeasurable_of_full {Y : Type} [MeasurableSpace Y] [Nonempty Y] {μ : Measure X}
    {f : X → Y} {M : Set X} (hM : MeasurableSet M) (h0 : ∀ᵐ x ∂μ, x ∈ M)
    (hf : Measurable fun x : M => f x) : AEMeasurable f μ := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨fun x => if x ∈ M then f x else y, ?_, ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hM ?_ ?_
    · convert hf using 1
      funext x
      exact ite_eq_left x.property
    · convert (measurable_const (a := y)) using 1
      funext x
      exact ite_eq_right x.property
  · filter_upwards [h0] with x hx
    exact (ite_eq_left hx).symm

theorem mk_on {Y : Type} [MeasurableSpace Y] {μ : Measure X} {f : X → Y}
    (hf : AEMeasurable f μ) {M : Set X} (h : ∀ x ∈ M, f x = hf.mk f x) :
    Measurable fun x : M => f x := by
  convert hf.measurable_mk.comp (measurable_subtype_coe (p := (· ∈ M))) using 1
  funext x
  exact h x x.property

/-- **The child seed reader.** -/
theorem Gap1_of : CriticalFK.P928.Gap1 := by
  intro hr X _ μ _ b s k u hb hs hq hk hu
  have hB : AEMeasurable (fun x => (s x).branch) μ := by
    have h := (hr (μ.map fun x => stateSeed (s x)) inferInstance).comp_aemeasurable hq
    convert h using 1
    funext x
    exact shaped_seed (hs x)
  have hall : ∀ᵐ x ∂μ, b x = hb.mk _ x ∧ (s x).branch = hB.mk _ x ∧
      stateSeed (s x) = hq.mk _ x ∧ k x = hk.mk _ x ∧ u x = hu.mk _ x := by
    filter_upwards [hb.ae_eq_mk, hB.ae_eq_mk, hq.ae_eq_mk, hk.ae_eq_mk, hu.ae_eq_mk]
      with x h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hall)
  have hMm : MeasurableSet Nᶜ := hNm.compl
  have hM0 : ∀ᵐ x ∂μ, x ∈ Nᶜ := by rw [ae_iff]; simpa using hN0
  have hM := fun x (hx : x ∈ Nᶜ) => not_not.1 fun h => hx (hN h)
  have hn : Nonempty BranchSeed := ⟨(((0, 0, 0), 0), 0), 0, 0⟩
  exact aemeasurable_of_full hMm hM0 (child_meas (X := ↥Nᶜ)
    (b := fun x => b x) (s := fun x => s x) (k := fun x => k x) (u := fun x => u x)
    (mk_on hb fun x hx => (hM x hx).1) (fun x => hs x)
    (mk_on hB fun x hx => (hM x hx).2.1) (mk_on hq fun x hx => (hM x hx).2.2.1)
    (mk_on hk fun x hx => (hM x hx).2.2.2.1) (mk_on hu fun x hx => (hM x hx).2.2.2.2))

end CriticalFK.P975
