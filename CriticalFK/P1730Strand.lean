import CriticalFK.P1311Strand
import CriticalFK.P1656Stage
import CriticalFK.A03Topology
import CriticalFK.P491RingCircle

/-! P1730: the interface through a closed strip of `m` triangles, run through in the order of the strip: the time `(i + s) / m` lies in the
triangle number `i`. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P1730
open ST1 S03 P70 P1311 S08 S48 P84

/-- A circle through finitely many segments, with the value at every time. -/
theorem circle_exists {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ} (hm : 0 < m) (q : Fin m × unitInterval → Y)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ a b, q a = q b ↔ circleCoordinate a.1 a.2 = circleCoordinate b.1 b.2) :
    ∃ e : ST3.LoopCircle ≃ₜ Y, ∀ a : Fin m × unitInterval, e (((a.1.val : ℝ) + a.2.val) / m : ℝ) = q a := by
  have hcc : Continuous fun a : Fin m × unitInterval => circleCoordinate a.1 a.2 := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun s : unitInterval => (((i.val : ℝ) + s.val : ℝ) : AddCircle (m : ℝ)))
    exact AddCircle.continuous_mk' _ |>.comp (continuous_const.add continuous_subtype_val)
  obtain ⟨f, hfc, hfcomp⟩ := P491.compact_factor hq hs hcc (fun a b h => (hf a b).mp h)
  have heq (a) : f (q a) = circleCoordinate a.1 a.2 := congrFun hfcomp a
  have hfi : Function.Injective f := by
    intro x y h
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact (hf a b).mpr (by rwa [heq, heq] at h)
  have hfs : Function.Surjective f := fun z => by
    obtain ⟨a, ha⟩ := circleCoordinate_surjective hm z
    exact ⟨q a, (heq a).trans ha⟩
  let _ : CompactSpace Y := isCompact_univ_iff.mp (by
    rw [← Set.image_univ_of_surjective hs]
    exact isCompact_univ.image hq)
  let e : Y ≃ₜ AddCircle (m : ℝ) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let scale := AddCircle.homeomorphAddCircle (1 : ℝ) (m : ℝ) one_ne_zero hm'
  refine ⟨scale.trans e.symm, fun a => ?_⟩
  apply e.injective
  change e (e.symm (scale _)) = f (q a)
  rw [Homeomorph.apply_symm_apply, heq]
  change scale (↑_) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  unfold circleCoordinate
  congr 1
  field_simp

variable {n : ℕ+} {M : Decorated n}

theorem comp_seam (t : ST1.Flag n) : (interfaceGraph M.1.val M.2).connectedComponentMk (seam M t) =
    (interfaceGraph M.1.val M.2).connectedComponentMk t := seam_component M t

theorem comp_next (t : ST1.Flag n) : (interfaceGraph M.1.val M.2).connectedComponentMk (interfaceNext M t) =
    (interfaceGraph M.1.val M.2).connectedComponentMk t := by
  have h := component_perm_step (interfacePerm M) t
  exact congrArg (interfaceGraphIso M).connectedComponentEquiv h

theorem cyclic_eq {m : ℕ} (i : Fin m) : cyclicNext i = finiteSucc i := by
  ext; simp [cyclicNext, finiteSucc]

section two
variable {m : ℕ} {w : Fin m → Bool} {φ : Fin m → ST1.Flag n}

theorem strand_bit (h : Strand M m w φ) (hm : 0 < m) (i : Fin m) : (φ i).2 = (φ ⟨0, hm⟩).2 := by
  have h1 := h.iterate 0 i.val (by omega)
  have h2 : φ i = (turn M)^[i.val] (φ ⟨0, hm⟩) := by rw [← h1]; congr 1; ext; simp
  rw [h2, iterate_bit]

/-- The flags of the strip in the order of the interface. -/
def two (φ : Fin m → ST1.Flag n) (k : Fin (2 * m)) : ST1.Flag n :=
  if k.val % 2 = 0 then seam M (φ ⟨k.val / 2, by omega⟩) else φ ⟨k.val / 2, by omega⟩

theorem two_next (h : Strand M m w φ) (hm : 0 < m) (hb : (φ ⟨0, hm⟩).2 = false) (k : Fin (2 * m)) :
    two (M := M) φ (finiteSucc k) = interfaceNext M (two (M := M) φ k) := by
  have hbit := fun i => (strand_bit h hm i).trans hb
  by_cases hk : k.val % 2 = 0
  · have e1 : (finiteSucc k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have e2 : two (M := M) φ k = seam M (φ ⟨k.val / 2, by omega⟩) := ite_eq_left hk
    have e3 : two (M := M) φ (finiteSucc k) = φ ⟨k.val / 2, by omega⟩ := by
      unfold two
      rw [ite_eq_right (by omega)]
      congr 2; omega
    rw [e2, e3]
    unfold interfaceNext
    rw [seam_bit, hbit, ite_eq_left (by simp), seam_involutive M]
  · have e2 : two (M := M) φ k = φ ⟨k.val / 2, by omega⟩ := ite_eq_right hk
    have e3 : two (M := M) φ (finiteSucc k) = seam M (φ (cyclicNext ⟨k.val / 2, by omega⟩)) := by
      unfold two
      have e1 : (finiteSucc k).val = (k.val + 1) % (2 * m) := rfl
      have e4 : (k.val + 1) % (2 * m) = 2 * ((k.val / 2 + 1) % m) := by
        rw [← Nat.mul_mod_mul_left]; congr 1; omega
      rw [ite_eq_left (by omega)]
      congr 2
      ext
      simp only [cyclicNext]
      omega
    rw [e2, e3, h.step, P1311.turn, seam_involutive M]
    unfold interfaceNext
    rw [hbit, ite_eq_right (by simp)]

theorem two_injective (h : Strand M m w φ) (hm : 0 < m) (hb : (φ ⟨0, hm⟩).2 = false) : Function.Injective (two (M := M) φ) := by
  have hbit := fun i => (strand_bit h hm i).trans hb
  intro k l hkl
  unfold two at hkl
  have hv : ∀ {a b : ℕ} (ha : a < m) (hb : b < m), (⟨a, ha⟩ : Fin m) = ⟨b, hb⟩ → a = b := fun _ _ h => congrArg Fin.val h
  split_ifs at hkl with h1 h2 h2
  · have := hv _ _ (h.inj ((seam_involutive M).injective hkl))
    ext; omega
  · have := congrArg Prod.snd hkl
    rw [seam_bit, hbit, hbit] at this; simp at this
  · have := congrArg Prod.snd hkl
    rw [seam_bit, hbit, hbit] at this; simp at this
  · have := hv _ _ (h.inj hkl)
    ext; omega

/-- The label of the interface which the strip gives. -/
def twoLabel (h : Strand M m w φ) (hm : 0 < m) (hb : (φ ⟨0, hm⟩).2 = false) :
    InterfaceLabel M ((interfaceGraph M.1.val M.2).connectedComponentMk (two (M := M) φ ⟨0, by omega⟩)) := by
  have hcomp : ∀ k (hk : k < 2 * m), (interfaceGraph M.1.val M.2).connectedComponentMk (two (M := M) φ ⟨k, hk⟩) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (two (M := M) φ ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), ← comp_next (two (M := M) φ ⟨k, by omega⟩), ← two_next h hm hb]
      congr 2
      ext; exact (Nat.mod_eq_of_lt hk).symm
  refine ⟨2 * m, by omega, two (M := M) φ, fun i => hcomp i.val i.isLt, two_injective h hm hb, fun t ht => ?_, two_next h hm hb⟩
  have h1 : (permGraph (interfacePerm M)).connectedComponentMk (two (M := M) φ ⟨0, by omega⟩) =
      (permGraph (interfacePerm M)).connectedComponentMk t :=
    (interfaceGraphIso M).connectedComponentEquiv.injective ht.symm
  obtain ⟨k, hk⟩ := (reachable_sameCycle _ (SimpleGraph.ConnectedComponent.eq.mp h1)).exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => exact ⟨⟨0, by omega⟩, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨finiteSucc i, ?_⟩
    rw [two_next h hm hb, hi, pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- What is claimed of a strip. -/
def Runs (φ : Fin m → ST1.Flag n) (H : FlagSphere M.1.val ≃ₜ ST3.Sphere) (η : ST3.ParametrizedLoop) : Prop :=
  ∀ (i : Fin m) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∃ t p, triangleOf M t = triangleOf M (φ i) ∧
    η ((((i.val : ℝ) + s) / m : ℝ) : ST3.LoopCircle) = H (flagInclusion M.1.val t p)

theorem run_false (h : Strand M m w φ) (hm : 0 < m) (hb : (φ ⟨0, hm⟩).2 = false) (H : FlagSphere M.1.val ≃ₜ ST3.Sphere) :
    ∃ η, ST3.loopOf η = ST3.loopOf (P1656.ringH M.1 M.2 H ((interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩))) ∧
      Runs (M := M) φ H η := by
  have : T2Space (FlagSphere M.1.val) := flagSphere_t2 M.1.val
  set l := twoLabel h hm hb
  have hc : (interfaceGraph M.1.val M.2).connectedComponentMk (two (M := M) φ ⟨0, by omega⟩) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩) := by
    have : two (M := M) φ ⟨0, by omega⟩ = seam M (φ ⟨0, hm⟩) := by
      simp [two]
    rw [this, comp_seam]
  obtain ⟨E, hE⟩ := circle_exists l.positive l.traceMap l.traceMap_continuous l.traceMap_surjective l.traceMap_fibers
  let η : ST3.ParametrizedLoop := ⟨fun t => H (E t).val, H.continuous.comp (continuous_subtype_val.comp E.continuous)⟩
  refine ⟨η, ?_, fun i s hs => ?_⟩
  · apply A03.simple_same_trace_eq
    · exact fun a b hab => E.injective (Subtype.ext (H.injective hab))
    · exact P1656.ringH_injective _ _ _ _
    · rw [P1656.ringH_range, ← hc]
      ext y; constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, (E t).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨t, ht⟩ := E.surjective ⟨u, hu⟩
        exact ⟨t, congrArg (fun q => H (Subtype.val q)) ht⟩
  · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have key : ∀ (k : Fin (2 * m)) (u : unitInterval), k.val / 2 = i.val → ((i.val : ℝ) + s) / m = ((k.val : ℝ) + u.val) / (2 * m : ℕ) →
        ∃ t p, triangleOf M t = triangleOf M (φ i) ∧ η ((((i.val : ℝ) + s) / m : ℝ) : ST3.LoopCircle) = H (flagInclusion M.1.val t p) := by
      intro k u hk he
      refine ⟨two (M := M) φ k, segmentPoint M.2 (two (M := M) φ k) (orientedParameter (two (M := M) φ k) u), ?_, ?_⟩
      · have : (⟨k.val / 2, by omega⟩ : Fin m) = i := Fin.ext hk
        unfold two
        split_ifs
        · rw [triangleOf_seam, this]
        · rw [this]
      · rw [he]
        exact congrArg (fun q => H (Subtype.val q)) (hE (k, u))
    rcases le_total s (1 / 2) with h2 | h2
    · refine key ⟨2 * i.val, by omega⟩ ⟨2 * s, by linarith [hs.1], by linarith⟩ (by dsimp only; omega) ?_
      push_cast; field_simp
    · refine key ⟨2 * i.val + 1, by omega⟩ ⟨2 * s - 1, by linarith, by linarith [hs.2]⟩ (by dsimp only; omega) ?_
      push_cast; field_simp; ring

/-- The strip run backwards. -/
theorem strand_rev (h : Strand M m w φ) : Strand M m (fun i => !w i.rev) fun i => seam M (φ i.rev) := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i => by rw [letter_seam, h.read]⟩
  · exact Fin.rev_injective (h.inj ((seam_involutive M).injective hij))
  · have h1 : cyclicNext (cyclicNext i).rev = i.rev := by
      ext
      simp only [cyclicNext, Fin.val_rev]
      have := i.isLt
      by_cases hi : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self, show m - (0 + 1) + 1 = m by omega, Nat.mod_self]; omega
    rw [← h1, h.step, turn_back]

/-- **The interface through a strip**, up to its direction, runs through the triangles in the order of the strip. -/
theorem run_exists (h : Strand M m w φ) (hm : 0 < m) (H : FlagSphere M.1.val ≃ₜ ST3.Sphere) :
    ∃ η, ST3.loopOf η = ST3.loopOf (P1656.ringH M.1 M.2 H ((interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩))) ∧
      Runs (M := M) φ H η := by
  cases hb : (φ ⟨0, hm⟩).2
  · exact run_false h hm hb H
  have hb' : (seam M (φ (Fin.rev ⟨0, hm⟩))).2 = false := by rw [seam_bit, strand_bit h hm, hb]; rfl
  obtain ⟨η, h1, h2⟩ := run_false (strand_rev h) hm hb' H
  have hc : (interfaceGraph M.1.val M.2).connectedComponentMk (seam M (φ (Fin.rev ⟨0, hm⟩))) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩) := by
    rw [comp_seam]
    have key : ∀ k (hk : k < m), (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨k, hk⟩) =
        (interfaceGraph M.1.val M.2).connectedComponentMk (φ ⟨0, hm⟩) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h3 : φ ⟨k + 1, hk⟩ = P1311.turn M (φ ⟨k, by omega⟩) := by
          rw [← h.step]; congr 1; ext; exact (Nat.mod_eq_of_lt hk).symm
        rw [h3, P1311.turn, comp_seam, ← ih (by omega)]
        exact link_component M _
    exact key _ _
  rw [hc] at h1
  refine ⟨η.comp ⟨Homeomorph.neg _, (Homeomorph.neg _).continuous⟩, (A03.reparametrization_eq η _).trans h1, fun i s hs => ?_⟩
  obtain ⟨t, p, h3, h4⟩ := h2 i.rev (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨t, p, by rw [h3, triangleOf_seam, Fin.rev_rev], ?_⟩
  rw [← h4]
  change η (-(((((i.val : ℝ) + s) / m : ℝ)) : ST3.LoopCircle)) = _
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : (((i.rev.val : ℝ) + (1 - s)) / m : ℝ) = -(((i.val : ℝ) + s) / m) + 1 := by
    rw [Fin.val_rev, Nat.cast_sub (by have := i.isLt; omega)]
    push_cast; field_simp; ring
  rw [e, AddCircle.coe_add, AddCircle.coe_period, add_zero, AddCircle.coe_neg]

end two
end CriticalFK.P1730
#print axioms CriticalFK.P1730.run_exists
