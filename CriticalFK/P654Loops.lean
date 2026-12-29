import CriticalFK.P654Tree
import CriticalFK.P485Power

/-! P654: the loops traced by the positive pieces of a fan are different loops of the root (the method of `P485Loops`,
along the nodes of the fan). Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P654
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The number of the piece with rank `i` at the node `a`. -/
abbrev num (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (i : ℕ) : ℕ := bySize (Φ.path z a) i

/-- What is used of the geometry at one sample of the fan. -/
structure Geo (Φ : FanSpace T Z) (z : Z) : Prop where
  step : ∀ a, StepGeometry (T.step (Φ.node z a))
  some : ∀ a i, (T.piece (Φ.node z a) (num Φ z a i)).isSome
  inj : ∀ a, Function.Injective (num Φ z a)
  field : ∀ a i, (T.disk (Φ.node z (a ++ [i]))).1.1 = (T.disk (T.shift (num Φ z a i) (Φ.node z a))).1.1
  kid : ∀ a i, RegularDisk (T.disk (T.shift (num Φ z a i) (Φ.node z a)))
  loops : ∀ a i, (T.disk (Φ.node z (a ++ [i]))).2 = (T.disk (T.shift (num Φ z a i) (Φ.node z a))).2

variable {Φ : FanSpace T Z} {z : Z}

lemma Geo.chart (h : Geo Φ z) (a : List ℕ) (i : ℕ) : P485.Chart (T.map (Φ.node z a) (num Φ z a i)) :=
  P485.map_chart (h.step a) (h.some a i)

/-- `P485.piece_jump` for the positive sign. -/
lemma piece_positive {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c)
    (hp : c.positive = true) : S07.positiveJump (T.path ω) n := by
  have hM := P485.step_matched h
  change (match S07.jumpEnumeration (T.path ω) n with
    | none => none
    | some j => S07.jumpComponent (T.branch ω) j.1 j.2) = some c at hc
  cases hj : S07.jumpEnumeration (T.path ω) n with
  | none => rw [hj] at hc; exact absurd hc (by simp)
  | some j =>
    rw [hj] at hc
    change S07.jumpComponent (T.branch ω) j.1 j.2 = some c at hc
    unfold S07.jumpComponent at hc
    split_ifs at hc with hx
    obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec hx
    rw [h1] at hc
    obtain rfl := Option.some.inj hc
    obtain ⟨a, ha, -, -, h6⟩ := hM.1 _ _ h1
    have e : a = j.2 := by
      rw [h3] at ha
      cases a <;> cases hj2 : j.2 <;> rw [hj2] at ha <;> first | rfl | exact absurd ha (by simp [S07.toBool])
    subst e
    rw [h2] at h6
    exact ⟨j, hj, h6.1 hp⟩

lemma positive_snoc (h : Geo Φ z) (a : List ℕ) (i : ℕ) :
    Φ.positive z (a ++ [i]) = true ↔ P485.PosAt T (Φ.node z a) (num Φ z a i) := by
  have e : Φ.positive z (a ++ [i]) = decide (S07.positiveJump (Φ.path z a) (num Φ z a i)) := by
    simp [FanSpace.positive]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.some a i)
  rw [e, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, hp⟩
    refine ⟨c, hc, ?_⟩
    by_contra hn
    obtain ⟨j', hj', hn'⟩ := (P485.piece_jump (h.step a) hc).2 (by simpa using hn)
    have : some j = some j' := hj.symm.trans hj'
    obtain rfl := Option.some.inj this
    exact lt_asymm hp hn'
  · rintro ⟨c', hc', hp⟩
    exact piece_positive (h.step a) hc' hp

/-- `i` is the loop of the disk at `a` which is traced by the last piece of the address `b`, seen from `a`. -/
def Rel (h : Geo Φ z) : (b a : List ℕ) → ST3.Occurrence (T.disk (Φ.node z a)).2 → Prop
  | [], _, _ => False
  | n :: b, a, i =>
      (b = [] ∧ ∃ hn : P485.PosAt T (Φ.node z a) (num Φ z a n),
        i = P485.sp (P485.step_loops (h.step a)) (.inl ⟨num Φ z a n, hn⟩)) ∨
      ∃ (j : ST3.Occurrence (T.disk (Φ.node z (a ++ [n]))).2)
        (k : ST3.Occurrence (T.disk (T.shift (num Φ z a n) (Φ.node z a))).2),
        Rel h b (a ++ [n]) j ∧ j.val = k.val ∧
          i = P485.sp (P485.step_loops (h.step a)) (.inr ⟨⟨num Φ z a n, h.some a n⟩, k⟩)

lemma rel_inj (h : Geo Φ z) {b c a : List ℕ} {i : ST3.Occurrence (T.disk (Φ.node z a)).2}
    (h1 : Rel h b a i) (h2 : Rel h c a i) : b = c := by
  induction b generalizing a c with
  | nil => exact h1.elim
  | cons n b ih =>
    cases c with
    | nil => exact h2.elim
    | cons m c =>
      rcases h1 with ⟨rfl, hn, e1⟩ | ⟨j, k, r1, v1, e1⟩ <;> rcases h2 with ⟨rfl, hm, e2⟩ | ⟨j', k', r2, v2, e2⟩
      · have := (P485.sp (P485.step_loops (h.step a))).injective (e1.symm.trans e2)
        rw [h.inj a (congrArg Subtype.val (Sum.inl_injective this))]
      · exact absurd ((P485.sp (P485.step_loops (h.step a))).injective (e1.symm.trans e2)) (by simp)
      · exact absurd ((P485.sp (P485.step_loops (h.step a))).injective (e1.symm.trans e2)) (by simp)
      · have := Sum.inr_injective ((P485.sp (P485.step_loops (h.step a))).injective (e1.symm.trans e2))
        obtain ⟨e3, e4⟩ := Sigma.mk.inj_iff.1 this
        have e5 : n = m := h.inj a (congrArg Subtype.val e3)
        subst e5
        have e6 : j = j' := Subtype.ext (by rw [v1, v2, eq_of_heq e4])
        rw [ih r1 (e6 ▸ r2)]

lemma rel_trace (h : Geo Φ z) {b a : List ℕ} {i : ST3.Occurrence (T.disk (Φ.node z a)).2} (h1 : Rel h b a i) :
    OnePoint.some '' (Φ.viewFrom z a b '' sphere 0 1) ⊆ (ST3.occurrenceLoop i).trace := by
  induction b generalizing a with
  | nil => exact h1.elim
  | cons n b ih =>
    have hs := (P485.step_loops (h.step a)).choose_spec
    rcases h1 with ⟨rfl, hn, rfl⟩ | ⟨j, k, r1, v, rfl⟩
    · obtain ⟨c, hc, -⟩ := id hn
      have e := (hs.1 ⟨num Φ z a n, hn⟩ c hc).1
      change (ST3.occurrenceLoop (P485.sp (P485.step_loops (h.step a)) (.inl ⟨num Φ z a n, hn⟩))).trace = _ at e
      refine Subset.trans (image_mono ?_) e.symm.subset
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hc0, -, -, hl, -⟩ := P485.piece_geometry (h.step a) hc
      have hr := h.kid a n
      obtain ⟨t, ht, rfl⟩ := P485.label_surj' one_pos hr.2.1 (mem_sphere_zero_iff_norm.1 hr.1) (forward c) w hw
      exact ⟨t * c.perimeter, ⟨mul_nonneg ht.1 hc0.le, mul_le_of_le_one_left hc0.le ht.2⟩, (hl t ht).symm⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.some a n)
      have e := (hs.2 ⟨num Φ z a n, h.some a n⟩ k c hc).1
      change (ST3.occurrenceLoop (P485.sp (P485.step_loops (h.step a)) (.inr ⟨⟨num Φ z a n, h.some a n⟩, k⟩))).trace = _ at e
      refine Subset.trans ?_ e.symm.subset
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨Φ.viewFrom z (a ++ [n]) b w, ?_, rfl⟩
      have e1 : ST3.occurrenceLoop j = ST3.occurrenceLoop k := by unfold ST3.occurrenceLoop; rw [v]
      have e2 := ih r1 ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [e1] at e2
      exact e2

lemma rel_exists (h : Geo Φ z) (b : List ℕ) (n : ℕ) (a : List ℕ)
    (hn : P485.PosAt T (Φ.node z (a ++ b)) (num Φ z (a ++ b) n)) : ∃ i, Rel h (b ++ [n]) a i := by
  induction b generalizing a with
  | nil => rw [List.append_nil] at hn; exact ⟨_, Or.inl ⟨rfl, hn, rfl⟩⟩
  | cons m b ih =>
    obtain ⟨j, hj⟩ := ih (a ++ [m]) (by simpa using hn)
    refine ⟨_, Or.inr ⟨j, ⟨j.val, ?_⟩, hj, rfl, rfl⟩⟩
    exact h.loops a m ▸ j.2

/-- **Only finitely many positive cells of the fan are large.** -/
theorem positive_finite (h : Geo Φ z) {ε : ℝ} (hε : 0 < ε) :
    {a | Φ.positive z a = true ∧ ENNReal.ofReal ε ≤ ediam (cell Φ z a)}.Finite := by
  obtain ⟨δ, hδ, hd⟩ := P157.sphere_diam hε
  set S := {a : List ℕ | a ≠ [] ∧ Φ.positive z a = true ∧ ENNReal.ofReal ε ≤ ediam (cell Φ z a)} with hS
  suffices hf : S.Finite from (hf.insert []).subset fun a ha => by
    by_cases h0 : a = []
    · exact Or.inl h0
    · exact Or.inr ⟨h0, ha⟩
  have hex : ∀ a : S, ∃ i, Rel h a.1 [] i := by
    rintro ⟨a, h0, h1, -⟩
    obtain ⟨b, n, rfl⟩ : ∃ b n, a = b ++ [n] := ⟨_, _, (List.dropLast_append_getLast h0).symm⟩
    exact rel_exists h b n [] ((positive_snoc h b n).1 h1)
  choose occ hocc using hex
  have hlarge : ∀ a : S, δ < (ST3.occurrenceLoop (occ a)).diameter := fun a => by
    have hC := viewFrom_chart Φ z h.chart [] a.1
    have h4 := hd (Φ.view z a.1 '' sphere 0 1) ((image_mono sphere_subset_closedBall).trans hC.closed.image_subset)
      (a.2.2.2.trans (P121.U4_7_domain_of _ hC.diff hC.cont))
    refine h4.trans_le (diam_mono (rel_trace h (hocc a)) ?_)
    have hb : IsCompact (univ : Set ST3.Sphere) := isCompact_univ
    exact hb.isBounded.subset (subset_univ _)
  have hfin : Finite {i : ST3.Occurrence (T.disk (Φ.node z [])).2 | δ < (ST3.occurrenceLoop i).diameter} :=
    (ST3.finite_large_occurrences (T.disk (Φ.node z [])).2 δ hδ).to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun a : S => (⟨occ a, hlarge a⟩ : {i : ST3.Occurrence (T.disk (Φ.node z [])).2 | δ < (ST3.occurrenceLoop i).diameter})) ?_)
  intro a b hab
  have e : occ a = occ b := congrArg Subtype.val hab
  exact Subtype.ext (rel_inj h (hocc a) (e ▸ hocc b))

end CriticalFK.P654

#print axioms CriticalFK.P654.positive_finite
