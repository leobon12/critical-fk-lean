import CriticalFK.P485Tree

/-! P485: the loops traced by the positive pieces on a chain are different loops of the root. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P485
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

abbrev PosAt (T : TreeSpace Ω) (ω : Ω) (n : ℕ) : Prop := ∃ c, T.piece ω n = some c ∧ c.positive = true

/-- The numbering of the loops of a node. -/
def sp (h : LoopsSplit (T.step ω)) : ({n : ℕ // PosAt T ω n} ⊕
    (Σ n : {n : ℕ // (T.piece ω n).isSome}, ST3.Occurrence (T.disk (T.shift n.val ω)).2)) ≃ ST3.Occurrence (T.disk ω).2 :=
  h.choose

/-- `i` is the loop traced by the last piece of the address. -/
def Rel : List ℕ → (ω : Ω) → Fine T ω → ST3.Occurrence (T.disk ω).2 → Prop
  | [], _, _, _ => False
  | n :: a, ω, h, i => (a = [] ∧ ∃ hn : PosAt T ω n, i = sp (step_loops (h [])) (.inl ⟨n, hn⟩)) ∨
      ∃ (hn : (T.piece ω n).isSome) (j : ST3.Occurrence (T.disk (T.shift n ω)).2),
        Rel a (T.shift n ω) (h.shift n) j ∧ i = sp (step_loops (h [])) (.inr ⟨⟨n, hn⟩, j⟩)

lemma rel_inj {a b : List ℕ} {h : Fine T ω} {i : ST3.Occurrence (T.disk ω).2} (h1 : Rel a ω h i) (h2 : Rel b ω h i) :
    a = b := by
  induction a generalizing ω b with
  | nil => exact h1.elim
  | cons n a ih =>
    cases b with
    | nil => exact h2.elim
    | cons m b =>
      rcases h1 with ⟨rfl, hn, e1⟩ | ⟨hn, j, r1, e1⟩ <;> rcases h2 with ⟨rfl, hm, e2⟩ | ⟨hm, k, r2, e2⟩
      · have := (sp (step_loops (h []))).injective (e1.symm.trans e2)
        have e5 : n = m := congrArg Subtype.val (Sum.inl_injective this)
        rw [e5]
      · exact absurd ((sp (step_loops (h []))).injective (e1.symm.trans e2)) (by simp)
      · exact absurd ((sp (step_loops (h []))).injective (e1.symm.trans e2)) (by simp)
      · have := Sum.inr_injective ((sp (step_loops (h []))).injective (e1.symm.trans e2))
        obtain ⟨e3, e4⟩ := Sigma.mk.inj_iff.1 this
        have e5 : n = m := congrArg Subtype.val e3
        subst e5
        rw [ih r1 (eq_of_heq e4 ▸ r2)]

lemma rel_trace {a : List ℕ} {h : Fine T ω} {i : ST3.Occurrence (T.disk ω).2} (h1 : Rel a ω h i) :
    OnePoint.some '' (fm T a ω '' sphere 0 1) ⊆ (ST3.occurrenceLoop i).trace := by
  induction a generalizing ω with
  | nil => exact h1.elim
  | cons n a ih =>
    have hs := (step_loops (h [])).choose_spec
    rcases h1 with ⟨rfl, hn, rfl⟩ | ⟨hn, j, r1, rfl⟩
    · obtain ⟨c, hc, -⟩ := id hn
      have e := (hs.1 ⟨n, hn⟩ c hc).1
      change (ST3.occurrenceLoop (sp (step_loops (h [])) (.inl ⟨n, hn⟩))).trace = _ at e
      refine Subset.trans (image_mono ?_) e.symm.subset
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hc0, -, -, hl, -⟩ := piece_geometry (h []) hc
      have hr : RegularDisk (T.disk (T.shift n ω)) := (h [n]).1
      obtain ⟨t, ht, rfl⟩ := label_surj' one_pos hr.2.1 (mem_sphere_zero_iff_norm.1 hr.1) (forward c) z hz
      exact ⟨t * c.perimeter, ⟨mul_nonneg ht.1 hc0.le, mul_le_of_le_one_left hc0.le ht.2⟩, (hl t ht).symm⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
      have e := (hs.2 ⟨n, hn⟩ j c hc).1
      change (ST3.occurrenceLoop (sp (step_loops (h [])) (.inr ⟨⟨n, hn⟩, j⟩))).trace = _ at e
      refine Subset.trans ?_ e.symm.subset
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨fm T a (T.shift n ω) z, ih r1 ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩

lemma rel_exists (a : List ℕ) (n : ℕ) (h : Fine T ω) (ha : Pr T a ω) (hn : PosAt T (sh T a ω) n) :
    ∃ i, Rel (a ++ [n]) ω h i := by
  induction a generalizing ω with
  | nil => exact ⟨_, Or.inl ⟨rfl, hn, rfl⟩⟩
  | cons m a ih =>
    obtain ⟨j, hj⟩ := ih (h.shift m) ha.2 hn
    exact ⟨_, Or.inr ⟨ha.1, j, hj, rfl⟩⟩

/-- **Only finitely many positive pieces are large** (local finiteness of the loops, iterated). -/
theorem positive_finite (h : Fine T ω) {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | ∃ b n, a = b ++ [n] ∧ Pr T a ω ∧ PosAt T (sh T b ω) n ∧
      ENNReal.ofReal ε ≤ ediam (fm T a ω '' closedBall 0 1)}.Finite := by
  obtain ⟨δ, hδ, hd⟩ := P157.sphere_diam hε
  set S := {a : List ℕ | ∃ b n, a = b ++ [n] ∧ Pr T a ω ∧ PosAt T (sh T b ω) n ∧
      ENNReal.ofReal ε ≤ ediam (fm T a ω '' closedBall 0 1)} with hS
  have hex : ∀ a : S, ∃ i, Rel a.1 ω h i := by
    rintro ⟨_, b, n, rfl, h1, h2, -⟩
    exact rel_exists b n h ((Pr_append _ _ _).1 h1).1 h2
  choose occ hocc using hex
  have hlarge : ∀ a : S, δ < (ST3.occurrenceLoop (occ a)).diameter := fun a => by
    obtain ⟨b, n, -, h1, -, h3⟩ := a.2
    have hC := fm_chart h h1
    have h4 := hd (fm T a.1 ω '' sphere 0 1) ((image_mono sphere_subset_closedBall).trans hC.closed.image_subset)
      (h3.trans (P121.U4_7_domain_of _ hC.diff hC.cont))
    refine h4.trans_le (diam_mono (rel_trace (hocc a)) ?_)
    have hb : IsCompact (univ : Set ST3.Sphere) := isCompact_univ
    exact hb.isBounded.subset (subset_univ _)
  have hfin : Finite {i : ST3.Occurrence (T.disk ω).2 | δ < (ST3.occurrenceLoop i).diameter} :=
    (ST3.finite_large_occurrences (T.disk ω).2 δ hδ).to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun a : S => (⟨occ a, hlarge a⟩ : {i : ST3.Occurrence (T.disk ω).2 | δ < (ST3.occurrenceLoop i).diameter})) ?_)
  intro a b hab
  have e : occ a = occ b := congrArg Subtype.val hab
  exact Subtype.ext (rel_inj (hocc a) (e ▸ hocc b))

end CriticalFK.P485
