import CriticalFK.P661Free
import CriticalFK.P661Repair
import CriticalFK.P660Redraw

/-! P661: in the limit fan the source number at `a` is independent of everything above `a`: the nodes at the strict
ancestors, the root disk and all other numbers. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P661
open S48

/-- The first eligible entry is unique. -/
theorem first_unique {R : Rim} {m : ℕ → ℝ} {u v : ℝ} (hu : R.First m u) (hv : R.First m v) : u = v := by
  obtain ⟨i, hi, hui, hni⟩ := hu
  obtain ⟨j, hj, hvj, hnj⟩ := hv
  rcases lt_trichotomy i j with h | h | h
  · exact (hnj i h (hi ▸ hui)).elim
  · exact hi.symm.trans (h ▸ hj)
  · exact (hni j h (hj ▸ hvj)).elim

theorem rimFrom_congr {v v' : List ℕ → S07.CornerPath} : ∀ (a b : List ℕ) (R : Rim),
    (∀ c, c <+: a → c ≠ a → v (b ++ c) = v' (b ++ c)) → rimFrom v b R a = rimFrom v' b R a
  | [], _, _, _ => rfl
  | i :: a, b, R, h => by
    have h0 : v b = v' b := by simpa using h [] (List.nil_prefix) (by simp)
    simp only [rimFrom, h0]
    refine rimFrom_congr a (b ++ [i]) _ fun c hc hn => ?_
    simpa using h (i :: c) (List.cons_prefix_cons.2 ⟨rfl, hc⟩) (by simpa using hn)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The rim at `a` reads the nodes at the strict ancestors only. -/
theorem rim_congr (Φ : FanSpace T Z) {z z' : Z} {a : List ℕ}
    (h : ∀ c, c <+: a → c ≠ a → Φ.node z c = Φ.node z' c) : Φ.rim z a = Φ.rim z' a :=
  rimFrom_congr a [] _ fun c hc hn => by simp only [List.nil_append, FanSpace.path, h c hc hn]

/-- Numbers other than the source number at `a`. -/
abbrev Off (a : List ℕ) := {p : List ℕ × ℕ // p ≠ (a, 0)}

/-- What lies above `a`, down to depth `d`. -/
def above (Φ : FanSpace T Z) (a : List ℕ) (d : ℕ) (z : Z) :
    (LoopDisk × (Off a → ℝ)) × ({b : List ℕ // b <+: a ∧ b.length < d} → Ω) :=
  ((T.disk (Φ.node z []), fun p => Φ.marks z p.1.1 p.1.2), fun b => Φ.node z b.1)

/-- The almost sure clauses of a fan. -/
def Nice (Φ : FanSpace T Z) (z : Z) : Prop :=
  (∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i) ∧
  ∀ a, ∃ u, (Φ.rim z a).First (fun j => Φ.marks z (Φ.rim z a).birth (j + 1)) u ∧
    S07.sidePath (Φ.path z a) .left 0 = (Φ.rim z a).own u

theorem nice_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Nice Φ z := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, -⟩ := h
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

theorem above_node {Φ : FanSpace T Z} {a : List ℕ} {d : ℕ} {z z' : Z} (e : above Φ a d z = above Φ a d z')
    {c : List ℕ} (hc : c <+: a) (hd : c.length < d) : Φ.node z c = Φ.node z' c :=
  congrFun (congrArg Prod.snd e) ⟨c, hc, hd⟩

theorem above_mark {Φ : FanSpace T Z} {a : List ℕ} {d : ℕ} {z z' : Z} (e : above Φ a d z = above Φ a d z')
    {c : List ℕ} {i : ℕ} (hc : (c, i) ≠ (a, 0)) : Φ.marks z c i = Φ.marks z' c i :=
  congrFun (congrArg (fun q => q.1.2) e) ⟨(c, i), hc⟩

theorem above_rim {Φ : FanSpace T Z} {a : List ℕ} {d : ℕ} {z z' : Z} (e : above Φ a d z = above Φ a d z')
    {c : List ℕ} (hc : c <+: a) (hd : c.length ≤ d) : Φ.rim z c = Φ.rim z' c :=
  rim_congr Φ fun b hb hn => above_node e (hb.trans hc) (lt_of_lt_of_le
    (lt_of_le_of_ne hb.length_le fun h => hn (hb.eq_of_length h)) hd)

/-- Disk and target of the next ancestor are functions of what lies above. -/
theorem above_ask {Φ : FanSpace T Z} {a : List ℕ} {z z' : Z} (hz : Nice Φ z) (hz' : Nice Φ z') {b : List ℕ}
    (hb : b <+: a) (hn : b ≠ a) (e : above Φ a b.length z = above Φ a b.length z') :
    ask T (Φ.node z b) = ask T (Φ.node z' b) := by
  have hr := above_rim e hb le_rfl
  refine Prod.ext ?_ ?_
  · change T.disk (Φ.node z b) = T.disk (Φ.node z' b)
    rcases List.eq_nil_or_concat b with rfl | ⟨b, i, rfl⟩
    · exact congrArg (fun q => q.1.1) e
    · rw [List.concat_eq_append] at *
      rw [hz.1, hz'.1]
      have h1 : Φ.node z b = Φ.node z' b := above_node e ((List.prefix_append b [i]).trans hb) (by simp)
      have h2 : Φ.marks z (b ++ [i]) 0 = Φ.marks z' (b ++ [i]) 0 := above_mark e (by simpa using hn)
      have h3 : Φ.Fresh z (b ++ [i]) ↔ Φ.Fresh z' (b ++ [i]) := by simp only [FanSpace.Fresh, hr]
      simp only [FanSpace.given, FanSpace.path, h1, h2, h3]
  · obtain ⟨u, h1, h2⟩ := hz.2 b
    obtain ⟨u', h1', h2'⟩ := hz'.2 b
    have h3 : (fun j => Φ.marks z (Φ.rim z b).birth (j + 1)) = fun j => Φ.marks z' (Φ.rim z' b).birth (j + 1) := by
      funext j; rw [hr]; exact above_mark e (by simp)
    rw [h3, hr] at h1
    change S07.sidePath (Φ.path z b) .left 0 = S07.sidePath (Φ.path z' b) .left 0
    rw [h2, h2', hr, first_unique h1 h1']

theorem above_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (d : ℕ) : Measurable (above Φ a d) := by
  obtain ⟨h1, -, -, -, h2, h3, -⟩ := h
  refine ((h1.2.1.comp (h2 [])).prodMk (Measurable.of_eval fun p => ?_)).prodMk (Measurable.of_eval fun b => h2 b.1)
  exact (measurable_pi_apply p.1.2).comp ((measurable_pi_apply p.1.1).comp h3)

theorem mark_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (i : ℕ) : Measurable fun z => Φ.marks z a i :=
  (measurable_pi_apply i).comp ((measurable_pi_apply a).comp h.2.2.2.2.2.1)

/-- Start: the root disk and the other numbers. -/
theorem free_start {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) :
    Free Φ.law (fun z => (T.disk (Φ.node z []), fun p : Off a => Φ.marks z p.1.1 p.1.2)) (fun z => Φ.marks z a 0) := by
  have hf := h
  obtain ⟨h1, -, -, hp, h2, h3, h4, -⟩ := h
  have hu : IsProbabilityMeasure unitLaw := by
    rw [← h1.2.2.2.2.2.1]; exact (Measure.isProbabilityMeasure_map_iff h1.2.1.aemeasurable).2 h1.1
  let ν : Measure (List ℕ → ℕ → ℝ) := Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ => I01.seedLaw
  -- the numbers alone
  have h5 : Free ν (fun m (p : Off a) => m p.1.1 p.1.2) (fun m => m a 0) := by
    have e : (Measure.infinitePi fun _ : List ℕ × ℕ => I01.seedLaw).map (fun m b i => m (b, i)) = ν :=
      Measure.infinitePi_map_curry (fun (_ : List ℕ) (_ : ℕ) => I01.seedLaw)
    have hm : Measurable fun (m : List ℕ × ℕ → ℝ) b i => m (b, i) :=
      Measurable.of_eval fun b => Measurable.of_eval fun i => measurable_pi_apply (b, i)
    intro C B hC hB
    have c1 : Measurable fun (m : List ℕ → ℕ → ℝ) (p : Off a) => m p.1.1 p.1.2 := by fun_prop
    have c2 : Measurable fun (m : List ℕ → ℕ → ℝ) => m a 0 := by fun_prop
    rw [← e, Measure.map_apply hm ((c1 hC).inter (c2 hB)), Measure.map_apply hm (c1 hC)]
    exact free_coordinate (a, 0) C B hC hB
  have h6 : Free (unitLaw.prod ν) (fun q => (q.1, fun p : Off a => q.2 p.1.1 p.1.2)) (fun q => q.2 a 0) := by
    intro C B hC hB
    have c1 : Measurable fun (q : LoopDisk × (List ℕ → ℕ → ℝ)) => (q.1, fun p : Off a => q.2 p.1.1 p.1.2) := by fun_prop
    have c2 : Measurable fun (q : LoopDisk × (List ℕ → ℕ → ℝ)) => q.2 a 0 := by fun_prop
    rw [Measure.prod_apply ((c1 hC).inter (c2 hB)), Measure.prod_apply (c1 hC),
      ← lintegral_mul_const _ (measurable_measure_prodMk_left (c1 hC))]
    exact lintegral_congr fun y => h5 (Prod.mk y ⁻¹' C) B (measurable_prodMk_left hC) hB
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h1.2.1.comp (h2 [])).prodMk h3
  rw [show unitLaw.prod ν = Φ.law.map fun z => (T.disk (Φ.node z []), Φ.marks z) from h4.symm] at h6
  exact h6.of_map hm (by fun_prop) (by fun_prop)

/-- **The source number at `a` is independent of what lies above.** -/
theorem free_above [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) :
    ∀ d ≤ a.length, Free Φ.law (above Φ a d) (fun z => Φ.marks z a 0) := by
  have := P660.standard_loopDisk
  have := h.2.2.2.1
  intro d
  induction d with
  | zero =>
    intro _
    have h0 : ∀ b : {b : List ℕ // b <+: a ∧ b.length < 0}, False := fun b => absurd b.2.2 (Nat.not_lt_zero _)
    refine ((free_start h a).comp (f := fun q => (q, fun b => (h0 b).elim)) (measurable_id.prodMk
      (Measurable.of_eval fun b => (h0 b).elim))).congr fun z => Prod.ext rfl (funext fun b => (h0 b).elim)
  | succ d ih =>
    intro hd
    have ih := ih (by omega)
    have hb : a.take d <+: a := List.take_prefix d a
    have hl : (a.take d).length = d := by rw [List.length_take]; omega
    have hne : a.take d ≠ a := fun e => by have := congrArg List.length e; omega
    have hA := above_measurable h a d
    have hN : Measurable fun z => Φ.node z (a.take d) := h.2.2.2.2.1 _
    have hW : Measurable fun z => ask T (Φ.node z (a.take d)) := (P660.measurable_ask h.1).comp hN
    obtain ⟨κ, -, hκ⟩ := h.2.2.2.2.2.2.2.2.2
    have h1 : Free Φ.law (fun z => (above Φ a d z, Φ.node z (a.take d))) (fun z => Φ.marks z a 0) := by
      refine ih.step hA (mark_measurable h a 0) hW (nice_ae h) (fun z hz z' hz' e => ?_) hN (κ := κ) fun C B D hC hB hD => ?_
      · refine above_ask hz hz' hb hne ?_
        rwa [hl]
      · let g : (({a : List ℕ // a.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ)) →
            ((LoopDisk × (Off a → ℝ)) × ({b : List ℕ // b <+: a ∧ b.length < d} → Ω)) × ℝ :=
          fun q => (((q.2.1, fun p => q.2.2 p.1.1 p.1.2), fun b => q.1 ⟨b.1, b.2.2⟩), q.2.2 a 0)
        have hg : Measurable g := by fun_prop
        have e := hκ d {a.take d} (g ⁻¹' (C ×ˢ B)) (fun _ => D) (by simpa using hl) (hg (hC.prod hB)) fun _ => hD
        simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at e
        exact e
    let f : ((LoopDisk × (Off a → ℝ)) × ({b : List ℕ // b <+: a ∧ b.length < d} → Ω)) × Ω →
        (LoopDisk × (Off a → ℝ)) × ({b : List ℕ // b <+: a ∧ b.length < d + 1} → Ω) :=
      fun q => (q.1.1, fun b => if hb : b.1.length < d then q.1.2 ⟨b.1, b.2.1, hb⟩ else q.2)
    have hf : Measurable f := by
      refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun b => ?_)
      by_cases hb : b.1.length < d
      · simp only [hb, dite_true]
        exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
      · simp only [hb, dite_false]
        exact measurable_snd
    refine (h1.comp hf).congr fun z => Prod.ext rfl (funext fun b => ?_)
    by_cases hb' : b.1.length < d
    · simp only [f, hb', dite_true]; rfl
    · have hle : b.1.length = d := by have := b.2.2; omega
      have h6 : b.1 = a.take d := (List.prefix_iff_eq_take.1 b.2.1).trans (congrArg (fun i => a.take i) hle)
      have h7 : (f (above Φ a d z, Φ.node z (a.take d))).2 b = Φ.node z (a.take d) := dite_eq_right hb'
      exact h7.trans (congrArg (Φ.node z) h6.symm)

end CriticalFK.P661
