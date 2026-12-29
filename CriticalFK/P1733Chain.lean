import CriticalFK.P1733Level

/-! P1733: exchange: source number and path at one address are free given everything else that is known. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660 P1678

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Forget the source number at `a`. -/
def dropS (a : List ℕ) (i : Info') : Info' := (i.1, Function.update i.2 a 0)
/-- Forget the path at `a`. -/
def dropP (a : List ℕ) (c : CornerPath) (i : Info') : Info' := (Function.update i.1 a c, i.2)

theorem measurable_dropS (a : List ℕ) : Measurable (dropS a) :=
  measurable_fst.prodMk ((P660.measurable_update (X := ℝ) a).comp (measurable_snd.prodMk measurable_const))
theorem measurable_dropP (a : List ℕ) (c : CornerPath) : Measurable (dropP a c) :=
  ((P660.measurable_update (X := CornerPath) a).comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd

theorem source_zero {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) (a : List ℕ) :
    Free Φ.law (fun z => dropS a (kno Φ F ω0 0 z)) (fun z => Φ.marks z a 0) I01.seedLaw := by
  have hm := h.2.2.2.2.2.1
  have hs : ∀ b, Measurable fun m : Marks => m b 0 := fun b => (measurable_pi_apply 0).comp (measurable_pi_apply b)
  refine (free_iff ((measurable_dropS a).comp (measurable_kno h F ω0 0)) ((hs a).comp hm)).2 fun N hN h0 => ?_
  let D : Marks → Info' := fun m => (fun _ => T.path ω0, Function.update (fun b => m b 0) a 0)
  have mD : Measurable D := measurable_const.prodMk
    ((P660.measurable_update (X := ℝ) a).comp ((Measurable.of_eval hs).prodMk measurable_const))
  have e : ∀ z, (dropS a ∘ kno Φ F ω0 0) z = D (Φ.marks z) := fun z => by simp [dropS, kno, infoF, allP, D]
  let S : Set Marks := {m | I01.seedLaw {t | (D m, t) ∈ N} = 0 ∧ (D m, m a 0) ∈ N}
  have hS : MeasurableSet S := (((measurable_measure_prodMk_left hN).comp mD) (measurableSet_singleton 0)).inter ((mD.prodMk (hs a)) hN)
  have h1 : marksLaw S = 0 := marks_null (a, 0) hS fun m => by
    have hD : ∀ t, D (put m (a, 0) t) = D m := fun t => by
      refine Prod.ext rfl (funext fun b => ?_)
      by_cases hb : b = a
      · subst hb; simp [D]
      · simp only [D, Function.update_of_ne hb]
        exact put_ne m t fun he => hb (congrArg Prod.fst he)
    by_cases hb : I01.seedLaw {t | (D m, t) ∈ N} = 0
    · refine measure_mono_null (fun t ht => ?_) hb
      have := ht.2
      rw [hD] at this
      change (_, put m (a, 0) t a 0) ∈ N at this
      rwa [put_same m (a, 0) t] at this
    · refine measure_mono_null (t := ∅) (fun t ht => ?_) measure_empty
      have := ht.1
      rw [hD] at this
      exact hb this
  rw [← P910_marks h, Measure.map_apply hm hS] at h1
  filter_upwards [h0, measure_eq_zero_iff_ae_notMem.1 h1] with z h2 h3 h4
  rw [e] at h2 h4
  exact h3 ⟨h2, h4⟩
where
  P910_marks {Φ : FanSpace T Z} (h : IsFan Φ) : Φ.law.map Φ.marks = marksLaw := by
    have hu := unit_prob h.1
    have hd : Measurable fun z => T.disk (Φ.node z []) := h.1.2.1.comp (h.2.2.2.2.1 _)
    have hl := h.2.2.2.2.2.2.1
    change _ = unitLaw.prod marksLaw at hl
    have := congrArg Measure.snd hl
    rwa [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (hd.prodMk h.2.2.2.2.2.1)] at this

/-- **The source number at `a`** is free given all other source numbers and all paths. -/
theorem source_free {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (a : List ℕ) :
    ∀ d, Free Φ.law (fun z => dropS a (kno Φ F ω0 d z)) (fun z => Φ.marks z a 0) I01.seedLaw
  | 0 => source_zero h F ω0 a
  | d + 1 => by
    have hp := h.2.2.2.1
    have hs := split_prob h.1
    have mk := measurable_kno h F ω0 d
    have mp := measurable_paths h F d
    have ms : Measurable fun z => Φ.marks z a 0 := (measurable_pi_apply 0).comp ((measurable_pi_apply a).comp h.2.2.2.2.2.1)
    have mg := (measurable_dropS a).comp mk
    have h2 := (paths_free h hF ω0 d).less mk mp (k := fun i : Info' => (dropS a i, i.2 a))
      ((measurable_dropS a).prodMk ((measurable_pi_apply a).comp measurable_snd))
    have h3 := (swap mg ms mp (source_free h hF ω0 a d) h2).less (mg.prodMk mp) ms (measurable_upP F d)
    have e : (fun z => dropS a (kno Φ F ω0 (d + 1) z)) = fun z => upP F d (dropS a (kno Φ F ω0 d z), paths Φ F d z) := by
      funext z; rw [kno_succ]; rfl
    rw [e]; exact h3

/-- **The path at `a`** is free given all source numbers and all other paths. -/
theorem path_free {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) {a : List ℕ} (ha : a ∈ F) (c : CornerPath) (n : ℕ) :
    Free Φ.law (fun z => dropP a c (kno Φ F ω0 (a.length + 1 + n) z)) (fun z => Φ.path z a) (uniformSplitLaw 1) := by
  have hp := h.2.2.2.1
  have hs := split_prob h.1
  have mpa : Measurable fun z => Φ.path z a := h.1.2.2.1.comp (h.2.2.2.2.1 a)
  induction n with
  | zero =>
    have hal : a ∈ lev F a.length := mem_lev.2 ⟨ha, rfl⟩
    have mk := measurable_kno h F ω0 a.length
    have mp := measurable_paths h F a.length
    have h1 := (coord mk mp (paths_free h hF ω0 a.length) ⟨a, hal⟩ c).less
      (mk.prodMk ((P660.measurable_update (X := CornerPath) _).comp (mp.prodMk measurable_const))) mpa (measurable_upP F a.length)
    have e : (fun z => dropP a c (kno Φ F ω0 (a.length + 1 + 0) z)) =
        fun z => upP F a.length (kno Φ F ω0 a.length z, Function.update (paths Φ F a.length z) ⟨a, hal⟩ c) := by
      funext z
      rw [Nat.add_zero, kno_succ]
      refine Prod.ext (funext fun b => ?_) rfl
      by_cases hb : b = a
      · subst hb; simp [dropP, upP, hal]
      · simp only [dropP, upP, Function.update_of_ne hb]
        split_ifs with hl
        · rw [Function.update_of_ne fun e => hb (congrArg Subtype.val e)]
        · rfl
    rw [e]; exact h1
  | succ n ih =>
    set d := a.length + 1 + n with hd
    have mk := measurable_kno h F ω0 d
    have mp := measurable_paths h F d
    have mg := (measurable_dropP a c).comp mk
    have h2 := (paths_free h hF ω0 d).less mk mp (k := fun i : Info' => (dropP a c i, i.1 a))
      ((measurable_dropP a c).prodMk ((measurable_pi_apply a).comp measurable_fst))
    have e1 : ∀ z, (kno Φ F ω0 d z).1 a = Φ.path z a := fun z => congrArg T.path (allP_eq Φ ω0 z ha (by omega))
    simp only [e1] at h2
    have h3 := (swap mg mpa mp ih h2).less (mg.prodMk mp) mpa (measurable_upP F d)
    have hal : a ∉ lev F d := fun hc => by have := (mem_lev.1 hc).2; omega
    have e : (fun z => dropP a c (kno Φ F ω0 (a.length + 1 + (n + 1)) z)) = fun z => upP F d (dropP a c (kno Φ F ω0 d z), paths Φ F d z) := by
      funext z
      rw [← Nat.add_assoc, ← hd, kno_succ]
      refine Prod.ext (funext fun b => ?_) rfl
      by_cases hb : b = a
      · subst hb; simp [dropP, upP, hal]
      · simp only [dropP, upP, Function.update_of_ne hb]
    rw [e]; exact h3

end CriticalFK.P1733
