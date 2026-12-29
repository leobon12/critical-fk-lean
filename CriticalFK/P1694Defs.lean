import CriticalFK.P560Plan
import CriticalFK.P1693Sweep
import CriticalFK.P1696Rank

/-! One run is followed along the ultrafilter `V` of P1696.
A terminal stops the caller at a fixed address a of the limit tree. Here: the statement, the address, and the children which are cut off later. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

/-- What is missing in `P560.Extra`. In a fresh disk no label stands at the very end of the rim; both sides of a route are positive before
the lifetime. -/
structure Proper (t : S12.PrimaryInput) : Prop where
  full : ∀ a, 0 < sourceOf (t a) → ∀ j, Present t a j
  alive : ∀ a v, t a = .inr v → ∀ s : ℝ≥0, (s : ℝ≥0∞) < life v → ∀ i : Fin 2,
    0 < path v s i ∧ (0 < s → 0 < Function.leftLim (fun r => path v r i) s)

/-- **The repaired statement**: `P560.Gap5` for limit trees with the two clauses. -/
def Repaired : Prop := P560.Gap1 → ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t C C', Proper t →
  Run c P x m t C → Run c P' x' m' t C' → C.1 = C'.1 →
    ∀ b i, TermIndex c b i → C.2.1 b i = C'.2.1 b i ∧ C.2.2 b i = C'.2.2 b i

/-! One sequence from two. -/

def mix {A : Type*} (f g : ℕ → A) (n : ℕ) : A := if n % 2 = 0 then f (n / 2) else g (n / 2)

theorem half : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)

theorem mix_ev {A B : Type*} {f g : ℕ → A} {f' g' : ℕ → B} {q : A → B → Prop} (h : ∀ᶠ n in atTop, q (f n) (f' n))
    (h' : ∀ᶠ n in atTop, q (g n) (g' n)) : ∀ᶠ n in atTop, q (mix f g n) (mix f' g' n) := by
  filter_upwards [half.eventually h, half.eventually h'] with n h1 h2
  unfold mix; split_ifs <;> assumption

theorem mix_all {A B : Type*} {f g : ℕ → A} {f' g' : ℕ → B} {q : A → B → Prop} (h : ∀ n, q (f n) (f' n))
    (h' : ∀ n, q (g n) (g' n)) (n : ℕ) : q (mix f g n) (mix f' g' n) := by
  unfold mix; split_ifs
  exacts [h _, h' _]

theorem mix_tendsto {A B X : Type*} {f g : ℕ → A} {f' g' : ℕ → B} {F : A → B → X} {l : Filter X} (h : Tendsto (fun n => F (f n) (f' n)) atTop l)
    (h' : Tendsto (fun n => F (g n) (g' n)) atTop l) : Tendsto (fun n => F (mix f g n) (mix f' g' n)) atTop l :=
  fun s hs => mix_ev (q := fun a b => F a b ∈ s) (h hs) (h' hs)

theorem even_ev {q : ℕ → Prop} (h : ∀ᶠ n in atTop, q n) : (∀ᶠ n in atTop, q (2 * n)) ∧ ∀ᶠ n in atTop, q (2 * n + 1) := by
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  exact ⟨eventually_atTop.2 ⟨N, fun n hn => h _ (by omega)⟩, eventually_atTop.2 ⟨N, fun n hn => h _ (by omega)⟩⟩

theorem mix_even {A : Type*} (f g : ℕ → A) (n : ℕ) : mix f g (2 * n) = f n := by simp [mix]
theorem mix_odd {A : Type*} (f g : ℕ → A) (n : ℕ) : mix f g (2 * n + 1) = g n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [mix, h1, h2]

section
variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}

/-- **A named caller has the same address in two runs with the same limit tree.** -/
theorem common (h : Run c P x m t C) (h' : Run c P' x' m' t C') {e : S12.Address} (he : e ∈ names c) :
    ∃ a v, t a = .inr v ∧ (∀ᶠ j in atTop, mosaicCaller (x j) e = finiteCaller (x j) a) ∧
      ∀ᶠ j in atTop, mosaicCaller (x' j) e = finiteCaller (x' j) a := by
  have hs : Seq (mix P P') (mix x x') t := by
    refine ⟨mix_tendsto (f' := P) (g' := P') (F := fun a _ => a) h.seq.scale h'.seq.scale, fun a => ?_, fun a ε hε => ?_⟩
    · exact mix_tendsto (F := fun (P : ℝ) (x : PalmSample) => finitePrimary x P (pairAreaUnit P) a) (h.seq.node a) (h'.seq.node a)
    · exact mix_ev (q := fun (P : ℝ) (x : PalmSample) => Balanced x P a ε) (h.seq.ring a ε hε) (h'.seq.ring a ε hε)
  let H : ∀ j, Placement (mix x x' j) := fun j =>
    (mix_all (f' := x) (g' := x') (q := fun x _ => Nonempty (Placement x)) h.place h'.place j).some
  obtain ⟨g, -⟩ := P1159.SeqBase_of _ _ t H h.fine.good hs
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g e
    (mix_ev (f' := x) (g' := x') (q := fun x _ => ∃ d, mosaicCaller x e = some d) (h.named he) (h'.named he))
  obtain ⟨h1, h2⟩ := even_ev hf
  refine ⟨a, v, hv, h1.mono fun n hn => ?_, h2.mono fun n hn => ?_⟩
  · have hn : mosaicCaller (mix x x' (2 * n)) e = finiteCaller (mix x x' (2 * n)) a := hn
    rwa [mix_even] at hn
  · have hn : mosaicCaller (mix x x' (2 * n + 1)) e = finiteCaller (mix x x' (2 * n + 1)) a := hn
    rwa [mix_odd] at hn
end

/-- One run, with a terminal request and the address of its caller. -/
structure Ctx (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput) (C : ChartCut c)
    (i : ℕ) (e : S12.Address) (s : MosaicTime) (a : S12.Address) (v : S12.PrimaryNode) : Prop where
  run : Run c P x m t C
  prop : Proper t
  req : (reqs c)[i]? = some (.terminal e s)
  node : t a = .inr v
  spot : ∀ᶠ j in atTop, mosaicCaller (x j) e = finiteCaller (x j) a

/-- The step of the stop. -/
abbrev stp (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (s : MosaicTime) (j : ℕ) : ℕ :=
  requestStep (x j) (P j) (reqs c) (m j) e s

/-- The child number k is cut off after the stop. -/
def After (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (s : MosaicTime)
    (a : S12.Address) (k : ℕ) : Prop :=
  ∀ I, Cuts x a k I → ∀ᶠ j in (V : Filter ℕ), stp c P x m e s j ≤ I j

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode}

/-- Each child is cut off at one step. -/
theorem cuts_same (hF : ∀ b, ∀ᶠ j in atTop, ∃ d, finiteCaller (x j) b = some d ∧ 0 < d.disk.filling.1) {k : ℕ} {I I' : ℕ → ℕ}
    (h : Cuts x a k I) (h' : Cuts x a k I') : ∀ᶠ j in atTop, I j = I' j := by
  filter_upwards [h, h', hF (P873.child a k)] with j ⟨e, c, h1, h2, h3⟩ ⟨e', c', h1', h2', h3'⟩ ⟨d, h4, h5⟩
  cases h2.symm.trans h2'
  rw [h3] at h3' h4
  cases h4
  have h6 := congrArg FanCaller.disk (Option.some.inj h3')
  rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at h6
  rw [P505.detachedCaller_disk] at h5
  exact step_eq h1 h1' h5 subset_rfl (by rw [h6])

theorem Ctx.full (K : Ctx c P x m t C i e s a v) (b : S12.Address) :
    ∀ᶠ j in atTop, ∃ d, finiteCaller (x j) b = some d ∧ 0 < d.disk.filling.1 := by
  obtain ⟨H, -, hF⟩ := K.run.base
  exact hF b

theorem Ctx.named (K : Ctx c P x m t C i e s a v) : e ∈ names c :=
  P1578.names_of (List.mem_of_getElem? K.req) rfl .refl

theorem after_or (K : Ctx c P x m t C i e s a v) (k : ℕ) {I : ℕ → ℕ} (hI : Cuts x a k I) :
    (After c P x m e s a k ∧ ∀ᶠ j in (V : Filter ℕ), stp c P x m e s j ≤ I j) ∨
      (¬ After c P x m e s a k ∧ ∀ᶠ j in (V : Filter ℕ), I j < stp c P x m e s j) := by
  by_cases h : ∀ᶠ j in (V : Filter ℕ), stp c P x m e s j ≤ I j
  · refine Or.inl ⟨fun I' hI' => ?_, h⟩
    filter_upwards [h, along (cuts_same K.full hI hI')] with j h1 h2
    exact h2 ▸ h1
  · exact Or.inr ⟨fun h' => h (h' I hI), (Ultrafilter.eventually_not.2 h).mono fun j hj => not_le.1 hj⟩

end
end CriticalFK.P1694
