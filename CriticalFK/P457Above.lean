import CriticalFK.P457Tree
import CriticalFK.P143Joint
import MoT.Pf.S27_F1a

/-! # P457, part 3. The beads shrink: the deterministic part

`Above`: inside a bead the path stays at or above the base. If the path has no two linked times before `T`, the beads shrink. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P457
open S42

/-- Inside each bead the path stays at or above the base of the bead (an excursion). `Traces` reads only the ends of the beads. -/
def Above (N : Nest) (x : ℝ → ℝ) : Prop := ∀ (k : ℕ) (σ : List ℕ) (p : ℝ × (ℝ × ℝ)), N (k :: σ) = some p →
  ∀ u ∈ Ico (N.start (k :: σ)) (N.start (k :: σ) + p.2.2), N.base (k :: σ) ≤ x u

/-- The repaired statement of `S42.Q11_shrink`: with the hypothesis `Above`. -/
def Q11_shrink' : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (μ : Measure SidePath) (M : ℝ × ℝ → Measure SidePath),
  Masses n1 n3 c → IsCauchySide μ → Harmonic n1 μ → IsBridge n1 μ M →
  ∀ᵐ q ∂bridgeLaw n1 M, ∀ N : Nest, N [] = some (0, q.1) → Fills N → Traces N (onLine q.2.val) → Above N (onLine q.2.val) → Shrinks N

variable {N : Nest}

/-! ## An infinite branch of long beads -/

def Big (N : Nest) (ε : ℝ) (σ : List ℕ) : Prop := ∃ p, N σ = some p ∧ ε ≤ p.2.2

lemma Big.up (hF : Fills N) {ε : ℝ} {τ σ : List ℕ} (h : Big N ε (τ ++ σ)) : Big N ε σ := by
  obtain ⟨q, hq, h1⟩ := h
  obtain ⟨p, hp⟩ := ancestor hF hq
  have := desc_start hF τ hq hp
  exact ⟨p, hp, by linarith [this.1, this.2]⟩

def Deep (N : Nest) (ε : ℝ) (σ : List ℕ) : Prop := ∀ n : ℕ, ∃ τ : List ℕ, n ≤ τ.length ∧ Big N ε (τ ++ σ)

lemma Deep.next (hF : Fills N) {ε : ℝ} (hε : 0 < ε) {σ : List ℕ} (h : Deep N ε σ) : ∃ k, Deep N ε (k :: σ) := by
  obtain ⟨τ, -, hτ⟩ := h 0
  obtain ⟨p, hp, -⟩ := hτ.up hF
  have hfin : {k | ENNReal.ofReal ε ≤ wT (N.row σ) k}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (trunk_ne_top hF hp) (by simpa using hε)
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ k, ∃ n : ℕ, ∀ τ : List ℕ, n ≤ τ.length → ¬ Big N ε (τ ++ k :: σ) := by
    intro k
    have := hcon k
    simp only [Deep] at this
    push Not at this
    exact this
  choose n hn using hcon'
  obtain ⟨τ, h1, h2⟩ := h (hfin.toFinset.sup n + 1)
  rcases List.eq_nil_or_concat τ with rfl | ⟨τ', k, rfl⟩
  · simp at h1
  have h3 : Big N ε (τ' ++ k :: σ) := by simpa using h2
  obtain ⟨q, hq, hq'⟩ := h3.up hF
  have hk : k ∈ hfin.toFinset := by
    simp only [Finite.mem_toFinset, mem_ofPred_eq]
    rw [wT_some (r := N.row σ) hq]
    exact ENNReal.ofReal_le_ofReal hq'
  have h4 : n k ≤ hfin.toFinset.sup n := Finset.le_sup hk
  have h5 : hfin.toFinset.sup n + 1 ≤ τ'.length + 1 := by simpa using h1
  exact hn k τ' (h4.trans (Nat.le_of_succ_le_succ h5)) h3

lemma exists_branch (hF : Fills N) {ε : ℝ} (hε : 0 < ε) (h : Deep N ε []) :
    ∃ (ρ : ℕ → List ℕ) (κ : ℕ → ℕ), ρ 0 = [] ∧ (∀ n, ρ (n + 1) = κ n :: ρ n) ∧ ∀ n, Big N ε (ρ n) := by
  choose f hf using fun σ : {σ // Deep N ε σ} => σ.2.next hF hε
  let g : ℕ → {σ // Deep N ε σ} := fun n => Nat.rec ⟨[], h⟩ (fun _ σ => ⟨f σ :: σ.1, hf σ⟩) n
  refine ⟨fun n => (g n).1, fun n => f (g n), rfl, fun n => rfl, fun n => ?_⟩
  obtain ⟨τ, -, hτ⟩ := (g n).2 0
  exact hτ.up hF

/-! ## The trunk lengths -/

/-- On a branch of long beads there are two linked times. -/
lemma branch_link {x : ℝ → ℝ} {a T ε : ℝ} (h0 : N [] = some (0, (a, T))) (hF : Fills N) (hT : Traces N x) (hA : Above N x)
    (hR : ∀ u, ContinuousWithinAt x (Ici u) u) (hL : ∀ u, ∃ l, Tendsto x (𝓝[<] u) (𝓝 l)) (hε : 0 < ε) (h : Deep N ε []) :
    ∃ s e, 0 < s ∧ s < e ∧ e < T ∧ Tendsto x (𝓝[<] s) (𝓝 (x e)) ∧ ∀ r ∈ Ico s e, x e ≤ x r := by
  obtain ⟨ρ, κ, hρ0, hρ, hbig⟩ := exists_branch hF hε h
  choose p hp hpε using hbig
  have hlen : ∀ n, (ρ n).length = n := by
    intro n
    induction n with
    | zero => rw [hρ0]; rfl
    | succ n ih => rw [hρ]; simp [ih]
  set s : ℕ → ℝ := fun n => N.start (ρ n) with hs
  set e : ℕ → ℝ := fun n => N.start (ρ n) + (p n).2.2 with he
  set b : ℕ → ℝ := fun n => N.base (ρ n) with hb
  have hstep : ∀ n, s n ≤ s (n + 1) ∧ e (n + 1) ≤ e n := by
    intro n
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have := child_start hF h1 (hp n)
    simp only [hs, he, hρ n]
    exact this
  have hsm : Monotone s := monotone_nat_of_le_succ fun n => (hstep n).1
  have hem : Antitone e := antitone_nat_of_succ_le fun n => (hstep n).2
  have hbm : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have h2 := child_base hF h1
    have h3 := (hF.pos _ _ h1).1
    simp only [hb, hρ n]
    linarith
  have hse : ∀ n m, s n + ε ≤ e m := by
    intro n m
    have h1 : s (max n m) + ε ≤ e (max n m) := by simp only [hs, he]; linarith [hpε (max n m)]
    linarith [hsm (le_max_left n m), hem (le_max_right n m)]
  have hs0 : s 0 = 0 := by simp only [hs, hρ0]; rfl
  have he0 : e 0 = T := by
    have h1 := hp 0
    rw [hρ0, h0] at h1
    have h2 : (p 0).2.2 = T := by rw [← Option.some.inj h1]
    simp only [he, h2]
    linarith
  -- values at the ends
  have hsv : ∀ n, Even n → x (s (n + 1)) = b (n + 1) := by
    intro n hn
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have h2 := start_value hT h1
    rw [ite_eq_left (by rwa [hlen]), add_zero] at h2
    simp only [hs, hb, hρ n]; exact h2
  have hev : ∀ n, ¬ Even n → x (e (n + 1)) = b (n + 1) := by
    intro n hn
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have h2 := hT (κ n) (ρ n) _ _ _ h1
    dsimp only at h2
    rw [ite_eq_right (by rwa [hlen])] at h2
    simp only [he, hb, hρ n]; exact h2.2.2
  -- limits
  have hsb : BddAbove (range s) := ⟨e 0, by rintro _ ⟨n, rfl⟩; linarith [hse n 0]⟩
  have heb : BddBelow (range e) := ⟨s 0, by rintro _ ⟨n, rfl⟩; linarith [hse 0 n]⟩
  have hsl := tendsto_atTop_ciSup hsm hsb
  have hel := tendsto_atTop_ciInf hem heb
  set S := ⨆ n, s n with hS
  set E := ⨅ n, e n with hE
  have hSE : S + ε ≤ E := le_ciInf fun m => by
    have : S ≤ e m - ε := ciSup_le fun n => by linarith [hse n m]
    linarith
  have hsS : ∀ n, s n < S := by
    intro n
    refine lt_of_le_of_ne (le_ciSup hsb n) fun hn => ?_
    have hc : ∀ m, n ≤ m → s m = S := fun m hm => le_antisymm (le_ciSup hsb m) (hn ▸ hsm hm)
    have h1 := hsv (2 * n) (by simp)
    have h2 := hsv (2 * n + 2) (by simp [parity_simps])
    rw [hc _ (by omega)] at h1 h2
    exact absurd (h1.symm.trans h2) (hbm (by omega)).ne
  have hEe : ∀ n, E < e n := by
    intro n
    refine lt_of_le_of_ne (ciInf_le heb n) fun hn => ?_
    have hc : ∀ m, n ≤ m → e m = E := fun m hm => le_antisymm (hn ▸ hem hm) (ciInf_le heb m)
    have h1 := hev (2 * n + 1) (by simp [parity_simps])
    have h2 := hev (2 * n + 3) (by simp [parity_simps])
    rw [hc _ (by omega)] at h1 h2
    exact absurd (h1.symm.trans h2) (hbm (by omega)).ne
  obtain ⟨l, hl⟩ := hL S
  have t1 : Tendsto (fun n => b (2 * n + 1)) atTop (𝓝 l) := by
    have h1 : Tendsto (fun n : ℕ => s (2 * n + 1)) atTop (𝓝[<] S) :=
      tendsto_nhdsWithin_iff.2 ⟨hsl.comp (tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id), .of_forall fun n => hsS _⟩
    exact (hl.comp h1).congr fun n => hsv (2 * n) (by simp)
  have t2 : Tendsto (fun n => b (2 * n + 1 + 1)) atTop (𝓝 (x E)) := by
    have h1 : Tendsto (fun n : ℕ => e (2 * n + 1 + 1)) atTop (𝓝[≥] E) :=
      tendsto_nhdsWithin_iff.2 ⟨hel.comp (tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id), .of_forall fun n => (hEe _).le⟩
    exact ((hR E).tendsto.comp h1).congr fun n => hev (2 * n + 1) (by simp [parity_simps])
  have t3 : Tendsto (fun n => b (2 * (n + 1) + 1)) atTop (𝓝 l) := t1.comp (tendsto_add_atTop_nat 1)
  have hlx : l = x E := le_antisymm (le_of_tendsto_of_tendsto' t1 t2 fun n => hbm.monotone (by omega))
    (le_of_tendsto_of_tendsto' t2 t3 fun n => hbm.monotone (by omega))
  refine ⟨S, E, hs0 ▸ hsS 0, by linarith, he0 ▸ hEe 0, hlx ▸ hl, fun r hr => ?_⟩
  refine le_of_tendsto' t2 fun n => ?_
  have h1 := hp (2 * n + 1 + 1)
  rw [hρ] at h1
  have h2 := hA _ _ _ h1 r
  rw [← hρ] at h2
  exact h2 ⟨(hsS (2 * n + 1 + 1)).le.trans hr.1, hr.2.trans (hEe (2 * n + 1 + 1))⟩

/-! ## The outer lengths -/

/-- The time of the jump which belongs to a bead: its end for type 1, its start for type 2. -/
def jt (N : Nest) : List ℕ → ℝ
  | [] => 0
  | k :: σ => if Even σ.length then N.start (k :: σ) + ((N (k :: σ)).map fun p => p.2.2).getD 0 else N.start (k :: σ)

/-- Beads with the same jump time have the same level. -/
lemma jt_level {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x) {j k : ℕ} {σ σ' : List ℕ} {p p' : ℝ × (ℝ × ℝ)}
    (hp : N (j :: σ) = some p) (hp' : N (k :: σ') = some p') (h : jt N (j :: σ) = jt N (k :: σ')) : ¬ σ.length < σ'.length := by
  intro hlt
  have a := hT j σ p.1 p.2.1 p.2.2 hp
  have b := hT k σ' p'.1 p'.2.1 p'.2.2 hp'
  have p1 := hF.pos _ _ hp
  have p2 := hF.pos _ _ hp'
  have m1 : 0 ≤ (outer (N.row (j :: σ))).toReal := ENNReal.toReal_nonneg
  have m2 : 0 ≤ (outer (N.row (k :: σ'))).toReal := ENNReal.toReal_nonneg
  -- one common point gives a contradiction
  have key : ∀ u, u ∈ seg N (j :: σ) p → u ∈ seg N (k :: σ') p' →
      N.base (j :: σ) - p.2.1 = N.base (k :: σ') - p'.2.1 → False := by
    intro u h1 h2 h3
    obtain ⟨τ, hτ⟩ := nested hF (by simp; omega) hp hp' h1 h2
    cases τ with
    | nil => have := congrArg List.length hτ; simp at this; omega
    | cons i τ =>
      rw [List.cons_append] at hτ
      obtain ⟨rfl, hτ'⟩ := List.cons.inj hτ
      obtain ⟨q, hq⟩ := parent hF hp'
      have h4 := child_base hF hp'
      rw [hτ'] at hq h4
      have h5 := desc_base hF τ hq
      rw [hτ'] at h3
      linarith
  simp only [jt, hp, hp', Option.map_some, Option.getD_some] at h
  dsimp only at a b
  split_ifs at a b h with e1 e2 e2
  · -- both of type 1: the same end
    rw [h] at a
    refine key (max (N.start (j :: σ)) (N.start (k :: σ'))) ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
      ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩ (by linarith [a.2.2, b.2.2])
  · rw [h] at a
    linarith [a.2.1, a.2.2, b.1, b.2.1]
  · rw [← h] at b
    linarith [b.2.1, b.2.2, a.1, a.2.1]
  · rw [h] at a
    refine key (N.start (k :: σ')) ⟨h.le, by linarith⟩ ⟨le_rfl, by linarith⟩ (by linarith [a.1, b.1])

/-- The jump of a bead is larger than its outer length. -/
lemma jt_jump {x : ℝ → ℝ} (hT : Traces N x) {k : ℕ} {σ : List ℕ} {p : ℝ × (ℝ × ℝ)} (hp : N (k :: σ) = some p) :
    p.2.1 ≤ |x (jt N (k :: σ)) - Function.leftLim x (jt N (k :: σ))| := by
  have a := hT k σ p.1 p.2.1 p.2.2 hp
  have m1 : 0 ≤ (outer (N.row (k :: σ))).toReal := ENNReal.toReal_nonneg
  simp only [jt, hp, Option.map_some, Option.getD_some]
  dsimp only at a
  split_ifs at a ⊢ with e1
  · rw [a.2.1, a.2.2, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · rw [a.1, a.2.1]; exact le_trans (by linarith) (le_abs_self _)

lemma jt_mem (hF : Fills N) {k : ℕ} {σ : List ℕ} {p p0 : ℝ × (ℝ × ℝ)} (h0 : N [] = some p0) (hp : N (k :: σ) = some p) :
    jt N (k :: σ) ∈ Icc 0 p0.2.2 := by
  have h1 : N ((k :: σ) ++ []) = some p := by simpa using hp
  have h := desc_start hF (k :: σ) h1 h0
  rw [List.append_nil] at h
  have h2 := (hF.pos _ _ hp).2
  have h3 : N.start [] = 0 := rfl
  rw [h3] at h
  simp only [jt, hp, Option.map_some, Option.getD_some]
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨h.1, by linarith⟩

lemma outer_small {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x) {ε : ℝ} {p0 : ℝ × (ℝ × ℝ)} (h0 : N [] = some p0)
    (hJ : {r : ℝ | r ∈ Icc 0 p0.2.2 ∧ ε ≤ |x r - Function.leftLim x r|}.Finite) :
    ∃ n : ℕ, ∀ σ : List ℕ, n ≤ σ.length → ∀ p, N σ = some p → p.2.1 < ε := by
  have h1 : ∀ r : ℝ, ∃ n : ℕ, ∀ k σ p, N (k :: σ) = some p → jt N (k :: σ) = r → σ.length ≤ n := by
    intro r
    by_cases h : ∃ k σ p, N (k :: σ) = some p ∧ jt N (k :: σ) = r
    · obtain ⟨k, σ, p, h1, h2⟩ := h
      exact ⟨σ.length, fun k' σ' p' h1' h2' => not_lt.1 (jt_level hF hT h1 h1' (h2.trans h2'.symm))⟩
    · push Not at h
      exact ⟨0, fun k σ p h1 h2 => absurd h2 (h k σ p h1)⟩
  choose f hf using h1
  refine ⟨hJ.toFinset.sup f + 2, fun σ hσ p hp => ?_⟩
  by_contra hcon
  cases σ with
  | nil => simp at hσ
  | cons k σ =>
    have h2 : jt N (k :: σ) ∈ hJ.toFinset := by
      simp only [Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨jt_mem hF h0 hp, (not_lt.1 hcon).trans (jt_jump hT hp)⟩
    have h3 : f (jt N (k :: σ)) ≤ hJ.toFinset.sup f := Finset.le_sup h2
    have h4 := hf _ k σ p hp rfl
    rw [List.length_cons] at hσ
    have h5 : σ.length ≤ hJ.toFinset.sup f := h4.trans h3
    exact absurd (hσ.trans (Nat.succ_le_succ h5)) (by simp)

/-! ## Paths on the half line -/

section Line
variable {x : ℝ≥0 → ℝ}

lemma onLine_right (hx : IsCadlag x) (u : ℝ) : ContinuousWithinAt (onLine x) (Ici u) u := by
  have h1 : ContinuousWithinAt x (Ici u.toNNReal) u.toNNReal := by
    have := hx.isRightContinuous u.toNNReal
    exact continuousWithinAt_Ioi_iff_Ici.1 this
  exact h1.comp continuous_real_toNNReal.continuousWithinAt fun v hv => Real.toNNReal_le_toNNReal hv

lemma onLine_left_pos (hx : IsCadlag x) {u : ℝ} (hu : 0 < u) :
    Tendsto (onLine x) (𝓝[<] u) (𝓝 (Function.leftLim x u.toNNReal)) := by
  refine (hx.tendsto_nhdsLT_leftLim u.toNNReal).comp (tendsto_nhdsWithin_iff.2
    ⟨(continuous_real_toNNReal.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (Real.toNNReal_lt_toNNReal_iff hu).2 hv

lemma onLine_left_npos {u : ℝ} (hu : u ≤ 0) : Tendsto (onLine x) (𝓝[<] u) (𝓝 (x 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [onLine, Real.toNNReal_of_nonpos ((le_of_lt hv).trans hu)]

lemma onLine_left (hx : IsCadlag x) (u : ℝ) : ∃ l, Tendsto (onLine x) (𝓝[<] u) (𝓝 l) := by
  rcases lt_or_ge 0 u with h | h
  · exact ⟨_, onLine_left_pos hx h⟩
  · exact ⟨_, onLine_left_npos h⟩

lemma onLine_leftLim (hx : IsCadlag x) (u : ℝ) : Function.leftLim (onLine x) u = Function.leftLim x u.toNNReal := by
  rcases lt_or_ge 0 u with h | h
  · exact leftLim_eq_of_tendsto (onLine_left_pos hx h)
  · rw [leftLim_eq_of_tendsto (onLine_left_npos (x := x) h), Real.toNNReal_of_nonpos h, P143.leftLim_zero]

lemma onLine_jumps (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    {r : ℝ | r ∈ Icc 0 T ∧ ε ≤ |onLine x r - Function.leftLim (onLine x) r|}.Finite := by
  refine ((MoT.Pf.S27_F1.finite_jumps hx (half_pos hε) T.toNNReal).image NNReal.toReal).subset ?_
  rintro r ⟨h1, h2⟩
  refine ⟨r.toNNReal, ⟨Real.toNNReal_le_toNNReal h1.2, ?_⟩, Real.coe_toNNReal r h1.1⟩
  rw [onLine_leftLim hx] at h2
  exact lt_of_lt_of_le (by linarith) h2

end Line

/-- **The deterministic part**: without linked times before `T` the beads shrink. -/
theorem shrinks_of_noLink {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {a T : ℝ} (h0 : N [] = some (0, (a, T))) (hF : Fills N)
    (hT : Traces N (onLine x)) (hA : Above N (onLine x)) (hL : ∀ s t : ℝ≥0, (t : ℝ) < T → ¬ P143.LinkAt x s t) : Shrinks N := by
  intro ε hε
  have h1 : ∃ n : ℕ, ∀ σ : List ℕ, n ≤ σ.length → ∀ p, N σ = some p → p.2.2 < ε := by
    by_contra hcon
    push Not at hcon
    have hD : Deep N ε [] := fun n => by
      obtain ⟨σ, h1, p, h2, h3⟩ := hcon n
      exact ⟨σ, h1, p, by simpa using h2, h3⟩
    obtain ⟨s, e, hs, hse, he, h2, h3⟩ := branch_link h0 hF hT hA (onLine_right hx) (onLine_left hx) hε hD
    have he0 : 0 < e := hs.trans hse
    refine hL s.toNNReal e.toNNReal (by rwa [Real.coe_toNNReal _ he0.le])
      ⟨(Real.toNNReal_lt_toNNReal_iff he0).2 hse, x e.toNNReal, Or.inr ?_, Or.inl rfl, fun r hr => ?_⟩
    · exact tendsto_nhds_unique (onLine_left_pos hx hs) h2
    · have := h3 r ⟨(Real.toNNReal_le_iff_le_coe.1 hr.1.le), (Real.lt_toNNReal_iff_coe_lt.1 hr.2)⟩
      simpa [onLine] using this
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := outer_small hF hT h0 (onLine_jumps hx hε T)
  exact ⟨max n m, fun σ hσ p hp => ⟨hm σ ((le_max_right _ _).trans hσ) p hp, hn σ ((le_max_left _ _).trans hσ) p hp⟩⟩

end CriticalFK.P457
