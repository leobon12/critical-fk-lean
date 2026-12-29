import CriticalFK.P366Walk

/-! P365: finite walks which follow a reference path up to a fixed spatial error,
with chronological blocks. The walk may stop inside a block. -/
noncomputable section
open Set Metric IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P365
open CriticalFK.S17

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W}
  {ω : Ω} {j : ℕ}

/-- `w` follows `γ` on `[0,T]` up to `δ`: vertex `a` stands for the times in
`[s a, s (a+1)]`, and edge `a` is near `γ (s (a+1))`. -/
def Shadow (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (γ : C(unitInterval, O)) (δ : ℝ)
    (T : unitInterval) (w : W j) : Prop :=
  ∃ s : ℕ → unitInterval, Monotone s ∧ s 0 = 0 ∧ (∀ a, E.edges ω j w < a → s a = T) ∧
    (∀ a ≤ E.edges ω j w, ∀ t ∈ Icc (s a) (s (a + 1)), dist (E.vertex ω j w a) (γ t) ≤ δ) ∧
    ∀ a < E.edges ω j w, ∀ x ∈ range (E.draw ω j (E.part j w a (a + 1))),
      dist x (γ (s (a + 1))) ≤ δ

variable {γ : C(unitInterval, O)} {δ : ℝ}

theorem vertex_mem (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w) {a : ℕ}
    (ha : a ≤ E.edges ω j w) : E.vertex ω j w a ∈ range (E.draw ω j w) := by
  obtain ⟨-, -, h0, -, hs⟩ := (hE.1 ω j w hw).2.2.1 a a le_rfl ha
  exact hs ⟨0, h0⟩

theorem Shadow.start {w : W j} (hw : E.edges ω j w = 0) {T : unitInterval}
    (h : ∀ t ≤ T, dist (E.vertex ω j w 0) (γ t) ≤ δ) : Shadow E ω j γ δ T w := by
  refine ⟨fun a => if a = 0 then 0 else T, ?_, by simp, fun a ha => by simp; omega, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  · intro a ha t ht
    obtain rfl : a = 0 := by omega
    exact h t (by simpa using ht.2)
  · intro a ha; omega

theorem Shadow.extend (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w)
    {T T' : unitInterval} (hT : T ≤ T') (h : Shadow E ω j γ δ T w)
    (hn : ∀ t ∈ Icc T T', dist (E.draw ω j w 1) (γ t) ≤ δ) : Shadow E ω j γ δ T' w := by
  obtain ⟨s, sm, s0, sT, sv, se⟩ := h
  set n := E.edges ω j w with hndef
  refine ⟨fun a => if a ≤ n then s a else T', ?_, by simp [s0],
    fun a ha => ite_eq_right (not_le.2 ha), ?_, ?_⟩
  · intro a b hab
    by_cases hb : b ≤ n
    · have ha : a ≤ n := hab.trans hb
      simpa [ha, hb] using sm hab
    · by_cases ha : a ≤ n
      · simp only [ha, hb, ite_true, ite_false]
        exact ((sm (by omega : a ≤ n + 1)).trans (sT _ (by omega)).le).trans hT
      · simp [ha, hb]
  · intro a ha t ht
    have ha' : a ≤ n := ha
    rcases Nat.lt_or_eq_of_le ha' with h1 | h1
    · have h2 : a + 1 ≤ n := h1
      simp only [ha', h2, ite_true] at ht
      exact sv a ha t ht
    · have h3 : ¬ a + 1 ≤ n := by omega
      simp only [ha', h3, ite_true, ite_false] at ht
      rcases le_total t T with h4 | h4
      · exact sv _ ha t ⟨ht.1, by rw [sT _ (by omega)]; exact h4⟩
      · rw [h1, hndef, (hE.1 ω j w hw).2.1]
        exact hn t ⟨h4, ht.2⟩
  · intro a ha x hx
    have h2 : a + 1 ≤ n := ha
    simpa [h2] using se a ha x hx

/-- Appending a walk which stays near the present point of the path. -/
theorem Shadow.append (hS : Splicing E) {w v : W j} (hw : E.available ω j w)
    (hv : E.available ω j v) (hwv : E.draw ω j w 1 = E.draw ω j v 0) {T : unitInterval}
    (h : Shadow E ω j γ δ T w) (hn : ∀ x ∈ range (E.draw ω j v), dist x (γ T) ≤ δ) :
    ∃ u : W j, E.available ω j u ∧ E.edges ω j u = E.edges ω j w + E.edges ω j v ∧
      E.draw ω j u 1 = E.draw ω j v 1 ∧ Shadow E ω j γ δ T u := by
  obtain ⟨hE, hcat, -, -⟩ := hS
  obtain ⟨u, hu, hue, huw, huv, hew, hev⟩ := hcat ω j w v hw hv hwv
  obtain ⟨s, sm, s0, sT, sv, se⟩ := h
  refine ⟨u, hu, hue, ?_, s, sm, s0, fun a ha => sT a (by omega), ?_, ?_⟩
  · rw [← (hE.1 ω j u hu).2.1, ← (hE.1 ω j v hv).2.1, hue, huv _ le_rfl]
  · intro a ha t ht
    by_cases h1 : a ≤ E.edges ω j w
    · rw [huw a h1]; exact sv a h1 t ht
    · obtain ⟨b, rfl⟩ : ∃ b, a = E.edges ω j w + b := ⟨a - E.edges ω j w, by omega⟩
      rw [sT _ (by omega), sT _ (by omega), Icc_self] at ht
      rw [huv b (by omega), mem_singleton_iff.1 ht]
      exact hn _ (vertex_mem hE hv (by omega))
  · intro a ha x hx
    by_cases h1 : a < E.edges ω j w
    · exact se a h1 x (hew a h1 ▸ hx)
    · obtain ⟨b, rfl⟩ : ∃ b, a = E.edges ω j w + b := ⟨a - E.edges ω j w, by omega⟩
      have hb : b < E.edges ω j v := by omega
      rw [sT _ (by omega)]
      rw [hev b hb] at hx
      exact hn _ (((hE.1 ω j v hv).2.2.1 b (b + 1) (by omega) hb).2.2.2.2 hx)

/-- Going round a closed walk from one vertex to another, at most once. -/
theorem Shadow.round (hS : Splicing E) {w c : W j} (hw : E.available ω j w)
    (hc : E.available ω j c) (hcl : E.draw ω j c 0 = E.draw ω j c 1) {a b : ℕ}
    (ha : a ≤ E.edges ω j c) (hb : b ≤ E.edges ω j c)
    (hwa : E.draw ω j w 1 = E.vertex ω j c a) {T : unitInterval}
    (h : Shadow E ω j γ δ T w) (hn : ∀ x ∈ range (E.draw ω j c), dist x (γ T) ≤ δ) :
    ∃ u : W j, E.available ω j u ∧ E.edges ω j u ≤ E.edges ω j w + E.edges ω j c ∧
      E.draw ω j u 1 = E.vertex ω j c b ∧ Shadow E ω j γ δ T u := by
  have hL := hS.1.1 ω j c hc
  rcases le_total a b with hab | hab
  · obtain ⟨p1, p2, p3, p4, p5⟩ := hL.2.2.1 a b hab hb
    obtain ⟨u, u1, u2, u3, u4⟩ := h.append hS hw p1 (hwa.trans p3.symm)
      fun x hx => hn x (p5 hx)
    exact ⟨u, u1, by omega, u3.trans p4, u4⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := hL.2.2.1 a _ ha le_rfl
    obtain ⟨q1, q2, q3, q4, q5⟩ := hL.2.2.1 0 b (Nat.zero_le _) hb
    obtain ⟨u, u1, u2, u3, u4⟩ := h.append hS hw p1 (hwa.trans p3.symm)
      fun x hx => hn x (p5 hx)
    obtain ⟨u', v1, v2, v3, v4⟩ := u4.append hS u1 q1
      (by rw [u3, p4, q3, hL.1, hL.2.1, hcl]) fun x hx => hn x (q5 hx)
    exact ⟨u', v1, by omega, v3.trans q4, v4⟩

/-- A shadow on all of `[0,1]` obeys every instruction with clearance `δ`. -/
theorem Shadow.follows (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w)
    (h : Shadow E ω j γ δ 1 w) {p : PortInstruction O} {ρ : ℝ} (hδ : δ ≤ ρ)
    (hp : Follows ⟨p.segments, (fun i => {x | closedBall x ρ ⊆ p.port i}),
      (fun i => {x | closedBall x ρ ⊆ p.tube i})⟩ γ) : Follows p (E.draw ω j w) := by
  classical
  obtain ⟨t, tm, t0, t1, tp, tt⟩ := hp
  obtain ⟨s, sm, s0, sT, sv, se⟩ := h
  have hL := hE.1 ω j w hw
  have tp' : ∀ i x, dist x (γ (t i)) ≤ δ → x ∈ p.port i := fun i x hx =>
    tp i (mem_closedBall.2 (hx.trans hδ))
  have tt' : ∀ i : Fin p.segments, ∀ u ∈ Icc (t i.castSucc) (t i.succ), ∀ x,
      dist x (γ u) ≤ δ → x ∈ p.tube i := fun i u hu x hx =>
    tt i u hu (mem_closedBall.2 (hx.trans hδ))
  set n := E.edges ω j w with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hc := (hE.2 ω j w hw).1 h0
    have hv : ∀ u v, dist (E.draw ω j w u) (γ v) ≤ δ := by
      intro u v
      rw [hc u, ← hL.1]
      exact sv 0 (by omega) v ⟨by rw [s0]; exact unitInterval.nonneg',
        by rw [sT _ (by omega)]; exact unitInterval.le_one'⟩
    exact ⟨t, tm, t0, t1, fun i => tp' i _ (hv _ _), fun i u hu => tt' i u hu _ (hv _ _)⟩
  obtain ⟨θ, θm, θ0, θ1, θv, θr⟩ := (hE.2 ω j w hw).2 hpos
  have hex : ∀ i, ∃ a, t i ≤ s (a + 1) := fun i =>
    ⟨n, by rw [sT _ (by omega)]; exact unitInterval.le_one'⟩
  -- the vertex index of each mark; the last mark gets the last vertex
  let q : Fin (p.segments + 1) → ℕ := fun i => if i = Fin.last _ then n else Nat.find (hex i)
  have hfn : ∀ i, Nat.find (hex i) ≤ n := fun i =>
    Nat.find_min' _ (by rw [sT _ (by omega)]; exact unitInterval.le_one')
  have hqn : ∀ i, q i ≤ n := by
    intro i; by_cases h : i = Fin.last _
    · simp [q, h]
    · simpa [q, h] using hfn i
  have hq1 : ∀ i, t i ≤ s (q i + 1) := by
    intro i; by_cases h : i = Fin.last _
    · simp only [q, h, ite_true]; rw [sT _ (by omega)]; exact unitInterval.le_one'
    · simp only [q, h, ite_false]; exact Nat.find_spec (hex i)
  have hq2 : ∀ i, ∀ a < q i, s (a + 1) ≤ t i := by
    intro i a ha; by_cases h : i = Fin.last _
    · rw [h, t1]; exact unitInterval.le_one'
    · simp only [q, h, ite_false] at ha
      exact (not_le.1 (Nat.find_min (hex i) ha)).le
  have hq3 : ∀ i, s (q i) ≤ t i := by
    intro i
    rcases Nat.eq_zero_or_pos (q i) with h | h
    · rw [h, s0]; exact unitInterval.nonneg'
    · have := hq2 i (q i - 1) (by omega)
      rwa [Nat.sub_add_cancel h] at this
  have hqm : Monotone q := by
    intro i k hik
    by_cases hk : k = Fin.last _
    · rw [show q k = n by simp [q, hk]]; exact hqn i
    · have hi : i ≠ Fin.last _ := by
        rintro rfl; exact hk (le_antisymm (Fin.le_last _) hik)
      simp only [q, hk, hi, ite_false]
      exact Nat.find_min' _ ((tm hik).trans (Nat.find_spec (hex k)))
  have hnear : ∀ i, dist (E.vertex ω j w (q i)) (γ (t i)) ≤ δ := fun i =>
    sv _ (hqn i) _ ⟨hq3 i, hq1 i⟩
  have hseg : (0 : Fin (p.segments + 1)) ≠ Fin.last _ := by
    intro h; rw [h, t1] at t0; exact one_ne_zero t0
  have hq0 : q 0 = 0 := by
    simp only [q, hseg, ite_false]
    exact (Nat.find_eq_zero _).2 (by rw [t0]; exact unitInterval.nonneg')
  refine ⟨fun i => θ ⟨q i, by have := hqn i; omega⟩, fun i k hik =>
    θm (Fin.mk_le_mk.2 (hqm hik)), ?_, ?_, ?_, ?_⟩
  · simp only [hq0]; exact θ0
  · have : q (Fin.last _) = n := by simp [q]
    simp only [this]; exact θ1
  · intro i
    rw [← θv]; exact tp' i _ (hnear i)
  · intro i u hu
    have hti : t i.castSucc ≤ t i.succ := tm (Fin.castSucc_lt_succ).le
    have hqi : q i.castSucc ≤ q i.succ := hqm (Fin.castSucc_lt_succ).le
    rcases Nat.lt_or_eq_of_le hqi with hlt | heq
    · have hmem : E.draw ω j w u ∈ range (E.draw ω j (E.part j w (q i.castSucc) (q i.succ))) := by
        have := θr ⟨q i.castSucc, by have := hqn i.castSucc; omega⟩
          ⟨q i.succ, by have := hqn i.succ; omega⟩ hqi
        rw [this]; exact ⟨u, hu, rfl⟩
      obtain ⟨c, c1, c2, c3⟩ := P366.part_point hE hw hlt (hqn _) hmem
      refine tt' i (s (c + 1)) ⟨(hq1 _).trans (sm (by omega)), hq2 _ c c2⟩ _ ?_
      exact se c (by have := hqn i.succ; omega) _ c3
    · have hu' : u = θ ⟨q i.castSucc, by have := hqn i.castSucc; omega⟩ := by
        refine le_antisymm (hu.2.trans (le_of_eq ?_)) hu.1
        simp only [heq]
      rw [hu', ← θv]
      exact tt' i _ ⟨le_rfl, hti⟩ _ (hnear _)

end CriticalFK.P365
