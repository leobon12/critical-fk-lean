import CriticalFK.P290Kinds

/-! P290, 30: extraction of one good sample from events which are not rare; existence of the common space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per lim2)
open MoT.S13V (PieceOn sumOf)

/-- The kinds of exceptional events. -/
abbrev Kind : Type := Side ⊕ Side ⊕ (Side × Side × ℕ) ⊕ (Side × ℕ)

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve} {M : ∀ n, NSet (θ n)} {M₂ : NSet 2}

/-- The admissible exceptional events of each kind. -/
def KE (θ : ℕ → ℝ) (X : ℕ → Ω → Curve) (M : ∀ n, NSet (θ n)) (M₂ : NSet 2) (B : ℕ → Set (Smp Ω)) : Kind → (ℕ → Set (Smp Ω)) → Prop
  | .inl s, V => V = fun n => Ev θ X s (fun n => (M n).Nᶜ) n ∩ B n
  | .inr (.inl s), V => ∃ R : ℝ≥0∞, R < ⊤ ∧ V = fun n => {x | ¬ sumOf (wtB (M n)) (Cut.side (θ n) s (smp (θ n) (X n) x)) ≤ R} ∩ B n
  | .inr (.inr (.inl (s, t, j))), V => ∃ η : ℝ, 0 < η ∧ V = fun n => Ev θ X s (fun n => smallA (M n) t (1 / ((j : ℝ) + 1)) η) n ∩ B n
  | .inr (.inr (.inr (s, j))), V => ∃ (κ : Code → ℝ) (J : ℕ → ℕ), Tendsto J atTop atTop ∧ (∀ y, 0 ≤ κ y) ∧
      (∀ y : ℕ → Code, Tendsto (fun n => κ (y n)) atTop (𝓝 0) →
        ∃ h ∈ M₂.N, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 (code (state 2 h)))) ∧
      V = fun n => Ev θ X s (fun n => codeA (M n) κ (1 / ((j : ℝ) + 1)) (J n)) n ∩ B n

theorem Fam.kinds (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) (i : Kind)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤) : ∃ V, KE θ X M M₂ (An θ X α β w) i V ∧ ∀ᶠ n in atTop, Qm α β P (V n) ≤ ε := by
  rcases i with s | s | ⟨s, t, j⟩ | ⟨s, j⟩
  · exact ⟨_, rfl, F.k_bad I hα hαβ hw hw' s hε hε'⟩
  · obtain ⟨R, hR, h⟩ := F.k_sum I hα hαβ hw hw' s hε hε'
    exact ⟨_, ⟨R, hR, rfl⟩, h⟩
  · obtain ⟨η, hη, h⟩ := F.k_small I hα hαβ hw hw' s t (c := 1 / ((j : ℝ) + 1)) (by positivity) hε hε'
    exact ⟨_, ⟨η, hη, rfl⟩, h⟩
  · obtain ⟨κ, J, hJ, k1, k2, h⟩ := F.k_code I hα hαβ hw hw' s (c := 1 / ((j : ℝ) + 1)) (by positivity) hε hε'
    exact ⟨_, ⟨κ, J, hJ, k1, k2, rfl⟩, h⟩

/-- The almost sure facts of one sample. -/
structure Sure (θ : ℕ → ℝ) (X : ℕ → Ω → Curve) (Y : Ω → Curve) (α β : ℝ) (x : Smp Ω) : Prop where
  len : x.1.1 ∈ Icc α β
  disks : Tr θ (fun n => beadShape (θ n) 2 x.1.2) (beadShape 2 2 x.1.2)
  curves : ∀ q : ℚ × ℚ, 0 < q.2 → ∃ s F, MarkedAt (Y x.2) ⟨q.1, q.2⟩ s F ∧
      ∃ G : ℕ → SphereMap, (∀ᶠ n in atTop, MarkedAt (X n x.2) ⟨q.1, q.2⟩ s (G n)) ∧
        TendstoLocallyUniformlyOn (fun n => localCoord (G n)) (localCoord F) atTop H
  out : ∀ n, Outer (θ n) (smp (θ n) (X n) x)
  two : Good (Y x.2) ∧ volume (Y x.2).realTrace = 0 ∧ lenM 2 (smp 2 Y x).1 (Y x.2).realTrace = 0

theorem Fam.sure (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) : ∀ᵐ x ∂Qm α β P, Sure θ X Y α β x := by
  have := F.prob
  have a1 : ∀ᵐ x ∂Qm α β P, x.1.1 ∈ Icc α β ∧ Tr θ (fun n => beadShape (θ n) 2 x.1.2) (beadShape 2 2 x.1.2) := by
    have h : ∀ᵐ q ∂(volume.restrict (Icc α β)).prod noise, q.1 ∈ Icc α β ∧ Tr θ (fun n => beadShape (θ n) 2 q.2) (beadShape 2 2 q.2) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and (Measure.quasiMeasurePreserving_snd.ae F.disks)
    exact Measure.quasiMeasurePreserving_fst.ae h
  have a2 := (Measure.quasiMeasurePreserving_snd (μ := (volume.restrict (Icc α β)).prod noise) (ν := P)).ae F.curves
  have a3 : ∀ᵐ x ∂Qm α β P, ∀ n, Outer (θ n) (smp (θ n) (X n) x) := ae_all_iff.2 fun n =>
    smp_ae I.hL (below_near (F.below n)) hα (F.lawX n) ((I.hm _ (F.below n)).mono fun p hp => outer_of hp)
  have a4 := smp_ae (P := P) I.hL P285.near_two hα (β := β) F.lawY ae_two
  filter_upwards [a1, a2, a3, a4] with x b1 b2 b3 b4 using ⟨b1.1, b1.2, b2, b3, b4⟩

/-- **Extraction of a good sample.** -/
theorem Fam.extract (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤)
    {Bad : ℕ → Set (Smp Ω)} (hB : ∀ n, NullMeasurableSet (Bad n) (Qm α β P)) {Z : Set (Smp Ω)} (hZ : Qm α β P Z = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤)
    (h1 : ∃ᶠ n in atTop, δ ≤ Qm α β P (Bad n)) :
    ∃ x ∉ Z, Sure θ X Y α β x ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ m, x ∈ Bad (ψ m)) ∧ ((∀ᶠ m in atTop, x ∈ An θ X α β w (ψ m)) →
      ∃ N, Smpl (fun m => θ (ψ (m + N))) (fun m => M (ψ (m + N))) M₂ (fun m => smp (θ (ψ (m + N))) (X (ψ (m + N))) x) (smp 2 Y x)) := by
  have := F.prob
  obtain ⟨x, hx, ψ, hψ, hbad, hV⟩ := exists_freq (E := KE θ X M M₂ (An θ X α β w)) (measure_union_null hZ (F.sure I (β := β) hα)) hB hδ hδ' h1
    (F.kinds I hα hαβ hw hw')
  have hS : Sure θ X Y α β x := by_contra fun h => hx (Or.inr h)
  refine ⟨x, fun h => hx (Or.inl h), hS, ψ, hψ, hbad, fun hA => ?_⟩
  -- the pieces are good beads
  have e0 : ∀ᶠ m in atTop, ∀ s q, PieceOn (X (ψ m) x.2) s q → fd (θ (ψ m)) (smp (θ (ψ m)) (X (ψ m)) x).1 q ∈ (M (ψ m)).N := by
    have : ∀ s, ∀ᶠ m in atTop, ∀ q, PieceOn (X (ψ m) x.2) s q → fd (θ (ψ m)) (smp (θ (ψ m)) (X (ψ m)) x).1 q ∈ (M (ψ m)).N := fun s => by
      obtain ⟨V, rfl, h⟩ := hV (.inl s)
      filter_upwards [h, hA] with m a b q hq
      by_contra hn
      exact a ⟨⟨(hS.out _).good, q, hq, hn⟩, b⟩
    filter_upwards [this .left, this .right] with m a b s
    cases s
    exacts [a, b]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e0.and hA)
  have hsh : Tendsto (fun m => ψ (m + N)) atTop atTop := hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hl : 0 < x.1.1 := hα.trans_le hS.len.1
  have ev : ∀ {p : ℕ → Prop}, (∀ᶠ m in atTop, p m) → ∀ᶠ m in atTop, p (m + N) := fun h => (tendsto_add_atTop_nat N).eventually h
  have hj : ∀ {c : ℝ}, 0 < c → ∃ j : ℕ, 1 / ((j : ℝ) + 1) ≤ c := fun hc => by
    obtain ⟨j, h⟩ := exists_nat_one_div_lt hc; exact ⟨j, h.le⟩
  refine ⟨N, ?_⟩
  exact
    { lim := F.lim.comp hsh
      tr := (hS.disks.setLen F.lim hl).sub hsh
      out := fun m => hS.out _
      good₀ := hS.two.1
      null₀ := hS.two.2.1
      contact₀ := hS.two.2.2
      curve := fun q hq => by
        obtain ⟨s, F', h2, G, h3, h4⟩ := hS.curves q hq
        refine ⟨s, F', h2, fun m => G (ψ (m + N)), hsh.eventually h3, fun u hu y hy => ?_⟩
        obtain ⟨t, ht, h5⟩ := h4 u hu y hy
        exact ⟨t, ht, hsh.eventually h5⟩
      inN := fun m s q hq => (hN (m + N) (Nat.le_add_left _ _)).1 s q hq
      nice := F.nice
      bdd := fun s => by
        obtain ⟨V, ⟨R, hR, rfl⟩, h⟩ := hV (.inr (.inl s))
        refine ⟨R, hR, ev (p := fun m => sumOf (wtB (M (ψ m))) (Cut.side (θ (ψ m)) s (smp (θ (ψ m)) (X (ψ m)) x)) ≤ R) ?_⟩
        filter_upwards [h, hA] with m a b
        by_contra hn
        exact a ⟨hn, b⟩
      small := fun s t c hc => by
        obtain ⟨j, hj⟩ := hj hc
        obtain ⟨V, ⟨η, hη, rfl⟩, h⟩ := hV (.inr (.inr (.inl (s, t, j))))
        refine ⟨η, hη, ?_⟩
        filter_upwards [ev h] with m a q hq hc'
        by_contra hn
        exact a ⟨⟨(hS.out _).good, q, hq, (hN (m + N) (Nat.le_add_left _ _)).1 s q hq, hj.trans hc', not_lt.1 hn⟩, (hN (m + N) (Nat.le_add_left _ _)).2⟩
      code := fun s c hc ns q hns hq => by
        obtain ⟨j, hj⟩ := hj hc
        obtain ⟨V, ⟨κ, J, hJ, k1, k2, rfl⟩, h⟩ := hV (.inr (.inr (.inr (s, j))))
        have hi : Tendsto (fun m => ψ (ns m + N)) atTop atTop := hsh.comp hns
        have h2 : ∀ᶠ m in atTop, κ (code (state (θ (ψ (ns m + N))) (fd (θ (ψ (ns m + N))) (smp (θ (ψ (ns m + N))) (X (ψ (ns m + N))) x).1 (q m)))) ≤
            1 / ((J (ψ (ns m + N)) : ℝ) + 1) := by
          filter_upwards [hns.eventually (ev h)] with m a
          by_contra hn
          have hin := (hN (ns m + N) (Nat.le_add_left _ _)).1 s _ (hq m).1
          refine a ⟨⟨(hS.out _).good, q m, (hq m).1, hin, hj.trans (hq m).2, ?_⟩, (hN (ns m + N) (Nat.le_add_left _ _)).2⟩
          rw [← P285.state_eq_st ((M _).reg _ hin).2]
          exact (not_le.1 hn).le
        obtain ⟨h, hh, φ, hφ, h3⟩ := k2 _ (squeeze_zero' (Eventually.of_forall fun m => k1 _) h2 (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hJ.comp hi)))
        exact ⟨h, hh, φ, hφ, h3⟩ }
end

/-- **The common space** along a subsequence. -/
theorem exists_fam (hL : Q3_lengths) {γ : ℕ → ℝ} (hγ : ∀ n, NearBelow (γ n)) (lim : Tendsto γ atTop (𝓝 2)) (hc : Q5_curves) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → Curve) (Y : Ω → Curve)
      (M : ∀ n, NSet (γ (ms n))) (M₂ : NSet 2), Fam P (fun n => γ (ms n)) X Y M M₂ := by
  obtain ⟨ms, hms, h1⟩ := shape_conv hγ lim
  obtain ⟨Ω, m, P, X, Y, h2, h3, h4, h5⟩ := hc (fun n => γ (ms n)) (fun n => hγ _) (lim.comp hms.tendsto_atTop)
  choose M hM hM' using fun n => exists_NSet hL (below_near (hγ (ms n))) (p := fun _ => True) (fun _ _ _ => Iff.rfl) (ae_of_all _ fun _ => trivial)
  obtain ⟨G, hG, hG'⟩ := P291.exists_inv (beadWeight 2)
  obtain ⟨M₂, h6, h7⟩ := exists_NSet hL P285.near_two (p := fun h => h ∈ G) (fun a ha h => hG.dil a ha h) hG'
  exact ⟨ms, hms, Ω, m, P, X, Y, M, M₂, h2, fun n => hγ _, lim.comp hms.tendsto_atTop, h3, h4, h1, h5, hM', h7, fun h hh => hG.nice h (h6 h hh)⟩

end CriticalFK.P290
