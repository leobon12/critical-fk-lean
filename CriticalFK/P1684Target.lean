import CriticalFK.P1338Kid
import CriticalFK.P1338Old

/-! P1684: the target of a caller is not at the end of a run of common labels: its slot is common only if many slots beside it are common. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1684
open I01 S08 P799 P965 P1645 P1647 P872 P1680 P1338 P1644 P1153 P1374
open P1514 (Named)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem far_of {x y : ℕ → ℤ} (h : Sharp fun j => x j - y j) (h0 : ¬ Fixed fun j => x j - y j) :
    (∀ N : ℤ, ∀ᶠ j in atTop, y j + N ≤ x j) ∨ ∀ N : ℤ, ∀ᶠ j in atTop, x j + N ≤ y j := by
  rcases h with h | h | h
  · exact (h0 h).elim
  · exact .inl fun N => (h.eventually_ge_atTop N).mono fun j hj => by omega
  · exact .inr fun N => (h.eventually_le_atBot (-N)).mono fun j hj => by omega

/-- Runs whose ends are infinitely far from a place `T`: none contains it, or one contains a large interval around it. -/
theorem around {ι : Type} (L : List ι) (a b : ι → ℕ → ℤ) (T : ℕ → ℤ)
    (h : ∀ i ∈ L, ((∀ N : ℤ, ∀ᶠ j in atTop, a i j + N ≤ T j) ∨ ∀ N : ℤ, ∀ᶠ j in atTop, T j + N ≤ a i j) ∧
      ((∀ N : ℤ, ∀ᶠ j in atTop, b i j + N ≤ T j) ∨ ∀ N : ℤ, ∀ᶠ j in atTop, T j + N ≤ b i j)) :
    (∀ᶠ j in atTop, ∀ i ∈ L, ¬ (a i j ≤ T j ∧ T j < b i j)) ∨ ∃ i ∈ L, ∀ N : ℤ, ∀ᶠ j in atTop, a i j + N ≤ T j ∧ T j + N ≤ b i j := by
  induction L with
  | nil => exact .inl (.of_forall fun j i hi => by simp at hi)
  | cons i L ih =>
    rcases ih fun k hk => h k (List.mem_cons_of_mem _ hk) with h1 | ⟨k, hk, h1⟩
    swap
    · exact .inr ⟨k, List.mem_cons_of_mem _ hk, h1⟩
    obtain ⟨h2, h3⟩ := h i List.mem_cons_self
    have out : (∀ᶠ j in atTop, ¬ (a i j ≤ T j ∧ T j < b i j)) → ∀ᶠ j in atTop, ∀ k ∈ i :: L, ¬ (a k j ≤ T j ∧ T j < b k j) := fun h => by
      filter_upwards [h, h1] with j k1 k2 k hk
      rcases List.mem_cons.1 hk with rfl | hk
      exacts [k1, k2 k hk]
    rcases h2 with h2 | h2
    · rcases h3 with h3 | h3
      · exact .inl (out ((h3 0).mono fun j hj => by omega))
      · exact .inr ⟨i, List.mem_cons_self, fun N => (h2 N).and (h3 N)⟩
    · exact .inl (out ((h2 1).mono fun j hj => by omega))

/-- Place of the target on the unrolled rim. -/
def tplace (x : PalmSample) (n : S12.Address) : ℤ := sourceAt x n + sideLen x n 0 .left + 1

/-- The target is not common, or many slots before it are. -/
def TRim (p : PrimaryData Ω) (ω : Ω) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop :=
  (∀ᶠ j in atTop, ∀ d, ¬ OnRim p ω S n j (tplace (p.finite j ω) n % rimLen (p.finite j ω) n) d) ∨
    ∀ N : ℕ, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < N → ∃ d, OnRim p ω S n j ((tplace (p.finite j ω) n - 1 - k) % rimLen (p.finite j ω) n) d

theorem tplace_kk : KK p ω h m n fun j => tplace (p.finite j ω) n := by
  have kS : KK p ω h m n fun j => sourceAt (p.finite j ω) n := .source n
  have kL : KK p ω h m n fun j => sideLen (p.finite j ω) n 0 .left := .side n .left
  exact (kS.add kL).addc 1

variable (G : P1338.Good p ω h m)
include G

theorem fresh_target (A : FatF p ω h m S n) : TRim p ω S n := by
  have hn := A.ok.here
  obtain ⟨U, hU, -, L, hL, hr⟩ := A.run
  have kT := tplace_kk (p := p) (ω := ω) (m := m) (h := h) (n := n)
  have fN := Flat.rim G hn
  have kN : KK p ω h m n fun j => rimLen (p.finite j ω) n := seen_rim G.env.set hn
  have fL : Flat p ω h m n fun j => sideLen (p.finite j ω) n 0 .left := .start .left
  have off : ∀ x ∈ U, ∀ i : ℤ, (∀ N : ℤ, ∀ᶠ j in atTop, (x j - i * rimLen (p.finite j ω) n) + N ≤ tplace (p.finite j ω) n) ∨
      ∀ N : ℤ, ∀ᶠ j in atTop, tplace (p.finite j ω) n + N ≤ x j - i * rimLen (p.finite j ω) n := by
    intro x hx i
    have kx : KK p ω h m n fun j => x j - i * rimLen (p.finite j ω) n := (hU x hx).1.sub (kN.zsmul i)
    refine far_of (G.sharp (n := n) (.sub kT kx)) fun ⟨d, hd⟩ => ?_
    have key : ∀ e : ℤ, Sp (fun j => tplace (p.finite j ω) n) fun j => (x j - i * rimLen (p.finite j ω) n) + e := fun e =>
      G.free hn A.fresh (f := 1) one_ne_zero kT (kx.addc e) (((fL.add G (.const 1)).sub G ((hU x hx).2.sub G (fN.zsmul G i))).sub G (.const e))
        (.of_forall fun j => by simp only [tplace]; ring)
    rcases (key (d + 1)).cases with k | k | k
    · obtain ⟨j, a, b⟩ := (hd.and k).exists; dsimp only at a b; omega
    · obtain ⟨j, a, b⟩ := (hd.and (k 0)).exists; dsimp only at a b; omega
    · obtain ⟨j, a, b⟩ := (hd.and (k 2)).exists; dsimp only at a b; omega
  have H := around (ι := (Sq × Sq) × ℤ) (L ×ˢ [(-2 : ℤ), -1, 0, 1, 2]) (fun q j => q.1.1 j - q.2 * rimLen (p.finite j ω) n)
    (fun q j => q.1.2 j - q.2 * rimLen (p.finite j ω) n) (fun j => tplace (p.finite j ω) n) fun q hq => by
      have hq := (List.mem_product.1 hq).1
      exact ⟨off _ (hL _ hq).1 _, off _ (hL _ hq).2 _⟩
  have hs := start_places G A.ok .left
  rcases H with H | ⟨⟨a, i⟩, ha, H⟩
  · left
    filter_upwards [H, hr, hs] with j h1 ⟨h2, h3⟩ ⟨⟨o1, o2, o3⟩, _⟩ d hd
    obtain ⟨a, ha, i, h4, h5⟩ := (h3 _).1 ⟨d, hd⟩
    obtain ⟨b1, b2⟩ := h2 a ha
    have q : 0 ≤ tplace (p.finite j ω) n ∧ tplace (p.finite j ω) n < 2 * rimLen (p.finite j ω) n := by
      simp only [tplace]; omega
    have i1 : -3 < i := by
      by_contra hne
      have : i * rimLen (p.finite j ω) n ≤ (-3) * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have i2 : i < 3 := by
      by_contra hne
      have : 3 * rimLen (p.finite j ω) n ≤ i * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    refine h1 (a, i) (List.mem_product.2 ⟨ha, ?_⟩) ⟨by dsimp only; omega, by dsimp only; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · right
    intro N
    filter_upwards [H (N + 1), hr] with j h1 ⟨_, h3⟩ k k1 k2
    exact (h3 _).2 ⟨a, (List.mem_product.1 ha).1, i, by omega, by omega⟩

theorem kid_target (A : FatK p ω h m S n) (hs0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) : TRim p ω S n := by
  have hn := A.ok.here
  have rdy := G.line.ready
  obtain ⟨U, hU, -, -, -, L, hL, hr⟩ := A.run
  have kT := tplace_kk (p := p) (ω := ω) (m := m) (h := h) (n := n)
  have off : ∀ x ∈ U, (∀ N : ℤ, ∀ᶠ j in atTop, x j + N ≤ tplace (p.finite j ω) n) ∨ ∀ N : ℤ, ∀ᶠ j in atTop, tplace (p.finite j ω) n + N ≤ x j := by
    intro x hx
    refine far_of (G.sharp (n := n) (.sub kT (hU x hx).1)) fun ⟨d, hd⟩ => ?_
    refine G.no_one hn (s := .left) (.inl rfl) (((Above.const 0).sub rdy G.env.adm (hU x hx).2.1)) ⟨d - 1, ?_⟩
    filter_upwards [hd, hs0] with j r1 r2
    simp only [tplace, r2] at r1; linarith
  have hs := start_places G A.ok .left
  have hlen : ∀ N : ℤ, ∀ᶠ j in atTop, N ≤ sideLen (p.finite j ω) n 0 .left := by
    intro N
    have : (∀ N : ℤ, ∀ᶠ j in atTop, 0 + N ≤ (sideLen (p.finite j ω) n 0 .left : ℤ)) := by
      rcases far_of (x := fun j => (sideLen (p.finite j ω) n 0 .left : ℤ)) (y := fun _ => 0) (G.sharp (n := n) (.sub (.side n .left) (.const n 0)))
        (fun ⟨d, hd⟩ => G.no_one hn (s := .left) (.inl rfl) (Above.const 0) ⟨d, hd.mono fun j hj => by dsimp only at hj ⊢; linarith⟩) with k | k
      · exact k
      · obtain ⟨j, hj⟩ := (k 1).exists; omega
    exact (this N).mono fun j hj => by omega
  rcases around L (fun a => a.1) (fun a => a.2) _ fun a ha => ⟨off _ (hL a ha).1, off _ (hL a ha).2⟩ with H | ⟨a, ha, H⟩
  · left
    filter_upwards [H, hr, hs, hs0] with j h1 h3 ⟨⟨o1, o2, o3⟩, _⟩ h0 d hd
    rw [Int.emod_eq_of_lt (by simp only [tplace]; omega) (by simp only [tplace]; omega)] at hd
    obtain ⟨a, ha, h4⟩ := (h3 _).1 ⟨d, hd⟩
    exact h1 a ha h4
  · right
    intro N
    filter_upwards [H (N + 1), hr, hs, hs0, hlen N] with j h1 h3 ⟨⟨o1, o2, o3⟩, _⟩ h0 h5 k k1 k2
    rw [Int.emod_eq_of_lt (by simp only [tplace]; omega) (by simp only [tplace]; omega)]
    exact (h3 _).2 ⟨a, ha, by omega, by omega⟩

theorem rim_target (A : FatR p ω h m S n) (hN : Named (mosaicRequests h) n) : TRim p ω S n := by
  cases A with
  | fresh A => exact fresh_target G A
  | none A => exact .inl (A.run.mono fun j hj d => hj _ d)
  | kid A =>
    obtain ⟨g, hg⟩ := fresh_fixed G.env hN
    have hl := A.ok.live
    by_cases h0 : g
    · refine fresh_target G (A.fresh G ?_)
      filter_upwards [hg, hl] with j r1 ⟨c, r2, _⟩
      exact ⟨c, r2, by simpa [r2] using r1.2 h0⟩
    · refine kid_target G A ?_
      filter_upwards [hg, hl] with j r1 ⟨c, r2, _⟩
      have : c.fresh = false := by simpa [r2, h0] using r1
      simp [sourceAt, r2, P1345.source_old n r2 this]

/-- The least length of a side from the start to a cut tends to infinity. -/
theorem low_top (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) (N : ℤ) :
    ∀ᶠ j in atTop, N ≤ lowAt (fun j => p.finite j ω) p.scale h m n .start t s j := by
  obtain ⟨a, v, hv, hf⟩ := G.node hn
  have hV := G.env.adm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := cut_all G.three hv hf hn hV (.start : IsCut h n .start)
  obtain ⟨f', y, C', e'⟩ := cut_all G.three hv hf hn hV ht
  have W : Win p ω a v f f' x y := ⟨C, C', by
    filter_upwards [e] with j r; have : f j = 0 := r.1.symm; omega⟩
  obtain ⟨m', hm, h2⟩ := mn_limit G.three.ready.base hv (G.three.fine a v hv) W (num s)
  have h3 := top_of (y := fun j => (mn p ω a f f' (num s) j : ℤ)) G.three.ready.base.scale hm (h2.congr fun j => by simp)
  filter_upwards [hn, hf, e, e', h3.eventually_ge_atTop (N : ℝ)] with j ⟨c, r0⟩ r r1 r2 r3
  simp only [lowAt, r1.1, r2.1]
  rw [low_mn r0 r r2.2 s]
  exact_mod_cast r3

/-- **At a later cut:** the target is not common, or many slots beside it on the left side are. -/
theorem target_side (A : FatR p ω h m S n) (hN : Named (mosaicRequests h) n) {t : MosaicTime} (ht : IsCut h n t) (hl : Live p ω h m n t) :
    (∀ᶠ j in atTop, AtS p ω h m n t j fun z => z.frame.target ∉ Lb (S j)) ∨
      ∀ N : ℕ, ∀ᶠ j in atTop, AtS p ω h m n t j fun z => ∀ q < N, ∃ d, Rel z.frame.left (S j) (q : ℕ) d := by
  have hn := A.ok.here
  have hold := (A.start G hN).anch.old
  have hs := start_places G A.ok .left
  have hr := rim_ev G.line.ready hn
  rcases rim_target G A hN with H | H
  · left
    filter_upwards [H, hl, hr, A.ok.live] with j h1 ⟨c, z, h2, h3, h4⟩ ⟨_, h5⟩ ⟨c', h6, _, _⟩
    refine ⟨z, h4, fun h7 => ?_⟩
    obtain rfl := Option.some.inj (h2.symm.trans h6)
    obtain ⟨z0, R, h8⟩ := rim_of h2 h3
    obtain ⟨⟨v, e⟩, h9, h10⟩ := List.mem_map.1 h7
    dsimp only at h10
    subst h10
    refine h1 e ⟨c, h2, ?_⟩
    rw [show tplace (p.finite j ω) n % rimLen (p.finite j ω) n = targetAt (p.finite j ω) n from h5.symm, ← R.start_target, ← target_later h2 R.state h4]
    exact ⟨e, rfl, h9⟩
  · right
    intro N
    filter_upwards [H N, hl, hold, hs, low_top G hn ht .left N] with j h1 ⟨c, z, h2, h3, h4⟩ ⟨z0, h5, h6⟩ ⟨⟨o1, o2, o3⟩, h7⟩ h8
    refine ⟨z, h4, fun q hq => ?_⟩
    obtain ⟨d, hd⟩ := h1 q (by omega) (by omega)
    have hlow : low (p.finite j ω) n 0 (stp p ω h m n t j) .left ≤ sideLen (p.finite j ω) n 0 .left := P1647.low_le le_rfl (Nat.zero_le _) _
    have h8 : (N : ℤ) ≤ low (p.finite j ω) n 0 (stp p ω h m n t j) .left := h8
    obtain ⟨d', w, hw, h9⟩ := (h7 q).2 ⟨⟨by omega, by omega⟩, d, by
      have : lft (p.finite j ω) n .left q = tplace (p.finite j ω) n - 1 - q := by simp only [lft, tplace]; ring
      rw [this]; exact hd⟩
    refine ⟨d', (side_later h2 h3 (Nat.zero_le _) hw h4 ?_ .left q d').2 ⟨h9, by omega⟩⟩
    obtain rfl := Option.some.inj (h5.symm.trans hw)
    exact h6

end CriticalFK.P1684
