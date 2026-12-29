import CriticalFK.P2255Limit
import CriticalFK.P2255Mid
import CriticalFK.P2253
import CriticalFK.P2250
import CriticalFK.P2180Plan

/-! P2255: **`P2180.Gap2`**, different long arcs have different offsets. Both interfaces lie on places of callers (`P2253.Fills`). Two long arcs contain contacts far from the ends (`mid_of`). By `far_ev` the distance of these contacts on the two places differs by 0 or by more than a small multiple of the scale;
if the offsets have the same limit it is 0, and then all slots between them are contacts too (`straight_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2255
open I01 S08 P1548 P2153 P2180 P1644
open P2253 (Place Fills fills_side fills_rim fills_quiet reads_at)
open P2177 (Site)
open P2036 (nd)
open P598 (nodeAt sideOf sourceOf lifeOf perimOf)

theorem sg_or (σ : Bool) : sg σ = 1 ∨ sg σ = -1 := by cases σ <;> simp [sg]

/-- **One finite map**: two contacts with their neighbours, on places which are far. -/
theorem join {x : PalmSample} {g g' : S12.Address} {S T : List (ℕ × ℕ)} {w : ℕ} {σ : Bool} {α β α' β' : ℝ} {d b d' b' : ℕ} (hw : 2 < w) (FS : Fills x g S α β) (FT : Fills x g' T α' β')
    (H : ∀ X Y, Place x g X → Place x g' Y → Far w univ X Y) (h : Mid S T σ α β α' β' d b) (h' : Mid S T σ α β α' β' d' b') (hb : |((b : ℤ) - sg σ * d) - ((b' : ℤ) - sg σ * d')| ≤ w) :
    ∀ e, d ≤ e → e ≤ d' → ∃ f, Con S T e f ∧ (f : ℤ) = b + sg σ * ((e : ℤ) - d) := by
  obtain ⟨e₁, f₁, f₂, ⟨v₁, s1, t1⟩, ⟨v₂, s2, t2⟩, q1, q2, a1, a2, a3, a4, a5, a6, R⟩ := h
  obtain ⟨e₃, f₃, f₄, ⟨v₃, s3, t3⟩, -, q3, -, c1, c2, c3, c4, -, -, R'⟩ := h'
  have a2' : (e₁ : ℝ) ≤ β := by linarith
  have c2' : (e₃ : ℝ) ≤ β := by linarith
  obtain ⟨X, τ, K, hX, hτ, X1, X2⟩ := FS _ s1 a1 a2'
  obtain ⟨Y, ρ, N, hY, hρ, Y1, Y2⟩ := FT _ t1 a3 a4
  obtain ⟨n₁, n1, n1'⟩ := X1 _ s1 a1 a2'
  obtain ⟨n₂, n2, n2'⟩ := X1 _ s2 (by push_cast; linarith) (by push_cast; exact a2)
  obtain ⟨n₃, n3, n3'⟩ := X1 _ s3 c1 c2'
  obtain ⟨m₁, m1, m1'⟩ := Y1 _ t1 a3 a4
  obtain ⟨m₂, m2, m2'⟩ := Y1 _ t2 a5 a6
  obtain ⟨m₃, m3, m3'⟩ := Y1 _ t3 c3 c4
  obtain ⟨θ, hθ, far⟩ := H X Y hX hY
  dsimp only at n1' n2' n3' m1' m2' m3'
  push_cast at n2'
  have hs := sg_or σ
  generalize sg σ = s at *
  -- the direction
  have dir : θ * τ = ρ * s := by
    obtain ⟨c, -, u1, u2⟩ := far n₁ n₂ m₁ m₂ v₁ v₂ n1 n2 m1 m2
    rw [n1', n2', m1', m2', q2] at u1
    have hc : c = 0 := by
      rcases u2 with u2 | u2
      · exact u2.1
      · exfalso
        have : |c| ≤ 2 := by rw [abs_le]; rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases hθ with rfl | rfl <;> rcases hs with rfl | rfl <;> constructor <;> omega
        omega
    subst hc
    rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases hθ with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
  -- the offsets
  obtain ⟨c, -, u1, u2⟩ := far n₁ n₃ m₁ m₃ v₁ v₃ n1 n3 m1 m3
  have e0 : θ * c = ρ * ((b - s * d) - (b' - s * d')) := by
    have : θ * τ * ((e₃ : ℤ) - e₁) = ρ * s * ((e₃ : ℤ) - e₁) := by rw [dir]
    rw [n1', n3', m1', m3', q1, q3] at u1
    linear_combination u1 + this
  have hc : c = 0 := by
    rcases u2 with u2 | u2
    · exact u2.1
    · exfalso
      have : |c| = |((b : ℤ) - s * d) - ((b' : ℤ) - s * d')| := by
        rcases hρ with rfl | rfl <;> rcases hθ with rfl | rfl <;> simp only [one_mul, neg_mul, neg_inj] at e0
        · rw [e0]
        · rw [← abs_neg c, e0]
        · rw [e0, abs_neg]
        · rw [e0]
      omega
  have fill := (u2.resolve_right fun h => by rw [hc] at h; simp at h; omega).2
  subst hc
  have off : (b' : ℤ) - s * d' = b - s * d := by rcases hρ with rfl | rfl <;> omega
  intro e h1 h2
  by_cases k1 : e ≤ e₁
  · exact R e (by omega) (by omega)
  by_cases k2 : e₃ ≤ e
  · obtain ⟨f, r1, r2⟩ := R' e (by omega) (by omega)
    exact ⟨f, r1, by rw [r2]; linear_combination off⟩
  push Not at k1 k2
  -- between the two contacts
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = K + τ * e := ⟨(K + τ * e).toNat, Int.toNat_of_nonneg (by rcases hτ with rfl | rfl <;> omega)⟩
  obtain ⟨v, i, i1, i2, i3⟩ := fill n (by rcases hτ with rfl | rfl <;> omega) (by rcases hτ with rfl | rfl <;> omega)
  have f13 : (f₃ : ℤ) = f₁ + s * ((e₃ : ℤ) - e₁) := by rw [q1, q3]; linear_combination off
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = f₁ + s * ((e : ℤ) - e₁) := ⟨_, Int.toNat_of_nonneg (by rcases hs with rfl | rfl <;> omega)⟩
  have hf' : (f : ℤ) = b + s * ((e : ℤ) - d) := by rw [hf, q1]; ring
  have range : min f₁ f₃ ≤ f ∧ f ≤ max f₁ f₃ := by rcases hs with rfl | rfl <;> omega
  refine ⟨f, ⟨v, X2 v e n ?_ ?_ i1 hn, Y2 v f i ?_ ?_ i2 ?_⟩, hf'⟩
  · exact a1.trans (by exact_mod_cast k1.le)
  · exact le_trans (by exact_mod_cast k2.le) c2'
  · refine le_trans ?_ (Nat.cast_le.2 range.1)
    rcases min_choice f₁ f₃ with h | h <;> rw [h] <;> assumption
  · refine le_trans (Nat.cast_le.2 range.2) ?_
    rcases max_choice f₁ f₃ with h | h <;> rw [h] <;> assumption
  · have : θ * τ * ((e : ℤ) - e₁) = ρ * s * ((e : ℤ) - e₁) := by rw [dir]
    rw [hn, n1', m1'] at i3
    rw [hf]
    linear_combination i3 + this

theorem Mid.mono {S T : List (ℕ × ℕ)} {σ : Bool} {α β α' β' a c a' c' : ℝ} {d b : ℕ} (h : Mid S T σ α β α' β' d b) (h1 : a ≤ α) (h2 : β ≤ c) (h3 : a' ≤ α') (h4 : β' ≤ c') : Mid S T σ a c a' c' d b := by
  obtain ⟨e₁, f₁, f₂, s1, s2, q1, q2, a1, a2, a3, a4, a5, a6, R⟩ := h
  exact ⟨e₁, f₁, f₂, s1, s2, q1, q2, h1.trans a1, a2.trans h2, h3.trans a3, a4.trans h4, h3.trans a5, a6.trans h4, R⟩

section block
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

/-- The interface q has no gaps and lies on places of one caller. -/
def Based (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) : Prop := ∃ g L, Whole y.primary.scale (b.face y q) L ∧
  ∀ α β, 0 < α → β < L → ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) g (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j)

/-- **Two interfaces on places.** -/
theorem straight_of (hP : Tendsto y.primary.scale atTop atTop) (H : ∀ a l, Soon y.primary.scale fun j w => ∀ X Y, Place (y.primary.finite j b.ω) a X → Place (y.primary.finite j b.ω) l Y → Far w univ X Y)
    {s t : BoundaryPort} (hs : Based y b s) (ht : Based y b t) (σ : Bool) : Straight y.primary.scale (b.face y s) (b.face y t) σ := by
  obtain ⟨g, L, WS, FS⟩ := hs
  obtain ⟨g', M, WT, FT⟩ := ht
  intro d c d' c' h h' hl
  obtain ⟨η, h0, m1⟩ := mid_of hP WS WT h
  obtain ⟨η', h0', m2⟩ := mid_of hP WS WT h'
  obtain ⟨δ, d0, far⟩ := H g g'
  set ζ := min η η' with hζ
  have z0 : 0 < ζ := lt_min h0 h0'
  have small : ∀ᶠ j in atTop, |(((c j : ℤ) - sg σ * d j - ((c' j : ℤ) - sg σ * d' j) : ℤ) : ℝ) / y.primary.scale j| < δ / 2 := by
    have := (show Tendsto _ _ _ from hl).abs
    rw [abs_zero] at this
    exact this.eventually_lt_const (half_pos d0)
  filter_upwards [m1, m2, far, small, FS ζ (L - ζ) z0 (by linarith), FT ζ (M - ζ) z0 (by linarith), hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (4 / δ)] with j k1 k2 k3 k4 k5 k6 p0 p1
  rw [div_lt_iff₀ d0] at p1
  have fl := Nat.floor_le (mul_pos d0 p0).le
  have fl' := Nat.lt_floor_add_one (δ * y.primary.scale j)
  have mono : ∀ {a a' u : ℝ}, a ≤ a' → a * y.primary.scale j ≤ a' * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h p0.le
  have z1 : ζ ≤ η := min_le_left _ _
  have z2 : ζ ≤ η' := min_le_right _ _
  refine join (w := ⌊δ * y.primary.scale j⌋₊) ?_ k5 k6 (k3 _ fl) (k1.mono (mono (u := 0) z1) (mono (u := 0) (by linarith)) (mono (u := 0) z1) (mono (u := 0) (by linarith)))
    (k2.mono (mono (u := 0) z2) (mono (u := 0) (by linarith)) (mono (u := 0) z2) (mono (u := 0) (by linarith))) ?_
  · have : (2 : ℝ) < ⌊δ * y.primary.scale j⌋₊ := by linarith
    exact_mod_cast this
  · rw [abs_div, abs_of_pos p0, div_lt_iff₀ p0] at k4
    have : |(((c j : ℤ) - sg σ * d j - ((c' j : ℤ) - sg σ * d' j) : ℤ) : ℝ)| ≤ (⌊δ * y.primary.scale j⌋₊ : ℝ) := by linarith
    exact_mod_cast this

/-- What a passage creates. -/
theorem based_new (hP : Tendsto y.primary.scale atTop atTop) (hZ : Sourced y b) (W : P2178.Sweeps y b) {p i : ℕ} {P : Part} (hs : b.Spot p i P) (hp : Proper b.r.1.1 P) (h : IsSweep P) {k : ℕ} (hk : k < 2) : Based y b (i,true,k) := by
  obtain ⟨L, f1, f2, m, f3, f4⟩ := hZ p i P hs h k hk
  cases P with
  | sweep a c d =>
    obtain ⟨s, t, n, h1, h2, h3, h4, h5⟩ := hp
    obtain ⟨F, H, -, -, w⟩ := W p i a c d hs s t n h2 h3 h1 h4 h5
    obtain ⟨E, M, L', -, -, -, g⟩ := w ⟨k, hk⟩
    obtain rfl := tendsto_nhds_unique f2 g.1
    refine ⟨a, L, ⟨.of_forall f1, f2, fun ψ hψ => ?_⟩, fun α β hα hβ => fills_side hP g hα hβ⟩
    filter_upwards [f3.eventually_const_lt hψ, f4, hP.eventually_gt_atTop 0] with j k1 k2 k3 n n0 hn
    rw [lt_div_iff₀ k3] at k1
    exact (k2 n n0).2 (by exact_mod_cast (hn.trans_lt k1).le)
  | _ => exact h.elim

/-- What a passage or a remaining cell consumes. -/
theorem based_old (S : P2250.Calm y b.ω) (e : surfaceInput y b.ω = b.r.1.1) (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) (W : P2178.Sweeps y b) (T : P2178.Lasts y b) {p i : ℕ} {Q : Part} (hs : b.Spot p i Q) (hp : Proper b.r.1.1 Q) (h : Runs Q)
    {l : ℕ} (hl : l < 2) : Based y b (i,false,l) := by
  have hP := S.fit.sam.fine.base.scale
  have node : ∀ {a p}, nodeAt b.r.1.1 a = some p → p = nd (surfaceInput y b.ω) a := fun {a p} h => (Option.some.inj ((S.ready.facts.node_at a).symm.trans (e ▸ h))).symm
  have sorted : ∀ j, (b.face y (i,false,l) j).Pairwise fun a b => a.2 < b.2 := by
    have hQ := reads_at hR hs
    cases Q with
    | sweep a c d => obtain ⟨A, t, t', hr, -⟩ := hQ; exact fun j => sweep_sorted _ _ hr l
    | rest a c => obtain ⟨A, t, hr, -⟩ := hQ; exact fun j => terminal_sorted _ _ hr l
    | _ => exact h.elim
  have shown : ∀ {R : ℕ → ℕ → ℕ → Prop} {L : ℝ}, P2178.Shown y (b.face y (i,false,l)) R L → (∀ ψ < L, ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ ψ * y.primary.scale j → ∃ ℓ, R j n ℓ) →
      Whole y.primary.scale (b.face y (i,false,l)) L := fun g f => ⟨.of_forall sorted, g.1, fun ψ hψ => by
    filter_upwards [g.2 ψ hψ, f ψ hψ] with j k1 k2 n n0 hn
    obtain ⟨ℓ, hℓ⟩ := k2 n n0 hn
    exact ⟨ℓ, (k1 n ℓ hn).2 n0 hℓ⟩⟩
  cases Q with
  | sweep a c d =>
    obtain ⟨s, t, n, h1, h2, h3, h4, h5⟩ := hp
    obtain ⟨F, H, f1, -, w⟩ := W p i a c d hs s t n h2 h3 h1 h4 h5
    obtain ⟨E, L, L', -, g1, g2, -⟩ := w ⟨l, hl⟩
    cases node h1
    exact ⟨a, L, shown g2 fun ψ hψ => P2250.side_full S ((ENNReal.coe_lt_coe.2 h4).trans h5) f1 ⟨l, hl⟩ (hψ.trans_le g1), fun α β hα hβ => fills_side hP g2 hα hβ⟩
  | rest a c =>
    obtain ⟨s, n, h1, h2, h3, h4⟩ := hp
    obtain ⟨g1, g2⟩ := (T p i _ hs).2 s n h2 h1 h3 h4
    cases node h1
    by_cases h0 : s = 0 ∧ sourceOf (nd (surfaceInput y b.ω) a) ≠ 0
    · obtain ⟨g3, g4⟩ := g1 h0.1 h0.2
      interval_cases l
      · exact ⟨a, _, shown g3 fun ψ hψ => P2250.rim_full S hψ, fun α β hα hβ => fills_rim hP g3 hα hβ⟩
      · refine ⟨a, 0, ⟨.of_forall sorted, g4, fun ψ hψ => ?_⟩, fun α β hα hβ => fills_quiet hP g4 g4 hα hβ⟩
        filter_upwards [hP.eventually_gt_atTop 0] with j k n _ hn
        exact absurd (hn.trans_lt (mul_neg_of_neg_of_pos hψ k)) (not_lt.2 (Nat.cast_nonneg _))
    · obtain ⟨F, f1, f2⟩ := g2 h0
      exact ⟨a, _, shown (f2 ⟨l, hl⟩) fun ψ hψ => P2250.side_full S h3 f1 ⟨l, hl⟩ hψ, fun α β hα hβ => fills_side hP (f2 ⟨l, hl⟩) hα hβ⟩
  | _ => exact h.elim

end block

/-- **`P2180.Gap2`.** The two hypotheses are the named steps of `P2180.Gap5_plan`. -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2180.Gap2 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have hC : ∀ᵐ ω ∂y.primary.law, P2250.Calm y ω := by
    filter_upwards [P2078.fit h1 h3 hy, P2217.fine_ae h1 h3 hy, P2219.ready_ae h1 h3 hy] with ω a1 a2 a3
    refine ⟨a1, fun a => ?_, a3⟩
    have h := (a2 a).1
    have hv : (y.primary.limit ω).tree a = _ := a3.facts.tree.node a
    unfold P1160.val at h; rw [hv] at h; exact h
  refine ⟨_, univ, (((P2177.site_ae h1 h3 hy).and (envs h1 h3 (.inl hp.1) hp.2)).and (hC.and (P2217.fine_ae h1 h3 hy))).and (rims_new h1 h3 hy), .of_forall fun _ => trivial, fun ω hω r _ e => ?_⟩
  obtain ⟨⟨⟨w1, w2⟩, w3, w4⟩, w5⟩ := hω
  filter_upwards [w1, w2] with u S hE c J π H p i P s j Q sp sq hP hQ k hk l hl σ _
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  have hc : ∀ᶠ j in atTop, c.1.Realized (y.primary.finite j ω) (y.primary.scale j) u := hb.mono fun j hj => hj.2
  have L : P1311.Legal y.primary ω u c.1.key.requests := hc.mono fun j hj => hj.1.2.1
  have W := P2221.sweeps_of (b := ⟨ω,r,u,c,J,π⟩) S hc e H.2.2.1
  have T := P2222.lasts_of (b := ⟨ω,r,u,c,J,π⟩) S L (hc.mono fun j hj => hj.1.2.2.1) e H.2.2.1
  have E := hE _ (P2176.ok_admitted H)
  have Z : Sourced y ⟨ω,r,u,c,J,π⟩ := sourced_of (fun _ => E.set) E.adm fun p i P => P2176.spot_reads (p := p) (i := i) (P := P) H
  exact straight_of (b := ⟨ω,r,u,c,J,π⟩) S.mark.base.scale (fun a l => far_ev S.fit w4 w5 a l) (based_new S.mark.base.scale Z W sp (H.2.2.2.1.proper P (List.mem_of_getElem? sp.2)) hP hk)
    (based_old w3 e H.2.2.1 W T sq (H.2.2.2.1.proper Q (List.mem_of_getElem? sq.2)) hQ hl) σ

end CriticalFK.P2255
#print axioms CriticalFK.P2255.Gap2_of
#check (CriticalFK.P2255.Gap2_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2180.Gap2)
