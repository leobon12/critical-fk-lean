import CriticalFK.P1345Val

/-! P1345: covers. For every common slot v of a list S and of a caller, the number of v in S is one of finitely many
affine functions of the place of v, and their constants have bounded values at the formal point. Only an inclusion is
stated, no arcs. On a caller the constants are normalised for the right side (`tw`): then they do not change from a
caller to a child which is not fresh. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P961 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P872 (step_data)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)} {B : ℤ}

/-- Constant and slope. -/
abbrev El := (ℕ → ℤ) × ℤ

def Sg (τ : ℤ) : Prop := τ = 1 ∨ τ = -1

/-- Correction of the value on the right side. -/
def tw (s : F14.Side) (τ : ℤ) : ℤ := match s with
  | .left => 0
  | .right => 2 * τ

def ElR (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (n : S12.Address) (B : ℤ) (a : El) : Prop := Sg a.2 ∧ Gd p c z δ y n B a.1

def ElS (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (n : S12.Address) (s : F14.Side) (B : ℤ) (a : El) : Prop :=
  Sg a.2 ∧ KK p z.1 c.key.requests z.2 n a.1 ∧ ∃ v, |v - tw s a.2| ≤ B ∧ VOn p c z δ y a.1 v

/-- Labels which have been on the rim of a fresh caller get more room. -/
def bd (B : ℤ) (b : Bool) : ℤ := if b then B + 10 else B

/-- A label of the rim was on the rim of an earlier fresh caller. -/
def Older {k : ℕ+} {M : ST1.Decorated k} (d : FanCaller M) (v : ℕ) : Prop := d.fresh = false ∧ v ∈ d.eligible

/-- **Cover on the rim of a caller.** All lines have the same slope ρ. -/
structure RimC (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (B : ℤ) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  live : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j z.1) n = some d ∧ 0 < (mosaicTrace (p.finite j z.1) n).length ∧ OldBoundary (Lb (S j)) d.disk
  rim : ∃ ρ : ℤ, Sg ρ ∧ ∃ L : Bool → List El, (∀ b, ∀ a ∈ L b, a.2 = ρ ∧ ElR p c z δ y n (bd B b) a) ∧ ∀ᶠ j in atTop, ∀ d, mosaicCaller (p.finite j z.1) n = some d →
    ∀ q v e : ℕ, d.disk.boundary[q]? = some v → (v, e) ∈ S j → ∃ a ∈ L (decide (Older d v)), (e : ℤ) = a.1 j + a.2 * q

/-- **Cover on the slots of a caller at one cut.** The two sides have opposite slopes. -/
structure AnchC (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (B : ℤ) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  cut : IsCut c.key.requests n t
  live : Live p z.1 c.key.requests z.2 n t
  old : ∀ᶠ j in atTop, AtS p z.1 c.key.requests z.2 n t j fun w => OldBoundary (Lb (S j)) w.disk
  cov : ∃ ρ : ℤ, Sg ρ ∧ ∃ L : Bool → F14.Side → List El, (∀ b s, ∀ a ∈ L b s, a.2 = ρ * dir s ∧ ElS p c z δ y n s (bd B b) a) ∧
    ∀ᶠ j in atTop, ∀ d w, mosaicCaller (p.finite j z.1) n = some d → mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) = some w →
      ∀ v e : ℕ, (v, e) ∈ S j →
        (∀ s q, (w.frame.sideList s)[q]? = some v → ∃ a ∈ L (decide (v ∈ d.eligible)) s, (e : ℤ) = a.1 j + a.2 * (q : ℕ)) ∧
        (w.frame.active = v → ∃ s, ∃ a ∈ L (decide (v ∈ d.eligible)) s, (e : ℤ) = a.1 j + a.2 * ((w.frame.sideList s).length : ℕ)) ∧
        (w.frame.target = v → ∃ s, ∃ a ∈ L (decide (v ∈ d.eligible)) s, (e : ℤ) = a.1 j - a.2)

/-- **Later cuts**: the same constants. -/
theorem AnchC.move {t t' : MosaicTime} (A : AnchC p c z δ y B S n t) (ht : IsCut c.key.requests n t') (hl : Live p z.1 c.key.requests z.2 n t')
    (ho : (∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 n t j < stp p z.1 c.key.requests z.2 n t' j) ∨
      ∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 n t j = stp p z.1 c.key.requests z.2 n t' j) :
    AnchC p c z δ y B S n t' := by
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.cov
  rcases ho with ho | ho
  · have both : ∀ᶠ j in atTop, ∃ d x w, mosaicCaller (p.finite j z.1) n = some d ∧ 0 < (mosaicTrace (p.finite j z.1) n).length ∧
        mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) = some x ∧
        mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t' j) = some w ∧
        stp p z.1 c.key.requests z.2 n t j < stp p z.1 c.key.requests z.2 n t' j ∧ OldBoundary (Lb (S j)) x.disk := by
      filter_upwards [A.live, hl, ho, A.old] with j ⟨d, x, h1, h2, h3⟩ ⟨d', w, _, _, h4⟩ h5 h6
      exact ⟨d, x, w, h1, h2, h3, h4, h5, (AtS.iff h3).1 h6⟩
    refine ⟨ht, hl, ?_, ρ, hρ, L, hL, ?_⟩
    · filter_upwards [both] with j ⟨d, x, w, h1, h2, h3, h4, h5, h6⟩
      exact ⟨w, h4, old_state h1 h5.le h3 h4 h6⟩
    · filter_upwards [both, hc] with j ⟨d, x, w, h1, h2, h3, h4, h5, h6⟩ h7 d' w' k1 k2 v e hv
      cases h1.symm.trans k1
      cases h4.symm.trans k2
      obtain ⟨g1, g2, g3⟩ := h7 d x h1 h3 v e hv
      have hlb : v ∈ Lb (S j) := List.mem_map.2 ⟨_, hv, rfl⟩
      have vw := valid_state h1 h2 h4
      refine ⟨fun s q hq => g1 s q ?_, fun ha => ?_, fun ha => g3 ?_⟩
      · have h8 := old_later h1 h5.le h3 h4 h6 ((mem_boundary vw).2 (.inr (.inr ⟨s, q, hq⟩))) hlb
        have h9 := side_old h1 h2 h5.le h3 h4 hq
        exact h9.2 (h9.1.1 h8)
      · subst ha
        obtain ⟨s, hs⟩ := top_old h1 h2 h5 h3 h4 (old_later h1 h5.le h3 h4 h6 ((mem_boundary vw).2 (.inl rfl)) hlb)
        exact ⟨s, g1 s _ hs⟩
      · rw [← target_later h1 h3 h4, ha]
  · refine ⟨ht, hl, ?_, ρ, hρ, L, hL, ?_⟩
    · filter_upwards [A.old, ho] with j h1 h2
      obtain ⟨w, h3, h4⟩ := h1
      exact ⟨w, h2 ▸ h3, h4⟩
    · filter_upwards [hc, ho] with j h1 h2 d w h3 h4
      exact h1 d w h3 (by rw [h2]; exact h4)

/-- No label of S on the caller n. -/
theorem RimC.none (hl : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j z.1) n = some d ∧ 0 < (mosaicTrace (p.finite j z.1) n).length ∧
    ∀ e ∈ range d.disk.dart, sideNumber e ∉ Lb (S j)) : RimC p c z δ y B S n := by
  refine ⟨hl.mono fun j ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, fun a ha => (h3 _ ⟨a, rfl⟩ ha).elim⟩, 1, .inl rfl, fun _ => [], fun _ _ h => (List.not_mem_nil h).elim, ?_⟩
  filter_upwards [hl] with j ⟨d, h1, h2, h3⟩ d' h4 q v e h5 h6
  cases h1.symm.trans h4
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact (h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)).elim

/-- A caller which is not fresh has source 0. -/
theorem source_old {x : PalmSample} (n : S12.Address) : ∀ {d}, mosaicCaller x n = some d → d.fresh = false → d.sourceIndex = 0 := by
  induction n using P964.name_induction with
  | h0 => intro d h hf; obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) h; cases hf
  | h1 => intro d h hf; obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inr rfl) h; cases hf
  | h2 n s ih =>
    intro d h hf
    obtain ⟨d0, -, e, -, rfl⟩ := P964.child_call h
    revert hf
    unfold detachedCaller
    split
    · intro hf; cases hf
    · dsimp only
      split_ifs
      · intro hf; cases hf
      · intro _; rfl

end CriticalFK.P1345
