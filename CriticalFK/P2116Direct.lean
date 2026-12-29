import CriticalFK.P2116Sweep
import CriticalFK.P1684Final

/-! P2116: the direction of a transport is the natural one, or all common slots stand at the consumer position 0. The text of `P1801.direct_ae`, for one admissible list of requests; the code needs no groups and no transports,
only its keys of marks, which settle. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 S08 P965
open P2115 (Duo)

/-- A code with the list h and given keys of marks, and nothing else. -/
def bare (h : ℕ) (l : List BirthMark) : FiniteChartCode := ⟨⟨h, l⟩, [], [], [], []⟩

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

theorem direct (G : P1338.Good p ω h m) (H : P1514.Typ p ω m h) (hA : eventuallyAdmissible p ω h m) {l : List BirthMark} (hl : ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = l) (i k i' k' : ℕ) :
    ∀ᶠ j in atTop, transportReversed (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, k')) = P1684.nat k k' ∨
      ∀ v a b, (v, a) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) → (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') → b = 0 := by
  filter_upwards [hA, P1514.sit_ev H, P1683.clean_ev H, P1684.spread_of G (P1684.lots (bare h l)) i k i' k', hl] with j k1 k2 k3 k4 k5
  have N : P1684.Nice (bare h l) (p.finite j ω) (p.scale j) m :=
    ⟨P865.adm_of k1, k2, k3, k5.symm, fun r hr i hi j hj => k1.2.2.2.2.2.2.2.2.2 r hr r hr i hi j hj⟩
  by_cases h0 : ∀ v a b, (v, a) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) → (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') → b = 0
  · exact .inr h0
  push Not at h0
  obtain ⟨v₀, a₀, b₀, q1, q2, hne⟩ := h0
  rcases k4 with h' | h'
  · refine .inl (P1684.many_natural (V := P1684.vals (bare h l) (p.finite j ω) (p.scale j) m) (fun y hy => ?_) ?_)
    · obtain ⟨v, a, b, h1, h2, rfl⟩ := P1684.mem_values.1 hy
      rw [← P1684.iface] at h1 h2
      obtain ⟨f, e, h3, h4, -⟩ := P1684.nat_fair N h1 h2
      exact Finset.mem_image.2 ⟨e, h3, h4⟩
    · have h6 : (P1684.vals (bare h l) (p.finite j ω) (p.scale j) m).card ≤ (P1684.box1 (bare h l).key.schema.first.length (bare h l).key.schema.chunks (P1684.rowd (bare h l))).card := Finset.card_image_le
      have h7 := Nat.mul_le_mul h6 h6
      unfold P1684.lots at h'; omega
  · exact (hne (h' _ (P1684.mem_common.2 ⟨v₀, a₀, q1, q2⟩))).elim
end one

variable {D : Duo}

theorem sg_nat {k k' : ℕ} : decide (sg (sideOf k) * sg (sideOf k') = -1) = P1684.nat k k' := by
  unfold P1684.nat sideOf
  by_cases h : k = 0 <;> by_cases h' : k' = 0 <;> simp [h, h', sg]

/-- **The direction in the family.** -/
theorem straight (G : ∀ b, P1338.Good (D.A b).p (D.A b).ω (D.A b).h (D.A b).m) (K : ∀ b, ∃ l, ∀ᶠ j in atTop, chartMarkKeys ((D.A b).p.finite j (D.A b).ω) (D.A b).h = l) {σ : ℤ} (i k i' k' : ℕ) (hσ : decide (σ = -1) = P1684.nat k k') :
    Straight D.world.F σ (port D i true k) (port D i' false k') := Duo.of_top fun b => by
  obtain ⟨l, hl⟩ := K b
  filter_upwards [direct (G b) (D.E b).late.typ (D.E b).adm hl i k i' k'] with j hj
  refine hj.imp (fun h => h.trans hσ.symm) fun h => ?_
  rintro d _ ⟨v, a, b', h1, h2, rfl, rfl⟩
  exact_mod_cast h v a b' h1 h2

end CriticalFK.P2116
