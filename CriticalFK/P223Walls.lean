import CriticalFK.P223SideFacts
import CriticalFK.P223Inject
import CriticalFK.P223Model
import CriticalFK.P209Half

/-! P223: in one extension two canonical callers with the same germ at a rim point, both wall sides or both not, are
the same caller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11 P214 P202

/-- Two sides which meet, both off the root loop, are nested. -/
theorem nested {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W₁ W₂ R : Wall} (h₁ : Occurs S W₁) (h₂ : Occurs S W₂)
    (hR : Occurs S R) (hne : W₁.loop ≠ W₂.loop) {s₁ s₂ : Side}
    (r₁ : W₁ = R ∨ Disjoint R.loop.trace (W₁.side s₁)) (r₂ : W₂ = R ∨ Disjoint R.loop.trace (W₂.side s₂))
    (hm : (W₁.side s₁ ∩ W₂.side s₂).Nonempty) : W₂.side s₂ ⊆ W₁.side s₁ ∨ W₁.side s₁ ⊆ W₂.side s₂ := by
  have v₁ := valid_of hS h₁
  have v₂ := valid_of hS h₂
  have vR := valid_of hS hR
  have t₁ := P209.sides v₁ s₁
  have t₂ := P209.sides v₂ s₂
  have hd := disj_of hS h₁ h₂ hne
  obtain ⟨u, hu⟩ := exists_side v₂ (trace_connected v₁).isPreconnected hd
  obtain ⟨v, hv⟩ := exists_side v₁ (trace_connected v₂).isPreconnected hd.symm
  rcases P209.side_cases s₂ u with h | h <;> rw [h] at hu
  swap
  · left
    obtain ⟨x, hx1, hx2⟩ := hm
    exact sub_side v₁ t₂.connA.isPreconnected (t₂.disj.mono_right hu) ⟨x, hx2, hx1⟩
  rcases P209.side_cases s₁ v with h | h <;> rw [h] at hv
  swap
  · right
    obtain ⟨x, hx1, hx2⟩ := hm
    exact sub_side v₂ t₁.connA.isPreconnected (t₁.disj.mono_right hv) ⟨x, hx1, hx2⟩
  exfalso
  obtain ⟨x₁, hx₁⟩ := (trace_connected v₁).nonempty
  obtain ⟨x₂, hx₂⟩ := (trace_connected v₂).nonempty
  rcases r₁ with rfl | r₁
  · rcases r₂ with h | r₂
    · exact hne (by rw [h])
    · exact r₂.le_bot ⟨hx₁, hu hx₁⟩
  rcases r₂ with rfl | r₂
  · exact r₁.le_bot ⟨hx₂, hv hx₂⟩
  have hR₂ : R.loop ≠ W₂.loop := fun h => r₁.le_bot ⟨h ▸ hx₂, hv hx₂⟩
  have hR₁ : R.loop ≠ W₁.loop := fun h => r₂.le_bot ⟨h ▸ hx₁, hu hx₁⟩
  obtain ⟨xR, hxR⟩ := (trace_connected vR).nonempty
  have h1 : xR ∈ W₁.side s₁.opp := by
    have h3 : xR ∈ W₁.loop.traceᶜ := fun h => (disj_of hS hR h₁ hR₁).le_bot ⟨hxR, h⟩
    rw [← t₁.union] at h3
    exact h3.resolve_left fun h => r₁.le_bot ⟨hxR, h⟩
  have h2 : W₁.side s₁.opp ∪ W₁.loop.trace ⊆ W₂.side s₂ :=
    sub_side v₂ (side_union_connected v₁ s₁.opp).isPreconnected
      (disjoint_union_left.2 ⟨t₁.disj.symm.mono_right hv, hd⟩) ⟨x₁, Or.inr hx₁, hu hx₁⟩
  exact r₂.le_bot ⟨hxR, h2 (Or.inl h1)⟩

/-- What is used of the field. -/
structure GoodJ (J : AuxiliaryField) : Prop where
  valid : ∀ p, ValidSystem p (walls p J)
  carpet : ∀ W, Occurs (walls false J) W → ∀ s,
    pt '' (P211.FF (P211.sideNode J W s)).trace = sideCarpet (walls false J) W s \ {pole}
  ok : ∀ W, Occurs (walls false J) W → pole ∉ W.loop.trace ∧ ∀ s, NodeOK (P211.sideNode J W s)

theorem ae_goodJ (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) : ∀ᵐ J ∂auxiliaryLaw, GoodJ J := by
  filter_upwards [ae_all_iff.2 fun p => (hh p).1.2.2, P211.ae_carpet hb hh false, ae_nodeOK h1 hb hh false] with J a b c
  exact ⟨a, b, c⟩

variable {J : AuxiliaryField}

theorem ok_facts (hJ : GoodJ J) {W : Wall} (hW : Occurs (walls false J) W) (s : Side) :
    Inn (sideWindow W s) (baseMean W s) (baseField J W s) ∧
      ∀ n, baseField J W s ∉ ev bad (baseMean W s) n (sideWindow W s) (baseMean W s) := by
  obtain ⟨z, hz⟩ := P211.mean_int W s
  have h := (hJ.ok W hW).2 s z (by show baseMean W s * heightGap = _; rw [hz])
  rw [hz]; exact h

/-- The layers drawn on a side miss every side strictly inside. -/
theorem drawn_miss (hJ : GoodJ J) {W₁ W₂ : Wall} (h₁ : Occurs (walls false J) W₁) (h₂ : Occurs (walls false J) W₂)
    (hne : W₁.loop ≠ W₂.loop) {s₁ s₂ : Side} (h : W₂.side s₂ ⊆ W₁.side s₁) (b : List ℕ)
    (hb : Live (from' (baseMean W₁ s₁) (sideWindow W₁ s₁) (baseMean W₁ s₁) (baseField J W₁ s₁) b)) :
    Disjoint (points (sideWindow W₂ s₂))
      (lay (from' (baseMean W₁ s₁) (sideWindow W₁ s₁) (baseMean W₁ s₁) (baseField J W₁ s₁) b)).trace := by
  have hS := hJ.valid false
  have v₂ := valid_of hS h₂
  rw [disjoint_left]
  intro x hx hxl
  obtain ⟨k, hk, hks⟩ := P201.exists_bl (sideWindow W₂ s₂).isOpen hx
  obtain ⟨z, hz, hzk⟩ := (ok_facts hJ h₁ s₁).1 b.length k ⟨b, rfl, hb, x, hxl, hk⟩
  have h3 : pt z ∈ pt '' (P211.FF (P211.sideNode J W₁ s₁)).trace := ⟨z, hz, rfl⟩
  rw [hJ.carpet W₁ h₁ s₁, P209.sideCarpet_eq hS h₁] at h3
  have h4 : z ∈ points (sideWindow W₂ s₂) := hks hzk
  rw [P209.points_sideWindow v₂ s₂] at h4
  exact h3.1.2 ⟨W₂, s₂, ⟨h₂, hne.symm, h⟩, h4⟩

/-- A caller read at its own index. -/
structure CallerAt (d : DepthReader) (J : AuxiliaryField) (r n : ℕ) (s : Side) (a : List ℕ) (W : Wall) : Prop where
  wall : comparisonWalls J n = some W
  parity : WallParity false W
  root : n = r ∨ Disjoint (wallTrace (comparisonWalls J) r) (W.side s)
  present : (callerFrom d J r n s a).node.present = true

theorem node_eq {d : DepthReader} {r n : ℕ} {s : Side} {a : List ℕ} {W : Wall} (h : comparisonWalls J n = some W) :
    (callerFrom d J r n s a).node =
      from' (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a := by
  have e : selectedWall (comparisonWalls J) n = W := by simp [selectedWall, h]
  have key : ∀ V : Wall, V = W → (⟨rootNode (sideWindow V s) (V.datum s / heightGap)
      (restrictField (sideWindow V s) (liftAtWall J V)), a, if a = [] then 0 else if Even a.length then 2 else 1,
      decide (s = .left), (d (comparisonWalls J) r n).toNat + a.length⟩ : UnroutedCaller).node =
      from' (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a := by
    rintro _ rfl; rfl
  exact key _ e

/-- **Injectivity.** -/
theorem caller_inj (hJ : GoodJ J) {d : DepthReader} {r n₁ n₂ : ℕ} {s₁ s₂ : Side} {a₁ a₂ : List ℕ} {W₁ W₂ R : Wall}
    (hR : comparisonWalls J r = some R) (hRp : WallParity false R)
    (h₁ : CallerAt d J r n₁ s₁ a₁ W₁) (h₂ : CallerAt d J r n₂ s₂ a₂ W₂) {i : ℕ} {y : ℂ}
    (hO : points (callerFrom d J r n₁ s₁ a₁).node.domain ∩ (P201.bl i : Set ℂ) =
      points (callerFrom d J r n₂ s₂ a₂).node.domain ∩ (P201.bl i : Set ℂ))
    (hy : y ∈ frontier (points (callerFrom d J r n₁ s₁ a₁).node.domain)) (hyi : y ∈ (P201.bl i : Set ℂ))
    (hf : a₁ = [] ↔ a₂ = []) : SameCaller (callerFrom d J r n₁ s₁ a₁) (callerFrom d J r n₂ s₂ a₂) := by
  have hS := hJ.valid false
  obtain ⟨w₁, m₁⟩ := comparison_parity hJ.valid h₁.wall h₁.parity
  obtain ⟨w₂, m₂⟩ := comparison_parity hJ.valid h₂.wall h₂.parity
  obtain ⟨wR, mR⟩ := comparison_parity hJ.valid hR hRp
  have o₁ : Occurs (walls false J) W₁ := ⟨_, w₁⟩
  have o₂ : Occurs (walls false J) W₂ := ⟨_, w₂⟩
  have oR : Occurs (walls false J) R := ⟨_, wR⟩
  have v₁ := valid_of hS o₁
  have v₂ := valid_of hS o₂
  have p₁ := h₁.present
  have p₂ := h₂.present
  rw [node_eq h₁.wall] at hO hy p₁
  rw [node_eq h₂.wall] at hO p₂
  have f₁ := ok_facts hJ o₁ s₁
  have f₂ := ok_facts hJ o₂ s₂
  have hsub₁ := from_domain_le (baseMean W₁ s₁) (sideWindow W₁ s₁) (baseMean W₁ s₁) (baseField J W₁ s₁) a₁
  have hsub₂ := from_domain_le (baseMean W₂ s₂) (sideWindow W₂ s₂) (baseMean W₂ s₂) (baseField J W₂ s₂) a₂
  obtain ⟨z, hz, hzi⟩ := germ_nonempty hy hyi
  have hz₁ : pt z ∈ W₁.side s₁ := by
    have h' : z ∈ points (sideWindow W₁ s₁) := hsub₁ hz
    rw [P209.points_sideWindow v₁ s₁] at h'; exact h'
  have hz₂ : pt z ∈ W₂.side s₂ := by
    have h := hsub₂ (hO.subset ⟨hz, hzi⟩).1
    have h' : z ∈ points (sideWindow W₂ s₂) := h
    rw [P209.points_sideWindow v₂ s₂] at h'; exact h'
  by_cases hl : W₁.loop = W₂.loop
  · have e := hS.2.1 _ _ _ _ w₁ w₂ hl
    have eW : W₁ = W₂ := by rw [e] at w₁; exact Option.some_injective _ (w₁.symm.trans w₂)
    subst eW
    have es : s₁ = s₂ := by
      rcases P209.side_cases s₁ s₂ with h | h
      · exact h.symm
      · rw [h] at hz₂; exact ((P209.sides v₁ s₁).disj.le_bot ⟨hz₁, hz₂⟩).elim
    subst es
    have ea := same_sweep f₁.2 p₁ p₂ hO hy hyi
    subst ea
    refine ⟨?_, ?_, rfl, rfl⟩ <;> rw [node_eq h₁.wall, node_eq h₂.wall]
  · exfalso
    have tR : wallTrace (comparisonWalls J) r = R.loop.trace := by simp [wallTrace, hR]
    have r₁ : W₁ = R ∨ Disjoint R.loop.trace (W₁.side s₁) := h₁.root.imp
      (fun h => Option.some_injective _ (by rw [← h₁.wall, h, hR])) fun h => tR ▸ h
    have r₂ : W₂ = R ∨ Disjoint R.loop.trace (W₂.side s₂) := h₂.root.imp
      (fun h => Option.some_injective _ (by rw [← h₂.wall, h, hR])) fun h => tR ▸ h
    have hcon : ∀ {W : Wall}, Occurs (walls false J) W → ∀ s, IsPreconnected (points (sideWindow W s)) :=
      fun {W} hW s => by
        rcases P220.sideWindow_dirichlet (valid_of hS hW) (hJ.ok W hW).1 s with h | h
        · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
        · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
    have hle : ∀ {W V : Wall}, W.Valid → V.Valid → ∀ {s t}, V.side t ⊆ W.side s → sideWindow V t ≤ sideWindow W s :=
      fun {W V} hW hV {s t} h x hx => by
        have h' : x ∈ points (sideWindow V t) := hx
        show x ∈ points (sideWindow W s)
        rw [P209.points_sideWindow hV t] at h'
        rw [P209.points_sideWindow hW s]; exact h h'
    rcases nested hS o₁ o₂ oR hl r₁ r₂ ⟨_, hz₁, hz₂⟩ with h | h
    · exact two_sweeps f₁.2 f₂.2 (hle v₁ v₂ h) (hcon o₂ s₂) (drawn_miss hJ o₁ o₂ hl h) p₁ p₂ hO hy hyi hf.2
    · exact two_sweeps f₂.2 f₁.2 (hle v₂ v₁ h) (hcon o₁ s₁) (drawn_miss hJ o₂ o₁ (Ne.symm hl) h) p₂ p₁ hO.symm
        (frontier_germ hO hy hyi) hyi hf.1

end CriticalFK.P223
