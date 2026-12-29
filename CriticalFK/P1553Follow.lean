import CriticalFK.P1553Trans
import CriticalFK.P1553Labels

/-! P1553: tools for the end of a branch, and what one mate up to the end gives (`Follow`; proved in `P1553Tail`, used in `P1553Partner`).
No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552
open K13 (Data)
open P598 (SameChild kid)

/-- A continuous curve in O at a positive time was in O a little earlier. -/
theorem just_before {f : ℝ≥0 → Sph} {L : ℝ≥0∞} (hf : ContinuousOn f {u | (u : ℝ≥0∞) < L}) {x : ℝ≥0} (hx : (x : ℝ≥0∞) < L) {O : Window}
    (h : f x ∈ onSphere O) (h0 : x ≠ 0) : ∃ y < x, f y ∈ onSphere O := by
  have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < L} := isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 : ∀ᶠ y in 𝓝[<] x, f y ∈ onSphere O := mem_nhdsWithin_of_mem_nhds
    ((hf.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds ((P202.isOpen_onSphere O).mem_nhds h))
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.2 h0⟩
  obtain ⟨y,hy,hy'⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨y,hy',hy⟩

theorem shift_tendsto (u H : ℝ≥0) : Tendsto (fun h : ℝ≥0 => u + h) (𝓝[<] H) (𝓝[<] (u + H)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto H).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hh => (add_lt_add_iff_left u).2 hh⟩

theorem piece_in {D : Data} {n j : ℕ} {u x : ℝ≥0} {σ : S07.Side} (h : u < x) (hx : (x : ℝ≥0∞) < life D n j) (hj : P1552.jump D n j σ x ≠ 0) :
    closure (piece D n j σ x) ⊆ remnant D n j u :=
  closure_mono (subset_biUnion_of_mem (s := {i : ℝ≥0 × S07.Side | u < i.1 ∧ (i.1 : ℝ≥0∞) < life D n j ∧ P1552.jump D n j i.2 i.1 ≠ 0})
    (u := fun i => piece D n j i.2 i.1) (show (x,σ) ∈ _ from ⟨h,hx,hj⟩))

/-- If a branch follows a curve which runs to a target of the same caller, it ends there. -/
theorem ends_there {w' : Full} {V' : Visits} (hL : Level w' V') (hF : Finish w' V') {m κ : ℕ} (hm : Visited V' m) {f : ℝ≥0 → Sph} {γ H : ℝ≥0} (hH : 0 < H)
    {k : ℕ} (hf : Tendsto f (𝓝[<] H) (𝓝 (aim w'.2 m k))) (h : ∀ x < H, ((γ + x : ℝ≥0) : ℝ≥0∞) < life w'.2 m κ ∧ track w'.2 m κ (γ + x) = f x) :
    life w'.2 m κ = ((γ + H : ℝ≥0) : ℝ≥0∞) ∧ aim w'.2 m κ = aim w'.2 m k := by
  have hne : (𝓝[<] H).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hH⟩
  have he : (fun x => track w'.2 m κ (γ + x)) =ᶠ[𝓝[<] H] f := eventually_nhdsWithin_of_forall fun x hx => (h x hx).2
  have hlim : Tendsto (fun x => track w'.2 m κ (γ + x)) (𝓝[<] H) (𝓝 (aim w'.2 m k)) := hf.congr' he.symm
  have e : life w'.2 m κ = ((γ + H : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (ENNReal.le_of_forall_nnreal_lt fun r hr => ?_)
    · have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life w'.2 m κ} := isOpen_lt ENNReal.continuous_coe continuous_const
      have hc := ((hL.cont m hm κ).continuousAt (ho.mem_nhds hlt)).tendsto.comp ((shift_tendsto γ H).mono_right nhdsWithin_le_nhds)
      exact hF.avoids m hm κ k _ hlt (tendsto_nhds_unique hc hlim)
    · have hr' : r < γ + H := by exact_mod_cast hr
      rcases le_total γ r with hl | hl
      · obtain ⟨x,rfl⟩ := exists_add_of_le hl
        exact (h x ((add_lt_add_iff_left _).1 hr')).1.le
      · exact (lt_of_le_of_lt (by exact_mod_cast hl.trans le_self_add) (h 0 hH).1).le
  refine ⟨e,?_⟩
  have ha := hF.arrives m hm κ
  rw [e, ENNReal.toNNReal_coe] at ha
  exact tendsto_nhds_unique (ha.comp (shift_tendsto γ H)) hlim

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

/-- The branch (n,j) from u₀ on is the branch (m,k) from γ₀ on, for the time H which is left, and the address b follows it. -/
structure Follow (P O : Window) (w : Full) (V : Visits) (n j : ℕ) (u₀ : ℝ≥0) (w' : Full) (V' : Visits) (m k : ℕ) (γ₀ H : ℝ≥0) (b : S12.Address) : Prop where
  pos : 0 < H
  life : P1552.life w.2 n j = ((u₀ + H : ℝ≥0) : ℝ≥0∞)
  right : Visited V' m
  look : Look O w.2 n w'.2 m
  aim : aim w.2 n j = P1553.aim w'.2 m k
  targets : ∀ i, P598.localTarget w.2.1 n P i = P598.localTarget w'.2.1 m P i
  run : ∀ x < H, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < P1552.life w'.2 m k ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x)
  meet : ∀ x < H, ∃ r ρ, Meet P O w.2 V n j (u₀ + x) r w'.2 V' m k (γ₀ + x) ρ
  incr : ∀ σ, ∀ x < H, side w.2 n j σ (u₀ + x) - side w.2 n j σ u₀ = side w'.2 m k σ (γ₀ + x) - side w'.2 m k σ γ₀
  covers : ∀ x < H, Covers w'.2 V' m k (γ₀ + x) b
  zero : u₀ = 0 ↔ γ₀ = 0

/-- What the address a from the time s on has in common with an address b of the other copy from the time γ on. -/
structure Partner (P O : Window) (w : Full) (V : Visits) (a : S12.Address) (u : ℝ≥0) (w' : Full) (V' : Visits) (b : S12.Address) (γ : ℝ≥0) : Prop where
  start : (V' b).start ≤ γ
  both : Together P O w.2 V (V a).caller (V a).goal u w'.2 V' (V' b).caller (V' b).goal γ
  begins : (V a).start = u ↔ (V' b).start = γ
  positive : (V a).positive = (V' b).positive
  up : (V a).up = (V' b).up
  zero : u = 0 ↔ γ = 0
  fwd : ∀ (x : ℝ≥0) σ i, 0 < x → (V a).Cut w.2.1 i (u + x,σ) → ∃ i', (V' b).Cut w'.2.1 i' (γ + x,σ) ∧ SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i')
  bwd : ∀ (x : ℝ≥0) σ i', 0 < x → (V' b).Cut w'.2.1 i' (γ + x,σ) → ∃ i, (V a).Cut w.2.1 i (u + x,σ) ∧ SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i')

end Two

end CriticalFK.P1553
