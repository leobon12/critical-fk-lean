import CriticalFK.P201Window
import CriticalFK.P598Copies
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! P1898: names of the members of a countable family of open sets by rational balls. The item of an open set D in a window V is the set of the rational balls in V
which lie in D, with a kind. The name of an item is the least code (a finite list of balls with "inside" or "not inside", and a kind) which this item satisfies and no other
item of the family does. It depends on the family and the item only, so it does not change under a similarity or from one copy to another. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1898

/-! ### Items and codes -/

abbrev Item := Set ℕ × Fin 3
abbrev Code := List (ℕ × Bool) × Fin 3

/-- The item y satisfies the code number e. -/
def Sat (e : ℕ) (y : Item) : Prop :=
  ∃ c : Code, Encodable.decode e = some c ∧ y.2 = c.2 ∧ ∀ p ∈ c.1, (p.1 ∈ y.1 ↔ p.2 = true)

/-- The code e separates y from the other members of S. -/
def Sep (S : Set Item) (y : Item) (e : ℕ) : Prop := Sat e y ∧ ∀ y' ∈ S, Sat e y' → y' = y

def nameOf (S : Set Item) (y : Item) : ℕ := P598.least (Sep S y)

theorem nameOf_inj {S : Set Item} {y y' : Item} (h : ∃ e, Sep S y e) (h' : ∃ e, Sep S y' e) (hy : y ∈ S)
    (e : nameOf S y = nameOf S y') : y = y' := by
  have a : Sep S y (nameOf S y) := P598.least_spec h
  have b : Sep S y' (nameOf S y') := P598.least_spec h'
  exact b.2 y hy (e ▸ a.1)

/-- If only finitely many members of S contain the ball i₀ of y, some code separates y. -/
theorem exists_sep {S : Set Item} {y : Item} {i₀ : ℕ} (hi : i₀ ∈ y.1) (hf : {y' ∈ S | i₀ ∈ y'.1}.Finite) : ∃ e, Sep S y e := by
  let j : Item → ℕ := fun y' => if h : ∃ i, ¬(i ∈ y'.1 ↔ i ∈ y.1) then h.choose else i₀
  let c : Code := ((i₀,true) :: hf.toFinset.toList.map fun y' => (j y',decide (j y' ∈ y.1)),y.2)
  refine ⟨Encodable.encode c,⟨c,Encodable.encodek c,rfl,fun p hp => ?_⟩,fun y' hy' ⟨c',h1,h2,h3⟩ => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · simp [hi]
    · obtain ⟨z,-,rfl⟩ := List.mem_map.1 hp
      simp
  · obtain rfl : c = c' := by rw [Encodable.encodek] at h1; exact Option.some_injective _ h1
    have h4 : i₀ ∈ y'.1 := (h3 (i₀,true) List.mem_cons_self).2 rfl
    have h5 := h3 (j y',decide (j y' ∈ y.1)) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨y',by simpa using ⟨hy',h4⟩,rfl⟩))
    have h6 : ¬∃ i, ¬(i ∈ y'.1 ↔ i ∈ y.1) := fun h => by
      have e : j y' = h.choose := dite_eq_left h
      rw [e] at h5
      exact h.choose_spec (h5.trans (by simp))
    exact Prod.ext (Set.ext fun i => not_not.1 (not_exists.1 h6 i)) h2

/-! ### Measurability -/

section Meas
variable {X : Type*} [MeasurableSpace X]

theorem sat_meas {t : X → Item} (h1 : ∀ i, Measurable fun x => i ∈ (t x).1) (h2 : ∀ κ, Measurable fun x => (t x).2 = κ) (e : ℕ) :
    Measurable fun x => Sat e (t x) := by
  refine Measurable.exists fun c => measurable_const.and ((h2 _).and ?_)
  exact Measurable.forall fun p => measurable_const.imp ((h1 _).iff measurable_const)

theorem eq_meas {t t' : X → Item} (h1 : ∀ i, Measurable fun x => i ∈ (t x).1) (h2 : ∀ κ, Measurable fun x => (t x).2 = κ)
    (h1' : ∀ i, Measurable fun x => i ∈ (t' x).1) (h2' : ∀ κ, Measurable fun x => (t' x).2 = κ) : Measurable fun x => t x = t' x := by
  have e : (fun x => t x = t' x) = fun x => (∀ i, i ∈ (t x).1 ↔ i ∈ (t' x).1) ∧ ∀ κ, (t x).2 = κ ↔ (t' x).2 = κ := by
    funext x
    refine propext ⟨fun h => by simp [h],fun h => Prod.ext (Set.ext h.1) ((h.2 _).2 rfl)⟩
  rw [e]
  exact (Measurable.forall fun i => (h1 i).iff (h1' i)).and (Measurable.forall fun κ => (h2 κ).iff (h2' κ))

/-- The names of a sequence of random items, among those with the properties p and q. -/
theorem name_meas {p : X → ℕ → Prop} {t : X → ℕ → Item} {q : Set ℕ → Prop} (hp : ∀ m, Measurable fun x => p x m)
    (hq : ∀ m, Measurable fun x => q (t x m).1) (h1 : ∀ m i, Measurable fun x => i ∈ (t x m).1) (h2 : ∀ m κ, Measurable fun x => (t x m).2 = κ) (n : ℕ) :
    Measurable fun x => if p x n then nameOf {y | ∃ m, p x m ∧ q (t x m).1 ∧ y = t x m} (t x n) else 0 := by
  refine Measurable.ite (measurableSet_setOfPred.2 (hp n)) (P598.measurable_least fun e => measurableSet_setOfPred.2 ?_) measurable_const
  refine (sat_meas (h1 n) (h2 n) e).and ?_
  have e' : (fun x => ∀ y' ∈ {y | ∃ m, p x m ∧ q (t x m).1 ∧ y = t x m}, Sat e y' → y' = t x n) =
      fun x => ∀ m, p x m → q (t x m).1 → Sat e (t x m) → t x m = t x n := by
    funext x
    exact propext ⟨fun h m a b => h _ ⟨m,a,b,rfl⟩,fun h _ ⟨m,a,b,c⟩ => c ▸ h m a b⟩
  rw [e']
  exact Measurable.forall fun m => (hp m).imp ((hq m).imp ((sat_meas (h1 m) (h2 m) e).imp (eq_meas (h1 m) (h2 m) (h1 n) (h2 n))))

end Meas

/-! ### Traces of open sets -/

/-- Closed rational balls. -/
def cb (i : ℕ) : Set ℂ := closure (P201.bl i : Set ℂ)

theorem cb_compact (i : ℕ) : IsCompact (cb i) := by
  unfold cb P201.bl
  exact Metric.isBounded_ball.isCompact_closure
theorem cb_conn (i : ℕ) : IsPreconnected (cb i) := (P201.bl_conn i).closure
theorem bl_nonempty (i : ℕ) : (P201.bl i : Set ℂ).Nonempty := ⟨_,P201.ctr_mem i⟩
theorem cb_nonempty (i : ℕ) : (cb i).Nonempty := (bl_nonempty i).mono subset_closure
theorem cb_nontrivial (i : ℕ) : (cb i).Nontrivial := by
  have h : (P201.bl i : Set ℂ).Infinite := infinite_of_mem_nhds (P201.ctr i) ((P201.bl i).isOpen.mem_nhds (P201.ctr_mem i))
  exact h.nontrivial.mono subset_closure

theorem exists_cb {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : ∃ i, z ∈ (P201.bl i : Set ℂ) ∧ cb i ⊆ O := by
  obtain ⟨ε,h0,h⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨i,h1,h2⟩ := P201.exists_bl Metric.isOpen_ball (Metric.mem_ball_self (x := z) (half_pos h0))
  refine ⟨i,h1,(closure_mono h2).trans (Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (half_lt_self h0)).trans h))⟩

variable (θ : ℂ ≃ₜ ℂ)

/-- The balls of V whose image lies in D. -/
def tr (V D : Set ℂ) : Set ℕ := {i | cb i ⊆ V ∧ θ '' cb i ⊆ D}

/-- D ends inside V, read from the balls. -/
def Cut (V : Set ℂ) (x : Set ℕ) : Prop := ∃ i, cb i ⊆ V ∧ i ∉ x ∧ ∃ j ∈ x, cb j ⊆ cb i

theorem cut_meets {V D : Set ℂ} (h : Cut V (tr θ V D)) : (frontier D ∩ θ '' V).Nonempty ∧ (D ∩ θ '' V).Nonempty := by
  obtain ⟨i,h1,h2,j,h3,h4⟩ := h
  obtain ⟨v,hv⟩ := cb_nonempty j
  have a : θ v ∈ D := h3.2 ⟨v,hv,rfl⟩
  refine ⟨?_,_,a,v,h1 (h4 hv),rfl⟩
  have c : IsPreconnected (θ '' cb i) := (cb_conn i).image _ θ.continuous.continuousOn
  obtain ⟨w,hw,hwD⟩ : ∃ w ∈ θ '' cb i, w ∉ D := not_subset.1 fun hs => h2 ⟨h1,hs⟩
  by_contra hn
  have hd : Disjoint (θ '' cb i) (frontier D) := disjoint_left.2 fun x hx hf => hn ⟨x,hf,image_mono h1 hx⟩
  have hsub : θ '' cb i ⊆ interior D ∪ (closure D)ᶜ := fun x hx => by
    by_cases hc : x ∈ closure D
    · exact Or.inl (by_contra fun h => disjoint_left.1 hd hx ⟨hc,h⟩)
    · exact Or.inr hc
  obtain ⟨x,-,h5,h6⟩ := c _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨θ v,⟨v,h4 hv,rfl⟩,(hsub ⟨v,h4 hv,rfl⟩).resolve_right fun h => h (subset_closure a)⟩
    ⟨w,hw,(hsub hw).resolve_left fun h => hwD (interior_subset h)⟩
  exact h6 (subset_closure (interior_subset h5))

theorem cut_of {V D : Set ℂ} (hV : IsOpen V) (hD : IsOpen D) (h : (frontier D ∩ θ '' V).Nonempty) : Cut V (tr θ V D) := by
  obtain ⟨_,hy,v,hv,rfl⟩ := h
  obtain ⟨i,h1,h2⟩ := exists_cb hV hv
  have hn : θ v ∉ D := fun h => (hD.frontier_eq ▸ hy).2 h
  have ho : IsOpen (θ '' (P201.bl i : Set ℂ)) := θ.isOpenMap _ (P201.bl i).isOpen
  obtain ⟨_,⟨u,hu,rfl⟩,huD⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ ho ⟨v,h1,rfl⟩
  obtain ⟨j,-,h4⟩ := exists_cb ((P201.bl i).isOpen.inter (hD.preimage θ.continuous)) (z := u) ⟨hu,huD⟩
  have h5 : cb j ⊆ cb i := fun x hx => subset_closure (h4 hx).1
  exact ⟨i,h2,fun h => hn (h.2 ⟨v,subset_closure h1,rfl⟩),j,⟨h5.trans h2,by rintro _ ⟨x,hx,rfl⟩; exact (h4 hx).2⟩,h5⟩

/-- The trace determines the part in the window. -/
theorem tr_eq {V D D' : Set ℂ} (hV : IsOpen V) (hD : IsOpen D) (hD' : IsOpen D') (h : tr θ V D = tr θ V D') : D ∩ θ '' V = D' ∩ θ '' V := by
  have key : ∀ {D D' : Set ℂ}, IsOpen D → tr θ V D = tr θ V D' → D ∩ θ '' V ⊆ D' ∩ θ '' V := by
    rintro D D' hD h _ ⟨h1,v,hv,rfl⟩
    obtain ⟨i,h2,h3⟩ := exists_cb (hV.inter (hD.preimage θ.continuous)) (z := v) ⟨hv,h1⟩
    have h4 : i ∈ tr θ V D := ⟨fun x hx => (h3 hx).1,by rintro _ ⟨x,hx,rfl⟩; exact (h3 hx).2⟩
    exact ⟨(h ▸ h4 : i ∈ tr θ V D').2 ⟨v,subset_closure h2,rfl⟩,v,hv,rfl⟩
  exact (key hD h).antisymm (key hD' h.symm)

theorem tr_congr {V D D' O : Set ℂ} (hO : θ '' V ⊆ O) (h : D ∩ O = D' ∩ O) : tr θ V D = tr θ V D' := by
  ext i
  refine and_congr_right fun hi => ?_
  have h1 : θ '' cb i ⊆ O := (image_mono hi).trans hO
  have h2 : ∀ {D : Set ℂ}, θ '' cb i ⊆ D ↔ θ '' cb i ⊆ D ∩ O := fun {D} => ⟨fun h => subset_inter h h1,fun h => h.trans inter_subset_left⟩
  rw [h2, h, ← h2]

/-- Traces after a similarity. -/
theorem tr_image (V D : Set ℂ) : tr θ V (θ '' D) = tr (Homeomorph.refl ℂ) V D := by
  ext i
  refine and_congr_right fun _ => ?_
  rw [image_subset_image_iff θ.injective]
  simp

theorem cb_ediam (i : ℕ) : 0 < Metric.ediam (θ '' cb i) := Metric.ediam_pos_iff.2 ((cb_nontrivial i).image θ.injective)

end CriticalFK.P1898
