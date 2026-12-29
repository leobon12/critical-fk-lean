import CriticalFK.P1599Defs
import CriticalFK.P591Reading

/-! P1639: closed sets read through countably many unions of balls. A reading gives back a closed set; the clauses of an
extraction which speak about limit cells alone are countably many tests of the readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1639
open I01 P591

/-- The closed set with the given places. -/
def cellOf (P : ℕ → Bool) : Set ST1.Sphere := {p | ∀ i, p ∈ ballUnion i → P i = true}

theorem inside_basis {O : Set ST1.Sphere} (hO : IsOpen O) {p : ST1.Sphere} (hp : p ∈ O) :
    ∃ k, p ∈ ballUnion k ∧ closure (ballUnion k) ⊆ O := by
  obtain ⟨V,hV,hVc,hVO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hp)
  obtain ⟨k,hk,hk'⟩ := exists_ballUnion (isCompact_singleton (x := p)) isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hV))
  exact ⟨k,hk rfl,(closure_minimal (hk'.trans interior_subset) hVc).trans hVO⟩

theorem cellOf_closed (P : ℕ → Bool) : IsClosed (cellOf P) := by
  have : cellOf P = ⋂ i, ⋂ (_ : P i = false), (ballUnion i)ᶜ := by
    ext p
    simp only [cellOf, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine forall_congr' fun i => ?_
    cases P i <;> simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => (ballUnion_open i).isClosed_compl

theorem subset_cellOf (C : Set ST1.Sphere) : C ⊆ cellOf (placesOf C) := fun p hp i hi =>
  decide_eq_true ⟨p,hp,hi⟩

/-- The test which a reading of a set satisfies, and which makes it the reading of `cellOf`. -/
def Coherent (P : ℕ → Bool) : Prop :=
  ∀ i, P i = true → ∃ k, closure (ballUnion k) ⊆ ballUnion i ∧
    ∀ F : Finset ℕ, closure (ballUnion k) ⊆ ⋃ l ∈ F, ballUnion l → ∃ l ∈ F, P l = true

theorem coherent_places (C : Set ST1.Sphere) : Coherent (placesOf C) := fun i hi => by
  obtain ⟨p,hp,hpi⟩ : (C ∩ ballUnion i).Nonempty := by simpa [placesOf] using hi
  obtain ⟨k,hk,hk'⟩ := inside_basis (ballUnion_open i) hpi
  refine ⟨k,hk',fun F hF => ?_⟩
  obtain ⟨l,hl,hpl⟩ := mem_iUnion₂.1 (hF (subset_closure hk))
  exact ⟨l,hl,subset_cellOf C hp l hpl⟩

theorem places_cellOf {P : ℕ → Bool} (h : Coherent P) : placesOf (cellOf P) = P := by
  have key : ∀ i, (cellOf P ∩ ballUnion i).Nonempty ↔ P i = true := fun i => by
    refine ⟨fun ⟨p,hp,hi⟩ => hp i hi,fun hi => ?_⟩
    obtain ⟨k,hk,hF⟩ := h i hi
    by_contra hn
    have hcov : closure (ballUnion k) ⊆ ⋃ l : {l // P l = false}, ballUnion l.1 := fun p hp => by
      by_contra hc
      refine hn ⟨p,fun l hl => ?_,hk hp⟩
      by_contra hPl
      exact hc (mem_iUnion.2 ⟨⟨l,by simpa using hPl⟩,hl⟩)
    obtain ⟨t,ht⟩ := isClosed_closure.isCompact.elim_finite_subcover _ (fun l => ballUnion_open _) hcov
    obtain ⟨l,hl,hPl⟩ := hF (t.map ⟨Subtype.val,Subtype.val_injective⟩) (fun p hp => by
      obtain ⟨l,hl,hpl⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion₂.2 ⟨l.1,Finset.mem_map.2 ⟨l,hl,rfl⟩,hpl⟩)
    obtain ⟨⟨l',hl'⟩,-,rfl⟩ := Finset.mem_map.1 hl
    exact absurd hPl (by simp [hl'])
  funext i
  have := key i
  unfold placesOf
  cases h1 : P i <;> simp [this,h1]

/-! Small cells. -/

def SmallTest (ε : ℝ) (P : ℕ → Bool) : Prop :=
  ∀ i k, P i = true → P k = true → ∃ p ∈ ballUnion i, ∃ q ∈ ballUnion k, dist p q < ε

theorem smallTest_places {C : Set ST1.Sphere} {ε : ℝ} (h : ∀ p ∈ C, ∀ q ∈ C, dist p q < ε) :
    SmallTest ε (placesOf C) := fun i k hi hk => by
  obtain ⟨p,hp,hpi⟩ : (C ∩ ballUnion i).Nonempty := by simpa [placesOf] using hi
  obtain ⟨q,hq,hqk⟩ : (C ∩ ballUnion k).Nonempty := by simpa [placesOf] using hk
  exact ⟨p,hpi,q,hqk,h p hp q hq⟩

theorem small_cellOf {P : ℕ → Bool} {ε : ℝ} (h : SmallTest ε P) :
    ∀ p ∈ cellOf P, ∀ q ∈ cellOf P, dist p q ≤ ε := fun p hp q hq => by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨i,hi,hi'⟩ := inside_basis (Metric.isOpen_ball (x := p) (ε := δ / 2)) (Metric.mem_ball_self (half_pos hδ))
  obtain ⟨k,hk,hk'⟩ := inside_basis (Metric.isOpen_ball (x := q) (ε := δ / 2)) (Metric.mem_ball_self (half_pos hδ))
  obtain ⟨u,hu,v,hv,huv⟩ := h i k (hp i hi) (hq k hk)
  have h1 : dist u p < δ / 2 := hi' (subset_closure hu)
  have h2 : dist v q < δ / 2 := hk' (subset_closure hv)
  have h3 := dist_triangle4 p u v q
  rw [dist_comm p u] at h3
  linarith

/-! Cells inside a ball union. -/

def InsideTest (i : ℕ) (P : ℕ → Bool) : Prop := ∀ k, P k = true → (ballUnion k ∩ ballUnion i).Nonempty

theorem insideTest_places {C : Set ST1.Sphere} {i : ℕ} (h : C ⊆ ballUnion i) : InsideTest i (placesOf C) :=
  fun k hk => by
    obtain ⟨p,hp,hpk⟩ : (C ∩ ballUnion k).Nonempty := by simpa [placesOf] using hk
    exact ⟨p,hpk,h hp⟩

theorem inside_cellOf {P : ℕ → Bool} {i : ℕ} (h : InsideTest i P) : cellOf P ⊆ closure (ballUnion i) :=
  fun p hp => mem_closure_iff.2 fun O hO hpO => by
    obtain ⟨k,hk,hk'⟩ := inside_basis hO hpO
    obtain ⟨q,hq,hqi⟩ := h k (hp k hk)
    exact ⟨q,hk' (subset_closure hq),hqi⟩

end CriticalFK.P1639
