import CriticalFK.P2041Rim
import CriticalFK.P2006Defs

/-! P2041, part 5: **two explorations.** Where two mates meet at a point x of O, two routes of their callers with the same way in O (`P2006.SameWay`) pass x alike and go on beyond x alike
(`leaves_two`, `beyond_two`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open K13 (Data)
open P1552 P1553
open P2006 (SameWay)

theorem look_symm {O : Window} {D E : Data} {n m : ℕ} (h : Look O D n E m) : Look O E m D n :=
  ⟨h.1.symm, fun hh => by obtain ⟨a,b,c,d⟩ := h.2 hh.symm; exact ⟨a.symm,b.symm,c.symm,d.symm⟩⟩

theorem meet_symm {P O : Window} {D E : Data} {V V' : Visits} {n j m k : ℕ} {u r γ ρ : ℝ≥0} (h : Meet P O D V n j u r E V' m k γ ρ) : Meet P O E V' m k γ ρ D V n j u r :=
  ⟨⟨h.mates.right,h.mates.left,look_symm h.mates.look,h.mates.alive',h.mates.alive,h.mates.point.symm,h.mates.point ▸ h.mates.inside,fun x hx y hy => by
    rw [← h.mates.point]; exact (h.mates.past x hx y hy).symm⟩,h.lt',h.lt,h.point.symm,h.point ▸ h.inside⟩

theorem way_symm {O : Window} {D E : Data} {n i m i' : ℕ} (h : SameWay O D n i E m i') : SameWay O E m i' D n i := fun x hx y hy => (h x hx y hy).symm

theorem route_iff {D : Data} {n j : ℕ} {x : Sph} : x ∈ route D n j ↔ Before D n j x x :=
  ⟨fun ⟨q,h1,h2⟩ => ⟨q,q,le_rfl,h1,h2,h2⟩,fun ⟨_,q,_,h1,_,h2⟩ => ⟨q,h1,h2⟩⟩

variable {w w' : Full} {V V' : Visits} {P O : Window} {n j m k i i' : ℕ} {u r γ ρ : ℝ≥0}

theorem way_before (H : One w V) (H' : One w' V') (hn : Visited V n) (hm : Visited V' m) (h : SameWay O w.2 n i w'.2 m i') {x y : Sph} (hx : x ∈ onSphere O) (hy : y ∈ onSphere O) :
    Before w.2 n i x y ↔ Before w'.2 m i' x y :=
  ((H.good.level.line n hn i x y).trans (h x hx y hy)).trans (H'.good.level.line m hm i' x y).symm

theorem pass_two (H : One w V) (H' : One w' V') (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h : SameWay O w.2 n i w'.2 m i') :
    track w.2 n j u ∈ route w.2 n i ↔ track w'.2 m k γ ∈ route w'.2 m i' := by
  rw [← M.point, route_iff, route_iff]
  exact way_before H H' M.mates.left M.mates.right h (hPO M.inside) (hPO M.inside)

/-- A point of O which the first mate visits after x and before the end is visited by the second after x. -/
theorem later_two (H : One w V) (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (hi' : InjOn (track w'.2 m k) {u | (u : ℝ≥0∞) < life w'.2 m k})
    {q : ℝ≥0} (h1 : u < q) (h2 : q ≤ r) (hO : track w.2 n j q ∈ onSphere O) : ∃ γ' > γ, γ' ≤ ρ ∧ track w'.2 m k γ' = track w.2 n j q := by
  have hr := M.mates.alive
  have hq : (q : ℝ≥0∞) < life w.2 n j := lt_of_le_of_lt (by exact_mod_cast h2) hr
  have hu : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast h1) hq
  obtain ⟨⟨g,g',a1,a2,a3,a4⟩,e,e',b1,b2,b3,b4⟩ := (M.mates.past _ (hPO M.inside) _ hO).1 ⟨⟨u,q,h1.le,hq,rfl,rfl⟩,q,r,h2,hr,rfl,rfl⟩
  have hγ : (γ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast M.lt') M.mates.alive'
  obtain rfl := hi' (lt_of_le_of_lt (by exact_mod_cast a1) a2) hγ (a3.trans M.point)
  obtain rfl := hi' (lt_of_le_of_lt (by exact_mod_cast b1) b2) a2 (b3.trans a4.symm)
  obtain rfl := hi' b2 M.mates.alive' (b4.trans M.mates.point)
  refine ⟨e,lt_of_le_of_ne a1 fun h => ?_,b1,a4⟩
  subst h
  exact h1.ne (H.good.level.inj n M.mates.left j hu hq (M.point.trans (a3.symm.trans (a4.trans rfl)|>.trans rfl |> fun h => by rw [← h, a3])))

theorem beyond_one (H : One w V) (H' : One w' V') (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h : SameWay O w.2 n i w'.2 m i')
    (hb : Beyond w.2 n j u i) : Beyond w'.2 m k γ i' := by
  have hn := M.mates.left
  have hu : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast M.lt) M.mates.alive
  obtain ⟨a,ha⟩ := id hn
  obtain ⟨f,S⟩ := exists_sep (H.g1 n (ha ▸ P1991.tour_met H.good.tour.1 a))
  change Sep w.2 n f at S
  obtain ⟨q₀,h1,h2,h3⟩ := hb
  obtain ⟨s,h4,-,h5⟩ := goes_on (H.good.level.cont n hn j) hu (hPO M.inside)
  set q := min (min q₀ s) r with hq
  have g1 : u < q := lt_min (lt_min h1 h4) M.lt
  have g2 : q ≤ q₀ := (min_le_left _ _).trans (min_le_left _ _)
  have g3 : q ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hql : (q : ℝ≥0∞) < life w.2 n j := lt_of_le_of_lt (by exact_mod_cast g2) h2
  have hO := h5 q ⟨g1.le,g3⟩
  have hi : track w.2 n j q ∈ route w.2 n i := (mem_route H hn S hql).2 (((mem_route H hn S h2).1 h3).imp id g2.trans)
  obtain ⟨γ',k1,k2,k3⟩ := later_two H hPO M (H'.good.level.inj m M.mates.right k) g1 (min_le_right _ _) hO
  refine ⟨γ',k1,lt_of_le_of_lt (by exact_mod_cast k2) M.mates.alive',?_⟩
  rw [k3, route_iff]
  exact (way_before H H' hn M.mates.right h hO hO).1 (route_iff.1 hi)

theorem beyond_two (H : One w V) (H' : One w' V') (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h : SameWay O w.2 n i w'.2 m i') :
    Beyond w.2 n j u i ↔ Beyond w'.2 m k γ i' := ⟨beyond_one H H' hPO M h,beyond_one H' H hPO (meet_symm M) (way_symm h)⟩

theorem leaves_two (H : One w V) (H' : One w' V') (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h : SameWay O w.2 n i w'.2 m i') :
    Leaves w.2 n j u i ↔ Leaves w'.2 m k γ i' := and_congr (pass_two H H' hPO M h) (not_congr (beyond_two H H' hPO M h))

/-- Both mates begin at x, or none. -/
theorem zero_one (H' : One w' V') (H : One w V) (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (hu : u = 0) : γ = 0 := by
  by_contra h0
  have hγ : (γ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast M.lt') M.mates.alive'
  have hu' : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast M.lt) M.mates.alive
  have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life w'.2 m k} := isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 : ∀ᶠ y in 𝓝[<] γ, track w'.2 m k y ∈ onSphere O := mem_nhdsWithin_of_mem_nhds
    (((H'.good.level.cont m M.mates.right k).continuousAt (ho.mem_nhds hγ)).preimage_mem_nhds ((P202.isOpen_onSphere O).mem_nhds (M.point ▸ hPO M.inside)))
  have : (𝓝[<] γ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.2 h0⟩
  obtain ⟨y,hyO,hy⟩ := (h1.and self_mem_nhdsWithin).exists
  have hy : y < γ := hy
  have hyl : (y : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast hy) hγ
  obtain ⟨⟨x1,x2,a1,a2,a3,a4⟩,-⟩ := (M.mates.past _ hyO _ (hPO M.inside)).2 ⟨⟨y,γ,hy.le,hγ,rfl,M.point.symm⟩,γ,ρ,M.lt'.le,M.mates.alive',M.point.symm,M.mates.point.symm⟩
  obtain rfl := H.good.level.inj n M.mates.left j a2 hu' a4
  rw [hu] at a1
  obtain rfl := le_antisymm a1 zero_le
  rw [← hu] at a3
  exact hy.ne (H'.good.level.inj m M.mates.right k hyl hγ (a3.symm.trans M.point))

end CriticalFK.P2041
