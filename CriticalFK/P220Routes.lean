import CriticalFK.S11DefsComparison
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N4_3Rep
import Mathlib.Topology.Connected.PathConnected

/-! Actual occurrence routes: empty slots, concatenation, and the zero-cost
connection along one full wall needed for the upper bound in (6.4). -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem curve_start_mem (a : DirectedPortion) : a.start ∈ a.trace :=
  ⟨0, by norm_num [unitInterval], rfl⟩

theorem curve_finish_mem (a : DirectedPortion) : a.finish ∈ a.trace :=
  ⟨1, by norm_num [unitInterval], rfl⟩

theorem route_endpoints {S : S10.WallSystem} {U : Set Sph}
    {x y : WallPoint} {r : List WallArc} (h : IsLocalRoute S U x y r) :
    x.2 ∈ U ∩ wallTrace S x.1 ∧ y.2 ∈ U ∩ wallTrace S y.1 := by
  rcases h with ⟨rfl, rfl, hx⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, _⟩
  · exact ⟨hx, hx⟩
  · have ha' := hi a (List.mem_of_head? ha)
    have hb' := hi b (List.mem_of_getLast? hb)
    rw [← hav, ← has, ← hbv, ← hbf]
    exact ⟨⟨ha'.2 (curve_start_mem a.arc), ha'.1 (curve_start_mem a.arc)⟩,
      ⟨hb'.2 (curve_finish_mem b.arc), hb'.1 (curve_finish_mem b.arc)⟩⟩

theorem localWallDistance_lt_top_iff (S : S10.WallSystem) (U : Set Sph)
    (x y : WallPoint) : localWallDistance S U x y < ⊤ ↔
      ∃ r, IsLocalRoute S U x y r := by
  rw [localWallDistance, ENat.iInf_natCast_lt_top]
  exact nonempty_subtype

theorem localWallDistance_none (S : S10.WallSystem) (U : Set Sph)
    (x y : WallPoint) (h : S y.1 = none) : localWallDistance S U x y = ⊤ := by
  apply eq_top_iff.mpr
  apply le_iInf
  rintro ⟨r, hr⟩
  have hy := (route_endpoints hr).2.2
  simpa [wallTrace, h] using hy

theorem graphDepth_none {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root j : ℕ) (hj : S j = none) : d S root j = ⊤ := by
  rw [hd]
  simp [wallTrace, hj]

theorem route_mono {S : S10.WallSystem} {U V : Set Sph}
    {x y : WallPoint} {r : List WallArc} (hUV : U ⊆ V)
    (h : IsLocalRoute S U x y r) : IsLocalRoute S V x y r := by
  rcases h with ⟨rfl, rfl, hx⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hc⟩
  · exact Or.inl ⟨rfl, rfl, hUV hx.1, hx.2⟩
  · refine Or.inr ⟨a, b, ha, hb, hav, hbv, has, hbf, ?_, hc⟩
    intro c hcr
    exact ⟨(hi c hcr).1, (hi c hcr).2.trans hUV⟩

theorem localWallDistance_mono {S : S10.WallSystem} {U V : Set Sph}
    {x y : WallPoint} (hUV : U ⊆ V) :
    localWallDistance S V x y ≤ localWallDistance S U x y := by
  unfold localWallDistance
  apply le_iInf
  intro r
  exact iInf_le (fun t : {t : List WallArc // IsLocalRoute S V x y t} =>
    (routeCost t.val : ℕ∞)) ⟨r.val, route_mono hUV r.property⟩

theorem chain_append {r t : List WallArc} {a b : WallArc}
    (hr : ArcChain r) (ht : ArcChain t) (ha : r.getLast? = some a)
    (hb : t.head? = some b) (he : a.arc.finish = b.arc.start) : ArcChain (r ++ t) := by
  induction r with
  | nil => simp at ha
  | cons c₀ r ih =>
    cases r with
    | nil =>
      have hca : c₀ = a := by simpa using ha
      subst c₀
      cases t with
      | nil => simp at hb
      | cons c t =>
        have hcb : c = b := by simpa using hb
        subst c
        exact ⟨he, ht⟩
    | cons c r =>
      exact ⟨hr.1, ih hr.2 (by simpa using ha)⟩

theorem cost_append {r t : List WallArc} {a b : WallArc}
    (ha : r.getLast? = some a) (hb : t.head? = some b)
    (hv : a.vertex = b.vertex) : routeCost (r ++ t) = routeCost r + routeCost t := by
  induction r with
  | nil => simp at ha
  | cons c₀ r ih =>
    cases r with
    | nil =>
      have hca : c₀ = a := by simpa using ha
      subst c₀
      cases t with
      | nil => simp at hb
      | cons c t =>
        have hcb : c = b := by simpa using hb
        subst c
        simp [routeCost, hv]
    | cons c r =>
      simpa only [List.cons_append, routeCost, Nat.add_assoc] using
        congrArg ((if c₀.vertex = c.vertex then 0 else 1) + ·)
          (ih (by simpa using ha))

theorem route_append {S : S10.WallSystem} {U : Set Sph}
    {x y z : WallPoint} {r t : List WallArc}
    (hr : IsLocalRoute S U x y r) (ht : IsLocalRoute S U y z t) :
    IsLocalRoute S U x z (r ++ t) ∧ routeCost (r ++ t) = routeCost r + routeCost t := by
  rcases hr with ⟨rfl, rfl, _⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hc⟩
  · simpa [routeCost] using ht
  rcases ht with ⟨rfl, rfl, _⟩ | ⟨c, e, hct, het, hcv, hev, hcs, hef, hj, hd⟩
  · simpa [routeCost] using
      (show IsLocalRoute S U x y r from Or.inr ⟨a,b,ha,hb,hav,hbv,has,hbf,hi,hc⟩)
  refine ⟨Or.inr ⟨a, e, ?_, ?_, hav, hev, has, hef, ?_,
    chain_append hc hd hb hct (hbf.trans hcs.symm)⟩,
    cost_append hb hct (hbv.trans hcv.symm)⟩
  · rw [List.head?_append, ha]; rfl
  · rw [List.getLast?_append, het]; rfl
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hi w hw
    · exact hj w hw

theorem localWallDistance_triangle (S : S10.WallSystem) (U : Set Sph)
    (x y z : WallPoint) : localWallDistance S U x z ≤
      localWallDistance S U x y + localWallDistance S U y z := by
  apply ENat.le_iInf_add_iInf
  intro r t
  have h := route_append r.property t.property
  exact (iInf_le _ ⟨r.val ++ t.val, h.1⟩).trans_eq (by
    rw [h.2, Nat.cast_add])

theorem wall_connection (S : S10.WallSystem) (j : ℕ) (x y : Sph)
    (hx : x ∈ wallTrace S j) (hy : y ∈ wallTrace S j) :
    ∃ a : DirectedPortion, a.start = x ∧ a.finish = y ∧ a.trace ⊆ wallTrace S j := by
  cases hj : S j with
  | none => simp [wallTrace, hj] at hx
  | some W =>
    have hconn : IsPathConnected W.loop.trace :=
      isPathConnected_range (Quot.out W.loop).continuous
    obtain ⟨p, hp⟩ := hconn.joinedIn x (by simpa [wallTrace, hj] using hx)
      y (by simpa [wallTrace, hj] using hy)
    refine ⟨Curve.ofRaw p.toContinuousMap, ?_, ?_, ?_⟩
    · simpa using IGBlueprint.Lib.N4_3Rep.start_ofRaw p.toContinuousMap
    · simpa using IGBlueprint.Lib.N4_3Rep.finish_ofRaw p.toContinuousMap
    · rw [IGBlueprint.Lib.N4_7Dim.trace_ofRaw]
      rintro _ ⟨t, rfl⟩
      simpa [wallTrace, hj] using hp t

theorem fullWallDistance_zero (S : S10.WallSystem) (j : ℕ) (x y : Sph)
    (hx : x ∈ wallTrace S j) (hy : y ∈ wallTrace S j) :
    localWallDistance S univ (j, x) (j, y) = 0 := by
  obtain ⟨a, ha, hb, hc⟩ := wall_connection S j x y hx hy
  apply le_antisymm _ zero_le
  let b : WallArc := ⟨j, a⟩
  have hr : IsLocalRoute S univ (j, x) (j, y) [b] :=
    Or.inr ⟨b, b, rfl, rfl, rfl, rfl, ha, hb,
      by simpa [b, WallArc.In] using hc, trivial⟩
  exact (iInf_le _ ⟨[b], hr⟩).trans_eq (by simp [routeCost])

end CriticalFK.P220
