import CriticalFK.P1641Plan
import CriticalFK.P1651Requests

/-! P1669: the requests of the rebuilt extraction. The clause is brought to rational times and gaps, where it is a countable
combination of Borel conditions on the record (readings `P1651.key` of the finite maps). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1669
open I01 P557 P1641 P1651

/-- The clause with rational codes, on the record. -/
def Coded (P : ℕ → ℝ) (e : Rec) : Prop := ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
  (∃ v, e.2.1.1 (a ++ [i]) = .inr v) →
  ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℚ), 0 < ε ∧ 0 < ε' ∧ 0 < η ∧
    (∀ v, e.2.1.1 a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧
    ∃ N, ∀ j, N ≤ j → FoundKey (P j) (face,ε,ε',rank,rank',t,η) (key a (a ++ [i]) (e.1 j).1)

theorem coded_measurable (P : ℕ → ℝ) : Measurable (Coded P) := by
  have hk (a b : S12.Address) (p : ℝ) (c : RequestCode) (j : ℕ) :
      Measurable fun e : Rec => FoundKey p c (key a b (e.1 j).1) :=
    (key_reader a b (FoundKey p c)).comp (finite_measurable j)
  refine Measurable.forall fun a => Measurable.forall fun i => measurable_const.imp ((exists_node _).imp ?_)
  refine Measurable.exists fun face => Measurable.exists fun ε => Measurable.exists fun ε' => Measurable.exists fun k =>
    Measurable.exists fun k' => Measurable.exists fun t => Measurable.exists fun η => ?_
  refine measurable_const.and (measurable_const.and (measurable_const.and (Measurable.and ?_ ?_)))
  · exact forall_node (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (by fun_prop))) a
  · exact Measurable.exists fun N => Measurable.forall fun j => measurable_const.imp (hk _ _ _ _ _)

theorem Gap3_of : CriticalFK.P1641.Gap3 := by
  intro Ω _ x hx
  have h : ∀ᵐ e ∂lawOf x, Coded x.primary.scale e := by
    refine ae_rebuilt' hx (coded_measurable _) ?_
    filter_upwards [requests_of_surface (κ := .free) hx] with ω hp a i hai hv
    obtain ⟨face,ε,ε',k,k',t,η,h3,h4,h5,h6,hev⟩ := hp a i hai hv
    obtain ⟨t',ht,ht'⟩ := exists_after h6
    obtain ⟨η',hη,hη'⟩ := exists_rat_btwn h5
    refine ⟨face,ε,ε',k,k',t',η',h3,h4,by exact_mod_cast hη,ht',eventually_atTop.1 ?_⟩
    filter_upwards [hev, hx.1.1.1.1.eventually_ge_atTop 1] with j hj h1
    refine (found_key _ _ _ _ _ _ _ _ _ _ _).2 ⟨fun e he =>
      (mul_le_mul_of_nonneg_right hη'.le (by linarith)).trans (hj.1 e he),?_⟩
    obtain ⟨s,e,c,b1,b2,b3,b4,b5,b6⟩ := hj.2
    exact ⟨s,e,c,b1,b2,b3,b4.trans (mul_le_mul_of_nonneg_right ht.le (time_nonneg h1)),b5,b6⟩
  filter_upwards [h] with e h a i hai hv
  obtain ⟨face,ε,ε',k,k',t,η,h3,h4,h5,h6,hev⟩ := h a i hai hv
  exact ⟨face,ε,ε',k,k',t,η,h3,h4,by exact_mod_cast h5,h6,
    (eventually_atTop.2 hev).mono fun j hj => (found_key _ _ _ _ _ _ _ _ _ _ _).1 hj⟩

end CriticalFK.P1669
