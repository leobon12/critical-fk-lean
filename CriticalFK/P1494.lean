import CriticalFK.P1494Match
import CriticalFK.P1352

/-! P1494: **the transfer gap of Lemma 10.16** (pp. 193--196), for the repaired `P1494.Carried`: near and far set are
three stars apart, and the quiet edges of a protected separator are one certificate for all completions. -/
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1486 P579

/-- The first vertex of a side is on the side. -/
theorem origin_trace {n : ℕ+} {M : Decorated n} (t : TutteSide M) : sideOrigin M t ∈ tutteSideTrace M t := by
  cases t with
  | inl t => exact ⟨_, by change barycentric _ 1 = 0; rw [bary_c]; cases t.2 <;> simp, rfl⟩
  | inr q => exact P1352.origin_mem q

theorem tip_slot {n : ℕ+} {M : Decorated n} (T : EmbeddedDisk M) : T.tip ∈ T.slotTrace 0 := by
  cases hd : boundaryDart T.filling.2 0 with
  | some a =>
    rw [slotTrace_of hd]
    have : T.tip = sideOrigin M (T.dart a) := by unfold EmbeddedDisk.tip; rw [hd]; rfl
    rw [this]; exact origin_trace _
  | none => unfold EmbeddedDisk.slotTrace; rw [hd]; rfl

/-- The tested tip is near. -/
theorem tip_near {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
    (ht : TipEnds red e r P y J) : tipAt red y J y.base ∈ nearY red e r P y J := by
  obtain ⟨-, -, -, -, h1, -, -⟩ := ht
  rcases Nat.eq_zero_or_pos (innerCut e r) with h0 | h0
  · rwa [h0, Nat.sub_zero] at h1
  · have h2 : tipAt red y J y.base ∈ (passagePieces red e r P y J).mainGap := by
      refine mem_iUnion₂.2 ⟨y.base, ⟨by omega, by omega⟩, .inl (.inr ?_)⟩
      exact tip_slot _
    exact subset_closure (.inl (.inl (.inl (.inl (.inl h2)))))

theorem GapTransfer_of : CriticalFK.P1494.GapTransfer := by
  intro red e r P y J budget hJ hprot
  obtain ⟨J1, hJ1, j, hv, hcost, hnear, hfar, hstar⟩ := hprot
  obtain rfl : J1 = J := Option.some.inj (hJ1.symm.trans hJ)
  have h := joined_exact hJ
  have hp : 0 < y.main.1 := by obtain ⟨i, -⟩ := h.2.2.2.2; have := i.isLt; omega
  have q : Sep red J1 (nearY red e r P y J1) (farY red e r P y J1) _ _ _ := read_sep J1 hv hnear hfar hstar
  refine ⟨q.apart, fun ht Rr x hx hl => ?_⟩
  obtain ⟨L, L2, Lw, Lc, Ln, LT, Lh⟩ := read_sites J1 hv rfl
  obtain ⟨N0, hN0⟩ : ∃ N0, ∀ d, x d < N0 := by
    obtain ⟨b, hb⟩ := (finite_range x).bddAbove
    exact ⟨b + 1, fun d => Nat.lt_succ_of_le (hb ⟨d, rfl⟩)⟩
  have hbase := q.near (tip_near ht)
  have farS : ∀ t ∈ farY red e r P y J1, decide (t ∈ J1.place ⁻¹' ((Coloured.geometryOf J1 red 1 fun _ => false).candidates j).side) = false :=
    fun t ht => decide_eq_false fun hs => disjoint_left.1 q.far ht (.inl hs)
  obtain ⟨-, -, -, o4, -, -, o5⟩ := id ht
  have hcirc : ((Coloured.geometryOf J1 red 1 fun _ => false).candidates j).circuit = true →
      J1.place ⁻¹' range ((Coloured.geometryOf J1 red 1 fun _ => false).candidates j).boundary ⊆
        J1.place ⁻¹' ((Coloured.geometryOf J1 red 1 fun _ => false).candidates j).realTrace := by
    intro hc
    obtain ⟨-, -, -, -, -, -, -, v4, -, v5, -⟩ := hv
    rw [ite_eq_left hc] at v5
    rw [v4, v5, union_empty]
  refine ⟨cert red e r y J1 (J1.place ⁻¹' ((Coloured.geometryOf J1 red 1 fun _ => false).candidates j).side) L x N0,
    ⟨by simp [cert], ?_⟩, ⟨?_, ?_⟩, ?_, by simp [cert], fun d a z φ σ N F c => match_of h hp q L2 Lc Ln LT Lh hcirc ht hx hN0 c⟩
  · -- every name is listed
    intro k hk
    have hk : ∃ u ∈ L, x u.1 = k := by simpa [S20.SeparatorCertificate.support, cert] using hk
    obtain ⟨u, hu, rfl⟩ := hk
    exact hl _ (q.quiet_dart h (Lh u hu))
  · refine odd_of (a := false) (b := true) ?_ ?_ (by decide)
    · rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.head?_cons, Nat.sub_zero]
      rw [farS _ o4]
    · rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
      simp only [Nat.sub_self, Nat.sub_zero]
      rw [decide_eq_true hbase]
  · refine odd_of (a := true) (b := false) ?_ ?_ (by decide)
    · rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.head?_cons, Nat.add_zero]
      rw [decide_eq_true hbase]
    · rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
      rw [farS _ o5]
  · refine le_trans ?_ hcost
    unfold S20.SeparatorCertificate.cost S19.separatorCost cert
    simp only [List.length_replicate]
    exact_mod_cast Nat.sub_le_sub_right Lw 1

end CriticalFK.P1494
