import CriticalFK.P2180Common
import CriticalFK.P1647Last

/-! P2180: what a passage creates: slots with the numbers 1, ..., m on each side, and perhaps the active one with the number 0; m over the scale converges (`source_full`, for the blocks of one surface: `sources`). Pieces which are neither passages nor slices create nothing. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2180
open I01 S08 P1548 P2153 P965 P1645 P1647
open K13 (Data IsExploration)

section Sample
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

theorem Tame.lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} (h : Tame P y) : ∃ l, Lim P y l := by
  rcases h with ⟨c,hc⟩ | ⟨c,-,hc⟩
  · exact ⟨0,(hP.const_div_atTop (c : ℝ)).congr' (hc.mono fun j hj => by rw [← hj])⟩
  · exact ⟨c,hc⟩

/-- **The labels created by a passage** on one side. -/
theorem source_full (Z : Setting p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {k : ℕ} (hk : k < 2) :
    ∃ L, Full p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i,true,k)) L := by
  have hP := Z.ready.base.scale
  obtain ⟨s0,hs⟩ : ∃ s0, ∀ x P, chartInterface x P h m (i,true,k) = newLabels x P h m n t u s0 := by
    have e : ∀ x P, chartInterface x P h m (i,true,k) = ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => [])[k]?).getD [] := fun x P => by rw [interface_eq x P hi]; rfl
    refine ⟨if k = 0 then .left else .right,fun x P => ?_⟩
    rw [e, newLabels]
    interval_cases k <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl
  simp only [hs]
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have T := typ_of Z
  have hn : P1514.Named (mosaicRequests h) n := P1514.named_of_occurs (P1514.occurs_of hi (by rintro ⟨_,_,h⟩; cases h))
  let M : ℕ → ℤ := fun j => (sideLen (p.finite j ω) n (stp p ω h m n u j) s0 : ℤ) - low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s0
  have kM : KK p ω h m n M := (cls Z n).sub (seen_len cu s0) (Seen.low (s := s0) ct cu)
  obtain ⟨L,hL⟩ := Tame.lim hP (Z.tame n _ kM)
  have G : ∀ᶠ j in atTop, (∀ d : ℕ, 0 < d → ((∃ v, (v,d) ∈ newLabels (p.finite j ω) (p.scale j) h m n t u s0) ↔ (d : ℤ) ≤ M j)) ∧ 0 ≤ M j := by
    filter_upwards [P1514.sit_ev T, Z.legal.at hi] with j S hv
    obtain ⟨c,h1⟩ := S.caller hn
    obtain ⟨l,e,_,-,he,-⟩ := S.flag n hn .zero trivial
    have h2 := List.length_pos_of_mem (List.mem_of_getElem? he)
    obtain ⟨z,h3⟩ : ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z := Option.isSome_iff_exists.1 hv.2.1
    obtain ⟨w,h4⟩ : ∃ w, mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w := Option.isSome_iff_exists.1 hv.2.2.1
    have h5 : stp p ω h m n t j < stp p ω h m n u j := hv.2.2.2.2.2.1
    have key := (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.1 s0
    have hle : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s0 ≤ sideLen (p.finite j ω) n (stp p ω h m n u j) s0 := Nat.sInf_le ⟨_,h5.le,le_rfl,rfl⟩
    refine ⟨fun d hd => ?_,by simp only [M]; omega⟩
    constructor
    · rintro ⟨v,hv⟩
      have hv' := hv
      rw [newLabels_eq h3 h4, List.mem_filter, mem_sideLabels] at hv'
      rcases hv'.1 with ⟨h,-⟩ | ⟨r,r1,r2⟩
      · omega
      · obtain ⟨-,q1,q2,q3⟩ := (key r d).1 ⟨r,v,d,rfl,rfl,r2,hv⟩
        simp only [M]; exact (show (d : ℤ) ≤ _ by omega)
    · intro hd'
      simp only [M] at hd'
      obtain ⟨-,v,e,-,he,-,hv⟩ := (key ((sideLen (p.finite j ω) n (stp p ω h m n u j) s0 : ℤ) - d) d).2 ⟨rfl,show (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s0 : ℤ) ≤ _ by omega,by show _ < (sideLen (p.finite j ω) n (stp p ω h m n u j) s0 : ℤ); omega,by show _ = (sideLen (p.finite j ω) n (stp p ω h m n u j) s0 : ℤ) + _; ring⟩
      obtain rfl : e = d := by exact_mod_cast he
      exact ⟨v,hv⟩
  have sorted : ∀ j, (newLabels (p.finite j ω) (p.scale j) h m n t u s0).Pairwise fun a b => a.2 < b.2 := fun j => source_sorted _ _ _ _ _
  have hm' : Tendsto (fun j => ((M j).toNat : ℝ) / p.scale j) atTop (𝓝 L) := by
    refine (show Tendsto _ _ _ from hL).congr' (G.mono fun j hj => ?_)
    dsimp only
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hj.2]
  refine ⟨L,sorted,?_,fun j => (M j).toNat,hm',G.mono fun j hj d hd => by rw [hj.1 d hd]; have := hj.2; dsimp only; omega⟩
  have up : Tendsto (fun j => ((M j).toNat : ℝ) / p.scale j + 1 / p.scale j) atTop (𝓝 L) := by simpa using hm'.add (hP.const_div_atTop (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm' up ?_ ?_
  · filter_upwards [G, hP.eventually_gt_atTop 0] with j hj h0
    refine div_le_div_of_nonneg_right ?_ h0.le
    have : List.range' 1 (M j).toNat ⊆ (newLabels (p.finite j ω) (p.scale j) h m n t u s0).map Prod.snd := fun d hd => by
      rw [List.mem_range'_1] at hd
      obtain ⟨v,hv⟩ := (hj.1 d (by omega)).2 (by omega)
      exact List.mem_map.2 ⟨_,hv,rfl⟩
    have := (List.subperm_of_subset List.nodup_range' this).length_le
    rw [List.length_range', List.length_map] at this
    exact_mod_cast this
  · filter_upwards [G, hP.eventually_gt_atTop 0] with j hj h0
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ h0.le
    have hsub : (newLabels (p.finite j ω) (p.scale j) h m n t u s0).map Prod.snd ⊆ List.range ((M j).toNat + 1) := fun d hd => by
      obtain ⟨⟨v,d⟩,hv,rfl⟩ := List.mem_map.1 hd
      rw [List.mem_range]
      rcases Nat.eq_zero_or_pos d with h | h
      · dsimp only; omega
      · have := (hj.1 d h).1 ⟨v,hv⟩; dsimp only; omega
    have nd : ((newLabels (p.finite j ω) (p.scale j) h m n t u s0).map Prod.snd).Nodup := by
      rw [List.Nodup, List.pairwise_map]; exact (sorted j).imp fun h => h.ne
    have := (List.subperm_of_subset nd hsub).length_le
    rw [List.length_range, List.length_map] at this
    exact_mod_cast this

/-- Almost every sample and choice of marks has tame readings. -/
theorem settings (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h u → Setting p ω h u := by
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible p z.1 h z.2 → Setting p z.1 h z.2) ?_
  exact ae_all_iff.2 fun h => setting_ae hT hF (tame_of hT hF (P1681.Gap8_of hT hF)) hp hm h
end Sample

section Blocks
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}

/-- What the assembly uses of one block: every passage of the block creates full interfaces. -/
def Sourced (y : RawSurfaceData Ω) (b : Block Ω) : Prop := ∀ p i P, b.Spot p i P → IsSweep P → ∀ k < 2, ∃ L, Full y.primary.scale (b.face y (i,true,k)) L

theorem sourced_of {b : Block Ω} (hZ : eventuallyAdmissible y.primary b.ω b.h b.u → Setting y.primary b.ω b.h b.u) (hA : eventuallyAdmissible y.primary b.ω b.h b.u)
    (hR : ∀ p i P, b.Spot p i P → Reads b.r.1.1 (mosaicRequests b.h) b.u i P) : Sourced y b := by
  intro p i P hP hs k hk
  have := hR p i P hP
  cases P with
  | sweep a e f => obtain ⟨A,t,t',h,-⟩ := this; exact source_full (hZ hA) h hk
  | _ => exact hs.elim

/-- Remaining cells and negative jumps create nothing. -/
theorem no_source {b : Block Ω} {i : ℕ} {P : Part} (hR : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) (hs : ¬ IsSweep P) (hc : b.isChunk i = false) (k : ℕ) (j : ℕ) : b.face y (i,true,k) j = [] := by
  refine quiet_port fun r hr => ?_
  have hc : (((mosaicRequests b.h)[i]?).map MosaicRequest.isChunk).getD false = false := hc
  rw [hr] at hc
  refine ⟨?_,by simpa using hc⟩
  cases P with
  | sweep a e f => exact (hs trivial).elim
  | rest a e => obtain ⟨A,t,h,-⟩ := hR; cases hr.symm.trans h; rfl
  | bridge a n => obtain ⟨A,ε,h,-⟩ := hR; cases hr.symm.trans h; rfl
  | slice a n e f => obtain ⟨A,ε,t,t',h,-⟩ := hR; cases hr.symm.trans h; rfl
  | central e f => obtain ⟨t,t',h,-⟩ := hR; cases hr.symm.trans h; rfl

end Blocks
end CriticalFK.P2180
