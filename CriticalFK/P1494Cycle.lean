import CriticalFK.P1494Star
import MoT.Pf.S01_M4de

/-! P1494: a closed curve which consists of sides of flags is traced by a simple path of the web of sides, and the
closed curve through the cap point which one gets from an arc of drawn half edges. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486

section Curves
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isArc_image {φ : X → Y} {A Q : Set X} {u v : X} (hc : ContinuousOn φ Q) (hi : InjOn φ Q) (hA : A ⊆ Q)
    (h : IsArc A u v) : IsArc (φ '' A) (φ u) (φ v) := by
  obtain ⟨γ, h1, h2, rfl, rfl, rfl⟩ := h
  have hm : ∀ t, γ t ∈ Q := fun t => hA (mem_range_self t)
  exact ⟨φ ∘ γ, hc.comp_continuous h1 hm, fun s t e => h2 (hi (hm s) (hm t) e), rfl, rfl, range_comp _ _⟩

theorem isSCC_image {φ : X → Y} {A Q : Set X} (hc : ContinuousOn φ Q) (hi : InjOn φ Q) (hA : A ⊆ Q)
    (h : IsSCC A) : IsSCC (φ '' A) := by
  obtain ⟨γ, h1, h2, rfl⟩ := h
  have hm : ∀ t, γ t ∈ Q := fun t => hA (mem_range_self t)
  exact ⟨φ ∘ γ, hc.comp_continuous h1 hm, fun s t e => h2 (hi (hm s) (hm t) e), range_comp _ _⟩

theorem isSCC_closed [T2Space X] {A : Set X} (h : IsSCC A) : IsClosed A := by
  obtain ⟨γ, h1, -, rfl⟩ := h; exact (isCompact_range h1).isClosed

/-- A closed part of a closed curve which is connected and separates two points off it is the whole curve. -/
theorem scc_full [T2Space X] (hX : SphereLike X) {C W : Set X} (hW : IsSCC W) (hC : IsClosed C) (hCc : IsPreconnected C)
    (hCW : C ⊆ W) {x y : X} (hx : x ∉ C) (hy : y ∉ C) (hs : ¬ Off C x y) : C = W := by
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := not_subset.1 fun h => hne (hCW.antisymm h)
  have hCne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; exact hs (off_empty hX x y)
  obtain ⟨f, a, b, hf, h0a, hab, hb1, -, hR1, hi, -⟩ := arc_param hW hC hCc hCW hCne hc hc'
  rcases hab.eq_or_lt with rfl | hab
  · rw [← hR1, Icc_self, image_singleton] at hs hx hy
    exact hs (off_point hX hx hy)
  · have hi' : InjOn f (Icc a b) := hi.mono fun s (hs : s ∈ Icc a b) => (⟨h0a.le.trans hs.1, hs.2.trans_lt hb1⟩ : s ∈ Ico (0:ℝ) 1)
    exact hs (MoT.Pf.S01_M4.SphereLike.arc_off hX (hR1 ▸ isArc_of hf hab hi') hx hy)

/-- **A closed curve made of wires is a cycle of the web.** -/
theorem cycle_of_scc [T2Space X] (hX : SphereLike X) {α : Type*} (N : Web X α) (E : Finset α) {W : Set X} (hW : IsSCC W)
    (hE : N.uf E = W) {x y : X} (hx : x ∉ W) (hy : y ∉ W) (hs : ¬ Off W x y) :
    ∃ (S : α → Prop) (e : α) (l : List α), N.Path S (N.org (N.flip e)) l (N.org e) ∧ N.flip e ∉ l ∧ N.arc e ∪ N.un l = W := by
  subst hE
  obtain ⟨E', h1, h2, h3⟩ := Web.exists_minimal hs
  have hsub : N.uf E' ⊆ N.uf E := fun z hz => by
    obtain ⟨a, ha, hz⟩ := Web.mem_uf.1 hz; exact Web.mem_uf.2 ⟨a, h1 ha, hz⟩
  have hx' := fun h => hx (hsub h)
  have hy' := fun h => hy (hsub h)
  obtain ⟨e, he⟩ : E'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    exact h2 (by simpa [Web.uf] using off_empty hX x y)
  obtain ⟨l, hP, hoff⟩ := Web.cycle_of_minimal hX hx' hy' h2 h3 (e := e) (.inl he)
  refine ⟨_, e, l, hP, fun h => (hP.all _ h).2.2 rfl, ?_⟩
  have hCE : N.arc e ∪ N.un l ⊆ N.uf E := by
    refine Subset.trans ?_ hsub
    rintro z (hz | hz)
    · exact Web.mem_uf.2 ⟨e, he, hz⟩
    · obtain ⟨d, hd, hz⟩ := N.mem_un.1 hz
      rcases (hP.all d hd).1 with h | h
      · exact Web.mem_uf.2 ⟨d, h, hz⟩
      · exact Web.mem_uf.2 ⟨_, h, (N.arc_flip d).symm ▸ hz⟩
  have hcon : IsPreconnected (N.arc e ∪ N.un l) := by
    have h4 := (N.conn e).union (N.org (N.flip e)) (N.end_mem e) (mem_insert _ _) hP.connected.1
    convert h4 using 1
    rw [union_insert, insert_eq_of_mem (.inl (N.end_mem e))]
  exact scc_full hX hW ((N.closed e).union (Web.un_closed l)) hcon hCE (fun h => hx (hCE h)) (fun h => hy (hCE h)) hoff

end Curves

section Spokes
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} (h : Coloured.ExactAt red J)

/-- The segment from rim corner `m` to the cap point. -/
def spoke (h : Coloured.ExactAt red J) (m : ℕ) : Set (FlagSphere (mp J).1.val) :=
  pt (mp J) (rf h m) '' {q | barycentric q (th red (crn red m)) = 0}

theorem corner_cases (q : Triangle) {k : Fin 3} (hk : k ≠ ap red) (h1 : barycentric q (ap red) = 0)
    (h2 : barycentric q (th red k) = 0) : q = triangleCorner k := by
  obtain ⟨j, h3, h4, rfl⟩ := corner_of_two (th_ap red k).symm h1 h2
  congr 1
  revert hk h3 h4; cases red <;> fin_cases k <;> fin_cases j <;> decide

theorem rc_spoke (m) : rc' h m ∈ spoke h m :=
  ⟨_, by rw [mem_ofPred_eq, bary_c, ite_eq_right (th_ne red (crn_ap m)).symm], rfl⟩

theorem spoke_cell {m} (hm : m < 2*p) {z} (hz : z ∈ spoke h m) (hK : z ∈ K red J) : z = rc' h m := by
  obtain ⟨q, hq, rfl⟩ := hz
  have h1 : barycentric q (ap red) = 0 := by
    by_contra h1; exact not_cell h (rf_ring h hm) h1 hK
  rw [corner_cases q (crn_ap m) h1 hq]; rfl

theorem rf_cap {m} (hm : m < 2*p) : pt (mp J) (rf h m) (triangleCorner (ap red)) = cap J := by
  exact ring_cap h (rf_ring h hm)

theorem spoke_arc {m} (hm : m < 2*p) : IsArc (spoke h m) (rc' h m) (cap J) := by
  have h1 := side_arc (mp J) (rf h m) (th red (crn red m))
  have hk := crn_ap (red := red) m
  have h2 : (lo (th red (crn red m)) = crn red m ∧ hi (th red (crn red m)) = ap red) ∨
      (lo (th red (crn red m)) = ap red ∧ hi (th red (crn red m)) = crn red m) := by
    generalize crn red m = k at hk
    revert hk; cases red <;> fin_cases k <;> decide
  rw [← rf_cap h hm]
  rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at h1; exact h1
  · rw [e1, e2] at h1; exact MoT.Pf.S01_M4.isArc_symm h1

theorem spoke_meet {m m'} (hm : m < 2*p) (hne : rc' h m ≠ rc' h m') {z} (h1 : z ∈ spoke h m) (h2 : z ∈ spoke h m') :
    z = cap J := by
  have e1 := side_nf (mp J) (th red (crn red m)) (rf h m)
  have e2 := side_nf (mp J) (th red (crn red m')) (rf h m')
  obtain ⟨q, hq, rfl⟩ := h1
  obtain ⟨q', hq', he⟩ := h2
  obtain rfl := share_bary (mp J) he
  have hq : barycentric q' (th red (crn red m)) = 0 := hq
  have hq' : barycentric q' (th red (crn red m')) = 0 := hq'
  have hk := crn_ap (red := red) m
  have hk' := crn_ap (red := red) m'
  by_cases hc : crn red m = crn red m'
  · by_cases h0 : ∀ j ≠ th red (crn red m), barycentric q' j ≠ 0
    · exfalso
      have h3 := nf_eq (mp J) he.symm h0
      apply hne
      unfold rc'
      have hc1 : barycentric (triangleCorner (crn red m)) (th red (crn red m)) = 0 := by
        rw [bary_c, ite_eq_right (th_ne red hk).symm]
      rw [← hc, ← nf_pt (mp J) _ (rf h m) hc1, ← nf_pt (mp J) _ (rf h m') hc1, h3]
    · push Not at h0
      obtain ⟨j, hj, hj0⟩ := h0
      obtain ⟨k, k1, k2, rfl⟩ := corner_of_two hj.symm hq hj0
      by_cases hka : k = ap red
      · subst hka; exact rf_cap h hm
      · exfalso
        have : k = crn red m := by
          revert hk k1 hka; generalize crn red m = c
          cases red <;> fin_cases k <;> fin_cases c <;> decide
        subst this
        exact hne (by unfold rc'; rw [← hc]; exact he.symm)
  · obtain ⟨k, k1, k2, rfl⟩ := corner_of_two (i := th red (crn red m)) (j := th red (crn red m')) (by
      revert hk hk' hc; generalize crn red m = c; generalize crn red m' = c'
      cases red <;> fin_cases c <;> fin_cases c' <;> decide) hq hq'
    have : k = ap red := by
      revert hk hk' hc k1 k2; generalize crn red m = c; generalize crn red m' = c'
      cases red <;> fin_cases k <;> fin_cases c <;> fin_cases c' <;> decide
    subst this; exact rf_cap h hm

include h in
theorem cap_not_cell (hp : 0 < p) : cap J ∉ K red J := by
  rw [← rf_cap h (m := 0) (by omega)]
  exact not_cell h (rf_ring h (by omega)) (by rw [bary_c, ite_eq_left rfl]; exact one_ne_zero)

/-- The arc closed through the cap point. -/
theorem closed_arc {R : Set (FlagSphere (mp J).1.val)} {m m'} (hm : m < 2*p) (hm' : m' < 2*p) (hR : IsArc R (rc' h m) (rc' h m'))
    (hne : rc' h m ≠ rc' h m') (hRK : R ⊆ K red J) : IsSCC (R ∪ (spoke h m ∪ spoke h m')) := by
  have := P70.flagSphere_t2 (mp J).1.val
  have hcap := cap_not_cell h (by omega : 0 < p)
  have hends := MoT.Pf.S01_M4.ends_mem_of_isArc hR
  have h1 : IsArc (spoke h m ∪ spoke h m') (rc' h m) (rc' h m') := by
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := spoke_arc h hm
    obtain ⟨b, b1, b2, b3, b4, b5⟩ := MoT.Pf.S01_M4.isArc_symm (spoke_arc h hm')
    let P : Path (rc' h m) (cap J) := ⟨⟨a, a1⟩, a3, a4⟩
    let Q : Path (cap J) (rc' h m') := ⟨⟨b, b1⟩, b3, b4⟩
    refine ⟨P.trans Q, (P.trans Q).continuous, ?_, (P.trans Q).source, (P.trans Q).target, ?_⟩
    · intro s t hst
      have ha : ∀ u, a u ∈ spoke h m := fun u => a5 ▸ mem_range_self u
      have hb : ∀ u, b u ∈ spoke h m' := fun u => b5 ▸ mem_range_self u
      have mix : ∀ u v, a u = b v → u = 1 ∧ v = 0 := by
        intro u v huv
        have hz := spoke_meet h hm hne (ha u) (huv ▸ hb v)
        exact ⟨a2 (hz.trans a4.symm), b2 ((huv.symm.trans hz).trans b3.symm)⟩
      rw [Path.trans_apply, Path.trans_apply] at hst
      split_ifs at hst with h1 h2 h2
      · have := congrArg Subtype.val (a2 hst)
        exact Subtype.ext (by simp only at this; linarith)
      · have := mix _ _ hst
        have e1 := congrArg Subtype.val this.1
        have e2 := congrArg Subtype.val this.2
        simp only [Icc.coe_one, Icc.coe_zero] at e1 e2
        exact Subtype.ext (by linarith)
      · have := mix _ _ hst.symm
        have e1 := congrArg Subtype.val this.1
        have e2 := congrArg Subtype.val this.2
        simp only [Icc.coe_one, Icc.coe_zero] at e1 e2
        exact Subtype.ext (by linarith)
      · have := congrArg Subtype.val (b2 hst)
        exact Subtype.ext (by simp only at this; linarith)
    · rw [Path.trans_range]; exact congrArg₂ (· ∪ ·) a5 b5
  refine MoT.Pf.S01_M4de.isSCC_union hR h1 ?_
  ext z; constructor
  · rintro ⟨h2, h3 | h3⟩
    · exact .inl (spoke_cell h hm h3 (hRK h2))
    · exact .inr (spoke_cell h hm' h3 (hRK h2))
  · rintro (rfl | rfl)
    · exact ⟨hends.1, .inl (rc_spoke h m)⟩
    · exact ⟨hends.2, .inr (rc_spoke h m')⟩

/-- Half edges and spokes as wires. -/
theorem uf_half {R : Set (FlagSphere (P1742.mp J).1.val)} (hH : ∀ z ∈ R, ∃ d, half (P1742.mp J) d ⊆ R ∧ z ∈ half (P1742.mp J) d) :
    ∃ E : Finset (Wr (ST4.size J.index)), (net (P1742.mp J)).uf E = R := by
  refine ⟨(Finset.univ.filter fun d => half (P1742.mp J) d ⊆ R).image fun d => (d, 2, false), ?_⟩
  ext z
  rw [Web.mem_uf]
  constructor
  · rintro ⟨a, ha, hz⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
    exact (Finset.mem_filter.1 hd).2 hz
  · intro hz
    obtain ⟨d, hd, hz⟩ := hH z hz
    exact ⟨_, Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩, hz⟩

theorem uf_union {X α : Type*} [TopologicalSpace X] [DecidableEq α] (N : Web X α) (E E' : Finset α) : N.uf (E ∪ E') = N.uf E ∪ N.uf E' := by
  ext z; simp only [Web.mem_uf, mem_union, Finset.mem_union, or_and_right, exists_or]

theorem uf_spoke (m) : ∃ E : Finset (Wr (ST4.size J.index)), (net (P1742.mp J)).uf E = spoke h m := by
  refine ⟨{(nf (P1742.mp J) (th red (crn red m)) (rf h m), th red (crn red m), false)}, ?_⟩
  ext z
  simp only [Web.mem_uf, Finset.mem_singleton, exists_eq_left]
  exact (Set.ext_iff.1 (side_nf (P1742.mp J) (th red (crn red m)) (rf h m)) z).symm

end Spokes
end CriticalFK.P1494
