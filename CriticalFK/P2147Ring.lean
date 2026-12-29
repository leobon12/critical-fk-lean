import CriticalFK.P2147Marks
import CriticalFK.P1800Order

/-! P2147, part 5: if a request belongs to a caller behind the ring of a positive child, then the ring is cut in the list (`Ctx.ring_request`), and its slices cover the whole ring (`Ctx.ring_cover`, `Ctx.central_cover`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data Visit)
open P2067 (CutAt RingCut JumpIs Alive TreeFine)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c)

/-- A tree address above a named caller has a name above it. -/
theorem name_prefix {v : SurfaceInput} {b : S12.Address} (hb : b ≠ []) (hb0 : b ≠ [0]) (A : S12.Address) : ∀ d, TreeName v A d → b <+: d →
    ∃ M s a, TreeName v M a ∧ TreeName v (P873.child M s) b ∧ P865.Under (P873.child M s) A := by
  induction A using P964.name_induction with
  | h0 => rintro d h h'; obtain rfl : d = [] := h; exact absurd (List.prefix_nil.1 h') hb
  | h1 =>
    rintro d h h'; obtain rfl : d = [0] := h
    obtain ⟨e,he⟩ := h'
    cases b with
    | nil => exact absurd rfl hb
    | cons k t =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at he
      obtain ⟨rfl,rfl,-⟩ := he
      exact absurd rfl hb0
  | h2 n s ih =>
    intro d h h'
    obtain ⟨a,h1,f,κ,r,m,hd,hκ,hP,he⟩ := P2136.name_last h
    obtain rfl : d = P598.kid a m := he
    rcases P2148.prefix_kid hb h' with rfl | h2
    · exact ⟨n,s,a,h1,h,.refl⟩
    · obtain ⟨M,s',a',g1,g2,g3⟩ := ih a h1 h2
      exact ⟨M,s',a',g1,g2,g3.tail ⟨s,rfl⟩⟩

/-- The slices of a chain cover the ring. -/
theorem slices_cover {q : MosaicRequests} {mk : MosaicTime → MosaicTime → MosaicRequest} {t : MosaicTime} {S : List ℕ} (h : P1629.Slices q mk t S) (m : MosaicMarks) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ mosaicTime m t) :
    ∃ i ∈ S, ∃ t t', q[i]? = some (mk t t') ∧ mosaicTime m t ≤ θ ∧ θ ≤ mosaicTime m t' := by
  induction h with
  | nil => exact absurd h1 (not_le.2 h0)
  | @slice t t' S i _ hi ih =>
    rcases le_total θ (mosaicTime m t) with h | h
    · obtain ⟨j,hj,g⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,g⟩
    · exact ⟨i,List.mem_cons_self,t,t',hi,h,h1⟩

include C

/-- **The ring behind which something lies is asked for.** -/
theorem Ctx.ring_request {a b : S12.Address} {n : ℕ} {M : S12.Address} {s : ℕ} (hb : b = P598.kid a n) (hs : P1823.SignAt (surfaceInput y ω).1 b) (hM : TreeName (surfaceInput y ω) M a)
    (hN : TreeName (surfaceInput y ω) (P873.child M s) b) (ho : P865.Occurs (mosaicRequests c.key.requests) (P873.child M s)) :
    ∃ (j : ℕ) (κ : ℚ) (t t' : MosaicTime), (mosaicRequests c.key.requests)[j]? = some (MosaicRequest.chunk M κ t t') ∧ Picks (surfaceInput y ω) a true κ (u.2[j]?.getD 0) n := by
  have F := P2066.facts_of C.fit
  have g := C.fit.sam.fine.base
  have hv := F.tree.node a
  obtain ⟨k0,tm,_,hk0,-⟩ := C.last ho hN
  have hoM : P865.Occurs (mosaicRequests c.key.requests) M := by
    obtain ⟨r,h1,h2,h3⟩ := ho
    exact ⟨r,h1,h2,(Relation.ReflTransGen.single ⟨s,rfl⟩).trans h3⟩
  obtain ⟨S,J,hS,-⟩ := C.norm.chains M hoM
  obtain ⟨a',h1,f,κ,r,m,hd,hκ,hP,he⟩ := P2136.name_last hN
  obtain rfl := C.name_only hM h1
  obtain ⟨-,rfl⟩ := kid_inj (hb.symm.trans he)
  subst hb
  obtain ⟨τ,k,hτ,rfl⟩ : ∃ τ k, BornAt (surfaceInput y ω) a n k τ ∧ f = true := by
    obtain ⟨τ,⟨k,d,h2,h3,h4,-⟩,-⟩ := id hP
    refine ⟨τ,k,h2,?_⟩
    rw [← h4]
    unfold P598.nodeAt at h3
    unfold P1823.SignAt at hs
    cases ht : (surfaceInput y ω).1 (P598.kid a n) with
    | inl _ => rw [ht] at hs; exact hs.elim
    | inr p => rw [ht] at hs h3; cases h3; exact hs
  obtain ⟨κ₂,hκ₂,hcut,hsame⟩ := P2066.blue_cut g hv hκ
  rw [P2066.unit_eq F] at hP
  obtain ⟨I,hI,h3,-⟩ := P2136.pick_step C.fit hκ₂ (mul_pos (by exact_mod_cast hκ) g.len).le hcut hP hτ
  obtain ⟨_,_,_,hch⟩ := id hS
  -- in every late map a jump request of M has the step of the birth
  have key : ∀ᶠ N in atTop, ∃ j ∈ J, P865.firstAt (y.primary.finite N ω) (y.primary.scale N) u (mosaicRequests c.key.requests) j = I N ∧
      ∃ r, (mosaicRequests c.key.requests)[j]? = some r ∧ r.address = M ∧ P865.isRing r = true := by
    filter_upwards [C.follows hM,hsame,h3,C.real] with N r1 r2 r3 r4
    have A := P865.adm_of r4.1
    obtain ⟨d,hd',-⟩ := A.darts hk0
    obtain ⟨f',κ',r',l,e,g0,g1,g2,g3,g4⟩ := P865.child_data hd'
    obtain ⟨rfl,rfl,rfl⟩ : f' = true ∧ κ' = κ ∧ r' = r := by simpa using Option.some.inj (g0.symm.trans hd)
    have hl : l = I N := by
      rw [P1311.jumps_same r1] at g1
      have r2' := r2 true
      rw [r2'] at g1
      exact Option.some.inj (g1.symm.trans r3)
    obtain ⟨cM,hc,-⟩ := P865.under_some (.single ⟨s,rfl⟩) hd'
    obtain ⟨j,hj,hjl⟩ := P865.birth_step A hk0 hS (l := l) (by rw [P865.nameDarts_eq hd',g3]; exact P872.child_at hc g2)
    obtain ⟨r0,hr0,hju,ha⟩ := (P865.chain_ledger A.toFine hch).2.2.2.2.1 j hj
    refine ⟨j,hj,hjl.trans hl,r0,hr0,ha,?_⟩
    rcases P865.jump_kind A hr0 hju ha (by rw [hjl]; exact g2) with ⟨⟨_,_,h⟩,-⟩ | ⟨-,-,h⟩
    · rw [h] at g4; cases g4
    · exact h
  obtain ⟨j,hj,hfr⟩ : ∃ j ∈ J, ∃ᶠ N in atTop, P865.firstAt (y.primary.finite N ω) (y.primary.scale N) u (mosaicRequests c.key.requests) j = I N ∧
      ∃ r, (mosaicRequests c.key.requests)[j]? = some r ∧ r.address = M ∧ P865.isRing r = true := by
    by_contra hn
    have := (J.finite_toSet.eventually_all (l := (atTop : Filter ℕ)) (p := fun j N => ¬ (P865.firstAt (y.primary.finite N ω) (y.primary.scale N) u (mosaicRequests c.key.requests) j = I N ∧
      ∃ r, (mosaicRequests c.key.requests)[j]? = some r ∧ r.address = M ∧ P865.isRing r = true))).2 fun j hj => by by_contra h; exact hn ⟨j,hj,h⟩
    obtain ⟨N,n1,j,hj,n2⟩ := (this.and key).exists
    exact n1 j hj n2
  obtain ⟨N0,-,r0,hr0,rfl,hring⟩ := hfr.exists
  cases r0 with
  | chunk M κ' t t' =>
    refine ⟨j,κ',t,t',hr0,?_⟩
    obtain ⟨n',k',τ',hJ⟩ := P2135.jump_request C.fit C.legal hr0 hM (f := true) (ε := κ') rfl
    obtain ⟨b1,I',hI',hd',-⟩ := P2136.jump_step C.fit (C.follows hM) hJ
    have e : τ = τ' := by
      refine NNReal.coe_injective (tendsto_nhds_unique_of_frequently_eq (P1374.at_tendsto g hv hI) (P1374.at_tendsto g hv hI') ((hfr.and_eventually (hd'.and C.real)).mono ?_))
      rintro N ⟨⟨n1,-⟩,n2,n3⟩
      have n4 := (P865.jump_step hr0 rfl ((P865.fine_of n3.1).valid j _ hr0)).1
      have n5 := Option.some.inj (n4.symm.trans n2)
      change (I N : ℝ) / _ = (I' N : ℝ) / _
      rw [← n1,n5]
    subst e
    obtain rfl := C.tree.apart _ _ _ _ _ _ hτ b1
    obtain ⟨r',f',ε',l1,-,l2,-,l3,-⟩ := hJ
    cases hr0.symm.trans l1
    cases l2
    exact l3
  | face M κ' => exact absurd rfl ((C.norm.plain _ (List.mem_of_getElem? hr0) M).2 κ')
  | _ => cases hring

/-- **The slices of a ring behind which something lies cover it.** -/
theorem Ctx.ring_cover {b A d : S12.Address} (hb : b ≠ []) (hb0 : b ≠ [0]) (hs : P1823.SignAt (surfaceInput y ω).1 b) {r : MosaicRequest} (hr : r ∈ mosaicRequests c.key.requests) (hc : ¬ P873.IsCentral r)
    (hA : r.address = A) (hd : TreeName (surfaceInput y ω) A d) (hp : b <+: d) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ i P e f, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P ∧ Proper (surfaceInput y ω) P ∧ ArcOf P b e f ∧ e.pos ≤ θ ∧ θ ≤ f.pos := by
  subst hA
  obtain ⟨M,s,a,g1,g2,g3⟩ := name_prefix hb hb0 _ d hd hp
  obtain ⟨n,rfl⟩ : ∃ n, b = P598.kid a n := by
    obtain ⟨a',h1,_,_,_,m,-,-,-,he⟩ := P2136.name_last g2
    obtain rfl := C.name_only g1 h1
    exact ⟨m,he⟩
  have ho : P865.Occurs (mosaicRequests c.key.requests) (P873.child M s) := ⟨r,hr,hc,g3⟩
  obtain ⟨j,κ,t,t',hj,hP⟩ := C.ring_request rfl hs g1 g2 ho
  obtain ⟨S,J,-,-,-,hch⟩ := C.norm.chains M ⟨_,List.mem_of_getElem? hj,(fun h => by obtain ⟨_,_,h⟩ := h; cases h),.refl⟩
  obtain ⟨S',m1,m2,-⟩ := hch j κ t t' hj
  obtain ⟨i,hi,s1,s2,l1,l2,l3⟩ := slices_cover m2 u h0 (by simpa [mosaicTime] using h1)
  obtain ⟨N,hN⟩ := C.real.exists
  obtain ⟨ρ,hρ,-⟩ := P1800.slices_rank hN.1 m2
  have e : u.2[i]?.getD 0 = u.2[j]?.getD 0 := (hρ i hi).trans (hρ j m1).symm
  obtain ⟨P,p1,p2⟩ := C.part_of l1
  cases P with
  | slice a' n' e' f' =>
    obtain ⟨⟨_,_,_,hb',-⟩,-⟩ := id p2
    obtain ⟨r',q1,-,-,q⟩ := C.jump_read hb' p1 (.inr ⟨_,_,rfl⟩)
    have hκ : 0 < κ := by
      obtain ⟨r'',f'',ε',k1,-,k2,k3,-⟩ := q
      cases l1.symm.trans k1
      cases k2
      exact k3
    obtain ⟨A',ε,t1,t2,h2,h3,h4,h5,h6⟩ := id p1
    cases l1.symm.trans h2
    obtain rfl := C.name_only g1 h3
    rw [e] at h4
    obtain rfl := P2067.picks_unique C.tree (by exact_mod_cast hκ) hP h4
    exact ⟨i,_,e',f',p1,p2,.inl ⟨a,n,rfl,rfl⟩,by rw [← cut_pos h5]; exact l2,by rw [← cut_pos h6]; exact l3⟩
  | sweep a e f => obtain ⟨_,_,_,h,-⟩ := p1; cases l1.symm.trans h
  | bridge a i => obtain ⟨_,_,h,-⟩ := p1; cases l1.symm.trans h
  | rest a e => obtain ⟨_,_,h,-⟩ := p1; cases l1.symm.trans h
  | central e f => obtain ⟨_,_,h,-⟩ := p1; cases l1.symm.trans h

/-- The central ring is always cut. -/
theorem Ctx.central_cover {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ i P e f, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P ∧ Proper (surfaceInput y ω) P ∧ ArcOf P [] e f ∧ e.pos ≤ θ ∧ θ ≤ f.pos := by
  obtain ⟨S,m2,-⟩ := C.norm.central
  obtain ⟨i,hi,s1,s2,l1,l2,l3⟩ := slices_cover m2 u h0 (by simpa [mosaicTime] using h1)
  obtain ⟨P,p1,p2⟩ := C.part_of l1
  cases P with
  | central e f =>
    obtain ⟨_,_,h,h5,h6⟩ := id p1
    cases l1.symm.trans h
    exact ⟨i,_,e,f,p1,p2,.inr ⟨rfl,rfl⟩,by rw [← cut_pos h5]; exact l2,by rw [← cut_pos h6]; exact l3⟩
  | sweep a e f => obtain ⟨_,_,_,h,-⟩ := p1; cases l1.symm.trans h
  | bridge a i => obtain ⟨_,_,h,-⟩ := p1; cases l1.symm.trans h
  | rest a e => obtain ⟨_,_,h,-⟩ := p1; cases l1.symm.trans h
  | slice a i e f => obtain ⟨_,_,_,_,h,-⟩ := p1; cases l1.symm.trans h

end CriticalFK.P2147
#print axioms CriticalFK.P2147.Ctx.ring_cover
#print axioms CriticalFK.P2147.Ctx.central_cover
