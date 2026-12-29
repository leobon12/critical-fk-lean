import CriticalFK.P486Place
import CriticalFK.P486Germ
import CriticalFK.P486Loops

/-! P486: the clauses of the collar which concern one placement: marked loop, blue side, orientation. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n n' : ℕ+} {k : ℕ}

theorem dis_diff : (dis \ cir : Set ST3.Sphere) = bal := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [dis, cir, bal]
  | coe z =>
    simp only [mem_sdiff, mem_some, dis, cir, bal, Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball]
    exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩
theorem bal_connected : IsPreconnected (bal : Set ST3.Sphere) :=
  (convex_ball (0:ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
theorem bal_open : IsOpen (bal : Set ST3.Sphere) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
theorem dis_closed : IsClosed (dis : Set ST3.Sphere) :=
  ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed
theorem cir_dis : (cir : Set ST3.Sphere) ⊆ dis := image_mono Metric.sphere_subset_closedBall
theorem cir_compl : (cirᶜ : Set ST3.Sphere) ⊆ bal ∪ disᶜ := by
  intro z hz
  by_cases h : z ∈ dis
  · left; rw [← dis_diff]; exact ⟨h, hz⟩
  · exact Or.inr h
theorem bal_disj : Disjoint (bal : Set ST3.Sphere) disᶜ := by
  rw [← dis_diff]; exact disjoint_compl_right.mono_left sdiff_subset

theorem comp_in {z : ST3.Sphere} (h : z ∈ bal) : connectedComponentIn cirᶜ z = bal := by
  have hb : (bal : Set ST3.Sphere) ⊆ cirᶜ := by rw [← dis_diff]; exact fun x hx => hx.2
  refine Subset.antisymm ?_ (bal_connected.subset_connectedComponentIn h hb)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union bal_open dis_closed.isOpen_compl bal_disj
    ((connectedComponentIn_subset _ _).trans cir_compl) ⟨z, mem_connectedComponentIn (hb h), h⟩
theorem comp_out {z : ST3.Sphere} (h : z ∉ dis) : connectedComponentIn cirᶜ z = disᶜ := by
  have hb : (disᶜ : Set ST3.Sphere) ⊆ cirᶜ := compl_subset_compl.2 cir_dis
  refine Subset.antisymm ?_ (outer_connected.subset_connectedComponentIn h hb)
  exact isPreconnected_connectedComponentIn.subset_right_of_subset_union bal_open dis_closed.isOpen_compl bal_disj
    ((connectedComponentIn_subset _ _).trans cir_compl) ⟨z, mem_connectedComponentIn (hb h), h⟩

theorem corner_blue (M : Decorated n) (u : Flag n) : BlueP M u (triangleCorner 0) := by
  unfold BlueP; split_ifs <;> simp [triangleCorner]

theorem range_inc (s : Bool) (M : Decorated n) (t : Flag n) : range ((sheet s M).inc t) = range (flagInclusion M.1.val t) := by
  ext z; constructor
  · rintro ⟨p, rfl⟩; exact ⟨co s M t p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨coi s M t p, congrArg (flagInclusion M.1.val t) (co_coi s M t p)⟩

namespace CutOn
variable {s : Bool} {M : Decorated n} {M' : Decorated n'} {D : Disk k} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  [Finite I] [Finite I'] (C : CutOn s M D G) (C' : CutOn false M' D G') {H : FlagSphere M.1.val ≃ₜ ST3.Sphere} {pl : FlagSphere M'.1.val ≃ₜ ST3.Sphere}
include C

theorem image_O (h1 : H '' C.setL = cir) (h2 : H '' C.setA = dis) : H '' C.setO = bal := by
  rw [← C.setA_diff, image_sdiff H.injective, h1, h2, dis_diff]

theorem mem_dis (h2 : H '' C.setA = dis) (t : Flag n) (p : Triangle) : H ((sheet s M).inc t p) ∈ dis ↔ C.InA t p := by
  rw [← h2, H.injective.mem_set_image, C.mem_A]

theorem blue_image (h1 : H '' C.setL = cir) (h2 : H '' C.setA = dis) {t : Flag n} (ht : C.Ring t) :
    H '' blueSide M (comp M t) = if s then disᶜ else bal := by
  have hu : C.Ring (comp M t).out := (C.ring_comp ht _).1 (Quot.out_eq (comp M t))
  set u := (comp M t).out with hud
  let p := coi s M u (triangleCorner 0)
  have hp : (sheet s M).inc u p = flagInclusion M.1.val u (triangleCorner 0) := congrArg (flagInclusion M.1.val u) (co_coi s M u _)
  have hb := (blue_co s M u p).1 (by rw [co_coi]; exact corner_blue M u)
  have hmem : flagInclusion M.1.val u (triangleCorner 0) ∈ (interfaceTrace M.1.val M.2 (comp M t))ᶜ := by
    rw [← hp, ← C.setL_eq ht, mem_compl_iff, C.mem_L]
    rintro ⟨-, h⟩
    split_ifs at hb <;> rw [h] at hb <;> exact lt_irrefl _ hb
  unfold blueSide
  rw [← hud, Homeomorph.image_connectedComponentIn H hmem, image_compl_eq H.bijective, ← C.setL_eq ht, h1, ← hp]
  cases s
  · rw [ite_eq_right (by decide)] at hb ⊢
    refine comp_in ?_
    rw [← C.image_O h1 h2]
    exact mem_image_of_mem _ (C.mem_O.2 (Or.inr ⟨hu, hb⟩))
  · rw [ite_eq_left rfl] at hb ⊢
    refine comp_out fun h => ?_
    rcases (C.mem_dis h2 u p).1 h with h | h
    · exact C.inn_not h hu
    · exact absurd h.2 (not_le.2 hb)

theorem bd_exists (hw : ∃ i, G.w i = true) : Nonempty (BD D) := by
  obtain ⟨i, hi⟩ := hw
  obtain ⟨d, hd⟩ := (C.base i).1 hi
  exact ⟨⟨d, (C.bd d).2 ⟨i, hd⟩⟩⟩

theorem positive (hw : ∃ i, G.w i = true) (hH : ∀ t p z, Rel C.fan C'.fan t p z → H ((sheet s M).inc t p) = pl z)
    (hp : ∃ f : FlagSphere M'.1.val ≃ₜ ST3.Sphere, IsConformalUniformization M'.1.val f ∧
      ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨pl, pl.continuous⟩) :
    ∃ f : FlagSphere M.1.val ≃ₜ ST3.Sphere, IsConformalUniformization M.1.val f ∧
      ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨H, H.continuous⟩ := by
  obtain ⟨b⟩ := C.bd_exists hw
  have e1 : (s ^^ !(C.fl (.inr (b, true))).2) = true := (C.fl_spec (.inr (b, true))).2
  have e2 : (false ^^ !(C'.fl (.inr (b, true))).2) = true := (C'.fl_spec (.inr (b, true))).2
  refine positive_of_agree s H pl (t := C.fl (.inr (b, true))) (t' := C'.fl (.inr (b, true))) ?_ ?_ (fun p h3 h4 => ?_) hp
  · revert e1; cases s <;> cases (C.fl (.inr (b, true))).2 <;> simp
  · revert e2; cases (C'.fl (.inr (b, true))).2 <;> simp
  · have h := hH _ _ _ (Rel.side (F := C.fan) (F' := C'.fan) b true p h3)
    have h5 : ocb s M (C.fl (.inr (b, true))) = true := C.fl_oc _
    have h6 : co s M (C.fl (.inr (b, true))) p = sw s p := by unfold co; rw [h5, th_low s p h4]
    rw [← h6]; exact h

/-- A crossed dart of the disk has the same flag in both maps. -/
theorem link_same {u : Flag n} {a : DiskDart D} (h : C.e (.inl u) = .inl (C.emb a)) :
    ∃ q : KD D, u = C.fl (.inl q) ∧ C'.e (.inl (C'.fl (.inl q))) = .inl (C'.emb a) := by
  obtain ⟨h1, h2, h3⟩ := C.link_isFl h
  obtain ⟨u', hu'⟩ := (C'.cross a).2 ((C.cross a).1 ⟨u, h⟩)
  obtain ⟨h1', -, -⟩ := C'.link_isFl hu'
  refine ⟨(⟨bas D a, h3, h2⟩, cD D a), C.fl_eq (q := .inl (⟨bas D a, h3, h2⟩, cD D a)) h1, ?_⟩
  rw [← C'.fl_eq (q := .inl (⟨bas D a, h3, h2⟩, cD D a)) h1']; exact hu'

theorem range_same (hH : ∀ t p z, Rel C.fan C'.fan t p z → H ((sheet s M).inc t p) = pl z) (q : KD D) :
    range (fun p => H (flagInclusion M.1.val (C.fl (.inl q)) p)) = range fun p => pl (flagInclusion M'.1.val (C'.fl (.inl q)) p) := by
  have h : ∀ {n : ℕ+} (s : Bool) (M : Decorated n) (H : FlagSphere M.1.val → ST3.Sphere) (t : Flag n),
      range (fun p => H (flagInclusion M.1.val t p)) = range fun p => H ((sheet s M).inc t p) := fun s M H t => by
    have h1 := congrArg (H '' ·) (range_inc s M t)
    simp only [← range_comp] at h1; exact h1.symm
  rw [h s M H, h false M' pl]
  exact congrArg range (funext fun p => hH _ _ _ (Rel.core (F := C.fan) (F' := C'.fan) q p))

/-- The tours: those of the frame inside, and any others outside. -/
theorem exists_tours (hH : ∀ t p z, Rel C.fan C'.fan t p z → H ((sheet s M).inc t p) = pl z)
    (τ : Interface M'.1.val M'.2 → ST3.ParametrizedLoop)
    (hτ : ∀ i, Function.Injective (τ i) ∧ range (τ i) = pl '' interfaceTrace M'.1.val M'.2 i) :
    ∃ η : Interface M.1.val M.2 → ST3.ParametrizedLoop,
      (∀ i, Function.Injective (η i) ∧ range (η i) = H '' interfaceTrace M.1.val M.2 i) ∧
      ∀ q : KD D, η (comp M (C.fl (.inl q))) = τ (comp M' (C'.fl (.inl q))) := by
  have h0 : ∀ i, ∃ γ : ST3.ParametrizedLoop, (Function.Injective γ ∧ range γ = H '' interfaceTrace M.1.val M.2 i) ∧
      ∀ q : KD D, i = comp M (C.fl (.inl q)) → γ = τ (comp M' (C'.fl (.inl q))) := by
    intro i
    by_cases h : ∃ q : KD D, i = comp M (C.fl (.inl q))
    · obtain ⟨q, rfl⟩ := h
      refine ⟨τ (comp M' (C'.fl (.inl q))), ⟨(hτ _).1, ?_⟩, fun q' h' => ?_⟩
      · rw [(hτ _).2]
        exact (C.trace_image C' (H := H) (pl := pl) (fun a p => hH _ _ _ (Rel.core (F := C.fan) (F' := C'.fan) a p)) q).symm
      · rw [(C.comp_same C' q q').1 h']
    · refine ⟨⟨fun t => H (P70.interfaceCircle M i t).val,
        H.continuous.comp (continuous_subtype_val.comp (Homeomorph.continuous _))⟩, ⟨?_, ?_⟩, fun q hq => (h ⟨q, hq⟩).elim⟩
      · exact H.injective.comp (Subtype.val_injective.comp (Homeomorph.injective _))
      · ext z
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨_, Subtype.property _, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨t, ht⟩ := (P70.interfaceCircle M i).surjective ⟨u, hu⟩
          exact ⟨t, congrArg (fun v => H v.val) ht⟩
  choose η h1 h2 using h0
  exact ⟨η, h1, fun q => h2 _ q rfl⟩

end CutOn
end CriticalFK.P486
