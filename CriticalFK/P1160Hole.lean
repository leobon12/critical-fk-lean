import CriticalFK.P1160Small

/-! P1160: at a good sample a chart which leaves a sweep or a terminal has holes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1160
open S07 S08 I01 P1153 P1374 P594

/-- The disk at address a was cut off by a step of the route of its parent. -/
def Cut (x : PalmSample) (a : S12.Address) : Prop :=
  ∃ d g, finiteCaller x a = some d ∧ finiteCaller x a.dropLast = some g ∧
    ∃ e ∈ callerTrace x.2.1 g, d = detachedCaller x.2.1 g e

/-- A hole in the strongest sense: a disk which was cut off by a step, with fewer triangles than the disk of every
request, inside of a piece of no block. -/
def Strong (c : FiniteChartCode) (P : ℝ) (l : S12.Address) (w : PalmSample × MosaicMarks) : Prop :=
  Cut w.1 l ∧ ∃ d, finiteCaller w.1 l = some d ∧
    (∀ q ∈ mosaicRequests c.key.requests, ∃ a, mosaicCaller w.1 q.address = finiteCaller w.1 a ∧
      diskSize l w.1 < diskSize a w.1) ∧
    ∃ i p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p ∧ (∀ g ∈ c.groups, i ∉ g) ∧
      range d.disk.dart ⊆ p.ownedDarts ∧ d.disk.cell ⊆ p.cell

theorem size_eq {x : PalmSample} {a : S12.Address} {d} (h : finiteCaller x a = some d) :
    diskSize a x = S03.diskVolume d.disk.filling.2 := by
  unfold diskSize; rw [h]; rfl

theorem volume_flags {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (hD : P1158.Crosses D) (hE : P1158.Crosses E)
    (iD : Function.Injective D.dart) (iE : Function.Injective E.dart)
    (h : ∀ t, Sum.inl t ∈ range D.dart → Sum.inl t ∈ range E.dart) :
    S03.diskVolume D.filling.2 ≤ S03.diskVolume E.filling.2 := by
  have h1 := Nat.card_le_card_of_injective
    (fun t : {t : ST1.Flag n // Sum.inl t ∈ range D.dart} => (⟨t.1, h t.1 t.2⟩ : {t : ST1.Flag n // Sum.inl t ∈ range E.dart}))
    fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  rw [P1158.crosses_card hD iD, P1158.crosses_card hE iE] at h1
  omega

/-- The triangles of the disk of a request do not all lie in a hole. -/
theorem Strong.request_flags {c : FiniteChartCode} {P : ℝ} {l : S12.Address} {w : PalmSample × MosaicMarks} (h : Strong c P l w)
    {d} (hd : finiteCaller w.1 l = some d) {q} (hq : q ∈ mosaicRequests c.key.requests) {e} (he : mosaicCaller w.1 q.address = some e) :
    ¬ ∀ t, Sum.inl t ∈ range e.disk.dart → Sum.inl t ∈ range d.disk.dart := by
  intro hs
  obtain ⟨-, d', hd', h1, -⟩ := h
  obtain ⟨a, h2, h3⟩ := h1 q hq
  rw [he] at h2
  rw [size_eq hd, size_eq h2.symm] at h3
  exact absurd h3 (not_lt.2 (volume_flags (P1158.finiteCaller_crosses h2.symm) (P1158.finiteCaller_crosses hd)
    (P505.finiteCaller_injective _ _ h2.symm) (P505.finiteCaller_injective _ _ hd) hs))

/-- A strong hole is a hole. -/
theorem Strong.hole {c : FiniteChartCode} {P : ℝ} {l : S12.Address} {w : PalmSample × MosaicMarks} (h : Strong c P l w)
    (_ : c.Realized w.1 P w.2) : IsHole c P l w := by
  obtain ⟨h1, d, hd, -, i, p, hp, hi, hdart, -⟩ := id h
  exact ⟨h1, d, hd, fun q hq e he hs => h.request_flags hd hq he fun _ ht => hs ht, i, p, hp, hi, hdart⟩

theorem piece_caller {x : PalmSample} {P : ℝ} {all : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}
    (h : (readMosaicPiece x P all m i r).before.isSome) : ∃ c, mosaicCaller x r.address = some c := by
  cases r <;> simp only [readMosaicPiece] at h
  case bridge | face | chunk => split at h <;> first | exact P1311.state_caller h | simp at h
  all_goals exact P1311.state_caller h

theorem child_ne (a : S12.Address) (n : ℕ) : P873.child a n ≠ [] := by
  obtain ⟨i, h, -⟩ := P873.child_eq_append a n
  rw [h]; simp

theorem child_big {b : S12.Address} (hb : b ≠ []) (n : ℕ) : P873.child b n = b ++ [n] := by
  unfold P873.child; rw [ite_eq_right hb]

theorem child_dart {x : PalmSample} {b : S12.Address} (hb : b ≠ []) {n : ℕ} {c d} (hc : finiteCaller x b = some c)
    (hd : finiteCaller x (b ++ [n]) = some d) : range d.disk.dart ⊆ range c.disk.dart := by
  obtain ⟨c', h1, h2⟩ := child_get hb hd
  rw [hc] at h1; cases h1
  exact (P913.children_split c).2 d (List.mem_of_getElem? h2)

theorem child_cell {x : PalmSample} {b : S12.Address} (hb : b ≠ []) {n : ℕ} {c d} (hc : finiteCaller x b = some c)
    (hd : finiteCaller x (b ++ [n]) = some d) : d.disk.cell ⊆ c.disk.cell := by
  rcases b with _ | ⟨_ | i, a⟩
  · exact absurd rfl hb
  · exact cell_descend (s := true) (l := a) (m := [n]) hc hd
  · exact cell_descend (s := false) (l := i :: a) (m := [n]) hc hd

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- **Holes exist.** -/
theorem strong_exists (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) {c : FiniteChartCode}
    (hl : P1311.Legal p ω m c.key.requests) (hr : HasReservoir c) (E : Finset S12.Address) :
    ∃ l, (∀ e ∈ E, ¬ l <+: e) ∧ 0 < (p.limit ω).perimeter l ∧
      ∀ᶠ j in atTop, Strong c (p.scale j) l (p.finite j ω, m) := by
  obtain ⟨i, q, hi, hno, hk⟩ := hr
  obtain ⟨a, v, σ, I, ha, h1, h2, h3, h4⟩ : ∃ a v σ I, (p.limit ω).tree a = .inr v ∧ σ ≤ top v ∧ G (path v) σ ≠ 0 ∧ At p ω a v I σ ∧
      ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e →
        range e.child.dart ⊆ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i q).ownedDarts ∧
        e.child.cell ⊆ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i q).cell := by
    cases q with
    | sweep n t u => exact sweep_step g hG hm hl hi
    | terminal n t => exact terminal_step g hG hm hl hi
    | _ => simp [MosaicRequest.isSweep, retainedTerminal, hi] at hk
  obtain ⟨I', n₀, h5, h6⟩ := jump_kid g ha h1 h2
  have hb := child_ne a n₀
  -- the disks of the requests
  have hq : ∀ r ∈ mosaicRequests c.key.requests, ∃ a', P873.Follows p ω r.address a' := by
    intro r hr
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hr
    obtain ⟨a', -, -, h⟩ := follow g r.address ((hl.at hk).mono fun j hj => piece_caller hj.2.1)
    exact ⟨a', h⟩
  choose! f hf using hq
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ r ∈ mosaicRequests c.key.requests, δ ≤ area (p.limit ω) (f r) := by
    generalize mosaicRequests c.key.requests = L
    induction L with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons r L ih =>
      obtain ⟨δ, h1, h2⟩ := ih
      refine ⟨min δ (area (p.limit ω) (f r)), lt_min h1 (hG _).area_pos, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 s hs)
  obtain ⟨n, hn, hn'⟩ := small_child g hG hb E hδ
  refine ⟨P873.child a n₀ ++ [n], hn, perimeter_pos hG _, ?_⟩
  have hsize : ∀ᶠ j in atTop, ∀ r ∈ mosaicRequests c.key.requests,
      mosaicCaller (p.finite j ω) r.address = finiteCaller (p.finite j ω) (f r) ∧
        diskSize (P873.child a n₀ ++ [n]) (p.finite j ω) < diskSize (f r) (p.finite j ω) := by
    have := (mosaicRequests c.key.requests).toFinset.eventually_all (l := atTop) (p := fun r j =>
      mosaicCaller (p.finite j ω) r.address = finiteCaller (p.finite j ω) (f r) ∧
        diskSize (P873.child a n₀ ++ [n]) (p.finite j ω) < diskSize (f r) (p.finite j ω))
    simp only [List.mem_toFinset] at this
    exact this.2 fun r hr => (hf r hr).and (size_lt g hG (hn'.trans_le (hδ' r hr)))
  obtain ⟨w, hw⟩ := present_all hG (P873.child a n₀ ++ [n])
  obtain ⟨_, _, _, _, _, _, hreq⟩ := g.req (P873.child a n₀) n (by
    rw [child_big hb]; exact (call_ev g hw).frequently)
  filter_upwards [hsize, hreq, h4, h6, h3.same g ha h5] with j k1 ⟨_, s, e, b, _, k2, k3, k4⟩ k5 ⟨e', c', k6, k7, k8⟩ k9
  rw [child_big hb] at k4
  rw [← k9] at k6
  obtain ⟨k10, k11⟩ := k5 e' k6
  rw [k8] at k3
  have kd := child_dart hb k8 k4
  have kc := child_cell hb k8 k4
  rw [P505.detachedCaller_disk (c := c')] at kd kc
  refine ⟨⟨_, _, k4, by rw [List.dropLast_concat]; exact k8.trans k3, e, ?_, rfl⟩, _, k4, fun r hr => ⟨f r, k1 r hr⟩,
    i, _, P1179.pieces_get hi, hno, kd.trans k10, kc.trans k11⟩
  refine List.mem_of_getElem? (i := s) ?_
  rw [requestTrace, k8, k3] at k2
  exact k2

end CriticalFK.P1160
