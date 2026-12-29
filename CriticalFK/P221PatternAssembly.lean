import CriticalFK.P221Callers
import CriticalFK.P221Domains
import Mathlib.Topology.Constructions

/-! Assembling exact caller records from finite buffered readouts. In
particular the rim is recovered from the open domain in a larger buffer;
its remote boundary and absolute ancestor address are not retained. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem frontier_restrict_buffer {X : Type*} [TopologicalSpace X]
    (D V B : Set X) (hB : IsOpen B) (hVB : V ⊆ B) :
    frontier D ∩ V = frontier (D ∩ B) ∩ V := by
  have he : frontier (D ∩ B) ∩ B = frontier D ∩ B := frontier_inter_open_inter hB
  ext x
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨((Set.ext_iff.mp he x).mpr ⟨hx, hVB hv⟩).1, hv⟩
  · rintro ⟨hx, hv⟩
    exact ⟨((Set.ext_iff.mp he x).mp ⟨hx, hVB hv⟩).1, hv⟩

theorem finite_caller_domains_rims {T : Type*} (C : T → UnroutedCaller)
    (V B : Window) (hVB : points V ⊆ points B) (o : T → DepthOrigins)
    (hf : (range (fun t => points (C t).node.domain ∩ points B)).Finite) :
    (range (fun t => ((restrictCaller (C t) V (o t)).domain,
      (restrictCaller (C t) V (o t)).rim))).Finite := by
  let read (D : Set ℂ) : Window × S10.Layer :=
    (win (D ∩ points V), ⟨⟨closure (frontier D ∩ points V), isClosed_closure⟩, fun _ => 0⟩)
  apply (hf.image read).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨_, ⟨t, rfl⟩, ?_⟩
  have hd : (points (C t).node.domain ∩ points B) ∩ points V =
      points (C t).node.domain ∩ points V := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hVB h.2⟩, h.2⟩⟩
  have hr := frontier_restrict_buffer (points (C t).node.domain)
    (points V) (points B) B.isOpen hVB
  dsimp only [read, restrictCaller]
  rw [hd, ← hr]

/-- Local layer labels are the actual guarded rational readers in S11.
No claim that finitely many scalar values imply finitely many functions is
used: finiteness of the whole label functions is required. -/
theorem finite_caller_layers {T : Type*} (C : T → UnroutedCaller) (V : Window)
    (htrace : (range (fun t k => stageTrace (C t) k ∩ points V)).Finite)
    (hlabel : (range (fun t k => (localLayer (C t) V k).label)).Finite) :
    (range (fun t => localLayer (C t) V)).Finite := by
  let read (p : (Fin 2 → Set ℂ) × (Fin 2 → ℕ → ℝ)) (k : Fin 2) : S10.Layer :=
    ⟨⟨closure (p.1 k), isClosed_closure⟩, p.2 k⟩
  apply ((htrace.prod hlabel).image read).subset
  rintro _ ⟨t, rfl⟩
  exact ⟨(_, _), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩

/-- All seven fields of the exact S11 record are covered. Side and kind
are intrinsically finite; the other readouts are supplied jointly over the
same caller/copy index type. -/
theorem finite_restricted_callers {T : Type*} (C : T → UnroutedCaller)
    (V B : Window) (hVB : points V ⊆ points B) (o : T → DepthOrigins)
    (hdom : (range (fun t => points (C t).node.domain ∩ points B)).Finite)
    (htrace : (range (fun t k => stageTrace (C t) k ∩ points V)).Finite)
    (hlabel : (range (fun t k => (localLayer (C t) V k).label)).Finite)
    (hgroup : (range (fun t => componentGrouping (C t) V)).Finite)
    (hdepth : (range (fun t => (restrictCaller (C t) V (o t)).relativeDepth)).Finite) :
    (range (fun t => restrictCaller (C t) V (o t))).Finite := by
  have hd := finite_caller_domains_rims C V B hVB o hdom
  have hl := finite_caller_layers C V htrace hlabel
  let read (p : (Window × S10.Layer) × (Fin 2 → S10.Layer) ×
      (Fin 2 → ℕ → ℕ → Bool) × (Bool × Fin 3) × List (Option ℤ)) : CellPattern :=
    ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2⟩
  have htags : (univ : Set (Bool × Fin 3)).Finite := Set.toFinite _
  apply ((hd.prod (hl.prod (hgroup.prod (htags.prod hdepth)))).image read).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨(_, _, _, ((C t).interiorSide, (C t).kind), _),
    ⟨⟨t, rfl⟩, ⟨t, rfl⟩, ⟨t, rfl⟩, mem_univ _, ⟨t, rfl⟩⟩, ?_⟩
  rfl

end CriticalFK.P221
