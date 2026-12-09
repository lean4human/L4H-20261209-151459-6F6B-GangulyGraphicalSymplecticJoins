import Mathlib

/-- Incidence lists for a finite multigraph. Orientations only record endpoints.
Distinct edge IDs can share endpoints, and the two endpoints may coincide. -/
structure GangulyGraphicalSymplecticJoins.Graph (V E : Type*) where
  source : E → V
  target : E → V

abbrev GangulyGraphicalSymplecticJoins.Marking (E : Type*) := E → Option Bool

/-- The spanning subgraph forgets the signs and retains each selected edge ID. -/
def GangulyGraphicalSymplecticJoins.selected {E : Type*} [Fintype E]
    (s : GangulyGraphicalSymplecticJoins.Marking E) : Finset E :=
  Finset.univ.filter fun e => (s e).isSome

/-- Two vertices are in the same component exactly if no cut separates them. -/
def GangulyGraphicalSymplecticJoins.Joined {V E : Type*}
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) (v w : V) : Prop :=
  ∀ side : V → Bool,
    (∀ e ∈ S, side (G.source e) = side (G.target e)) → side v = side w

instance GangulyGraphicalSymplecticJoins.joinedDecidable {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) (v w : V) :
    Decidable (GangulyGraphicalSymplecticJoins.Joined G S v w) := by
  unfold GangulyGraphicalSymplecticJoins.Joined
  infer_instance

def GangulyGraphicalSymplecticJoins.componentVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) (v : V) : Finset V :=
  Finset.univ.filter (GangulyGraphicalSymplecticJoins.Joined G S v)

def GangulyGraphicalSymplecticJoins.componentEdges {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) (v : V) : Finset E :=
  S.filter fun e => GangulyGraphicalSymplecticJoins.Joined G S v (G.source e)

def GangulyGraphicalSymplecticJoins.incidentVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ S, G.source e = v ∨ G.target e = v

def GangulyGraphicalSymplecticJoins.degree {V E : Type*} [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => G.source e = v).card + (S.filter fun e => G.target e = v).card

def GangulyGraphicalSymplecticJoins.IsCycle {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) : Prop :=
  S.Nonempty ∧
    (∀ v ∈ GangulyGraphicalSymplecticJoins.incidentVertices G S,
      GangulyGraphicalSymplecticJoins.degree G S v = 2) ∧
    (∀ v ∈ GangulyGraphicalSymplecticJoins.incidentVertices G S,
      ∀ w ∈ GangulyGraphicalSymplecticJoins.incidentVertices G S,
        GangulyGraphicalSymplecticJoins.Joined G S v w)

instance GangulyGraphicalSymplecticJoins.cycleDecidable {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) :
    Decidable (GangulyGraphicalSymplecticJoins.IsCycle G S) := by
  unfold GangulyGraphicalSymplecticJoins.IsCycle
  infer_instance

def GangulyGraphicalSymplecticJoins.componentCycles {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (S : Finset E) (v : V) :
    Finset (Finset E) :=
  (GangulyGraphicalSymplecticJoins.componentEdges G S v).powerset.filter
    (GangulyGraphicalSymplecticJoins.IsCycle G)

def GangulyGraphicalSymplecticJoins.Good {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : GangulyGraphicalSymplecticJoins.Graph V E)
    (s : GangulyGraphicalSymplecticJoins.Marking E) (v : V) : Prop :=
  let S := GangulyGraphicalSymplecticJoins.selected s
  let C := GangulyGraphicalSymplecticJoins.componentCycles G S v
  let nv := (GangulyGraphicalSymplecticJoins.componentVertices G S v).card
  let ne := (GangulyGraphicalSymplecticJoins.componentEdges G S v).card
  (ne + 1 = nv ∧ C = ∅) ∨
    (ne = nv ∧ C.card = 1 ∧ ∀ cycle ∈ C, (cycle.filter fun e => s e = some true).card % 2 = 1)

def GangulyGraphicalSymplecticJoins.Chow {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : GangulyGraphicalSymplecticJoins.Graph V E)
    (s : GangulyGraphicalSymplecticJoins.Marking E) : Prop :=
  ∀ v, GangulyGraphicalSymplecticJoins.Good G s v

/-- The rank of the graphical symplectic matroid is the largest good size. -/
def GangulyGraphicalSymplecticJoins.ChowRank {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (k : ℕ) : Prop :=
  (∃ s : GangulyGraphicalSymplecticJoins.Marking E,
    GangulyGraphicalSymplecticJoins.Chow G s ∧ (GangulyGraphicalSymplecticJoins.selected s).card = k) ∧
    ∀ s : GangulyGraphicalSymplecticJoins.Marking E,
      GangulyGraphicalSymplecticJoins.Chow G s → (GangulyGraphicalSymplecticJoins.selected s).card ≤ k

/-- Assemble the signed subset from distinct edge IDs and their chosen marks. -/
def GangulyGraphicalSymplecticJoins.fromColumns {E : Type*} [DecidableEq E] {k : ℕ}
    (e : Fin k → E) (m : Fin k → Bool) : GangulyGraphicalSymplecticJoins.Marking E :=
  fun a =>
    if ∃ i, e i = a ∧ m i = true then some true
    else if ∃ i, e i = a then some false
    else none

abbrev GangulyGraphicalSymplecticJoins.PairedMatrix {E : Type*} (F : Type*) (k : ℕ) :=
  Matrix (Fin k) (E × Bool) F

def GangulyGraphicalSymplecticJoins.selectedMatrix {E : Type*} (F : Type*) {k : ℕ}
    (H : GangulyGraphicalSymplecticJoins.PairedMatrix (E := E) F k)
    (e : Fin k → E) (m : Fin k → Bool) : Matrix (Fin k) (Fin k) F :=
  fun r i => H r (e i, m i)

/-- The entries of `XZᵀ - ZXᵀ` vanish. -/
def GangulyGraphicalSymplecticJoins.Isotropic {E : Type*} [Fintype E] (F : Type*) [Field F] {k : ℕ}
    (H : GangulyGraphicalSymplecticJoins.PairedMatrix (E := E) F k) : Prop :=
  ∀ i j, ((Finset.univ : Finset E).sum fun e =>
    H i (e, false) * H j (e, true) - H i (e, true) * H j (e, false)) = 0

/-- Definition 2.9, with admissible column sets listed in an arbitrary order. -/
structure GangulyGraphicalSymplecticJoins.Represents {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (F : Type*) [Field F]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) (k : ℕ)
    (H : GangulyGraphicalSymplecticJoins.PairedMatrix (E := E) F k) : Prop where
  rowRank : LinearIndependent F H
  isotropic : GangulyGraphicalSymplecticJoins.Isotropic F H
  bases : ∀ (e : Fin k → E) (m : Fin k → Bool), Function.Injective e →
    ((GangulyGraphicalSymplecticJoins.selectedMatrix F H e m).det ≠ 0 ↔
      GangulyGraphicalSymplecticJoins.Chow G (GangulyGraphicalSymplecticJoins.fromColumns e m))

def GangulyGraphicalSymplecticJoins.Representable {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (F : Type*) [Field F]
    (G : GangulyGraphicalSymplecticJoins.Graph V E) : Prop :=
  ∃ k, GangulyGraphicalSymplecticJoins.ChowRank G k ∧
    ∃ H : GangulyGraphicalSymplecticJoins.PairedMatrix (E := E) F k,
      GangulyGraphicalSymplecticJoins.Represents F G k H

/-- Identify the two chosen vertices, preserving all edge IDs.
The right vertex `w` is exchanged with the last label before gluing. -/
def GangulyGraphicalSymplecticJoins.oneSumAt {n m l r : ℕ}
    (G : GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin l))
    (K : GangulyGraphicalSymplecticJoins.Graph (Fin (m + 1)) (Fin r)) (v : Fin n) (w : Fin (m + 1)) :
    GangulyGraphicalSymplecticJoins.Graph (Fin (n + m)) (Fin (l + r)) :=
  let rightVertex (j : Fin (m + 1)) : Fin (n + m) :=
    Fin.lastCases (Fin.castAdd m v) (Fin.natAdd n) (Equiv.swap w (Fin.last m) j)
  ⟨Fin.append (Fin.castAdd m ∘ G.source) (rightVertex ∘ K.source),
   Fin.append (Fin.castAdd m ∘ G.target) (rightVertex ∘ K.target)⟩

/-- Retain the disjoint rooted factors and append a fresh edge between their roots. -/
def GangulyGraphicalSymplecticJoins.bridgeAt {n m l r : ℕ}
    (G : GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin l))
    (K : GangulyGraphicalSymplecticJoins.Graph (Fin (m + 1)) (Fin r)) (v : Fin n) (w : Fin (m + 1)) :
    GangulyGraphicalSymplecticJoins.Graph (Fin (n + (m + 1))) (Fin (l + r + 1)) :=
  ⟨Fin.append
      (Fin.append (Fin.castAdd (m + 1) ∘ G.source) (Fin.natAdd n ∘ K.source))
      ![Fin.castAdd (m + 1) v],
   Fin.append
      (Fin.append (Fin.castAdd (m + 1) ∘ G.target) (Fin.natAdd n ∘ K.target))
      ![Fin.natAdd n w]⟩

/-- Preservation by an operation on all pairs of finite rooted multigraphs. -/
def GangulyGraphicalSymplecticJoins.Preserves (F : Type*) [Field F] (extra : ℕ)
    (join : ∀ {n m l r : ℕ}, GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin l) →
      GangulyGraphicalSymplecticJoins.Graph (Fin (m + 1)) (Fin r) → Fin n → Fin (m + 1) →
      GangulyGraphicalSymplecticJoins.Graph (Fin (n + m + extra)) (Fin (l + r + extra))) : Prop :=
  ∀ {n m l r : ℕ} (G : GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin l))
    (K : GangulyGraphicalSymplecticJoins.Graph (Fin (m + 1)) (Fin r)) (v : Fin n) (w : Fin (m + 1)),
    GangulyGraphicalSymplecticJoins.Representable F G →
      GangulyGraphicalSymplecticJoins.Representable F K →
        GangulyGraphicalSymplecticJoins.Representable F (join G K v w)

/-- Ganguly, Question 9.2. Is either operation a closure law over some qualifying field? -/
def wishpool_target_prop : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharP F 2),
    Nonempty (Fin 4 ↪ F) ∧
      (GangulyGraphicalSymplecticJoins.Preserves F 0 @GangulyGraphicalSymplecticJoins.oneSumAt ∨
        GangulyGraphicalSymplecticJoins.Preserves F 1 @GangulyGraphicalSymplecticJoins.bridgeAt)
