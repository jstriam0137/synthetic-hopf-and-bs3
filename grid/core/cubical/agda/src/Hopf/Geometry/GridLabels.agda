{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridLabels where

-- All certified signed axes are retained.  A rectangle fixes precisely
-- those axes; there is no choice of one distinguished output coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData as F
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridFinite using (all-fin-dec)

all-side-dec : ∀ {ℓ} (P : Side → Type ℓ) →
  ((s : Side) → Dec (P s)) → Dec ((s : Side) → P s)
all-side-dec P d with d low | d high
... | yes l | yes h = yes λ { low → l ; high → h }
... | no l | _ = no λ p → l (p low)
... | _ | no h = no λ p → h (p high)

record AxisLabels (n : ℕ) : Type₁ where
  field
    active : F.Fin n → Side → Type₀
    active-prop : (i : F.Fin n) (s : Side) → isProp (active i s)
    active-dec : (i : F.Fin n) (s : Side) → Dec (active i s)
    opposed : (i : F.Fin n) → active i low → active i high → ⊥
open AxisLabels public

chosen-mode : {n : ℕ} → AxisLabels n → Rectangle n
chosen-mode L i with active-dec L i high | active-dec L i low
... | yes _ | _ = pin high
... | no _ | yes _ = pin low
... | no _ | no _ = open-axis

LabelsMember : {N n : ℕ} → AxisLabels n → Cell N n → Type₀
LabelsMember L p = (i : F.Fin _) (s : Side) → active L i s → Facet i s p

labels-member-prop : {N n : ℕ} (L : AxisLabels n) (p : Cell N n) → isProp (LabelsMember L p)
labels-member-prop L p = isPropΠ λ i → isPropΠ λ s → isPropΠ λ _ → facet-prop i s p

labels-to-mode : {N n : ℕ} (L : AxisLabels n) (i : F.Fin n) (p : LineCell N) →
  ((s : Side) → active L i s → p ≡ vertex (endpoint N s)) → ModeMember (chosen-mode L i) p
labels-to-mode L i p m with active-dec L i high | active-dec L i low
... | yes h | _ = m high h
... | no _ | yes l = m low l
... | no _ | no _ = tt

mode-to-labels : {N n : ℕ} (L : AxisLabels n) (i : F.Fin n) (p : LineCell N) →
  ModeMember (chosen-mode L i) p → (s : Side) → active L i s → p ≡ vertex (endpoint N s)
mode-to-labels L i p m s a with active-dec L i high | active-dec L i low
... | yes h | _ with s
...   | low = Empty.rec (opposed L i a h)
...   | high = m
mode-to-labels L i p m s a | no nh | yes l with s
...   | low = m
...   | high = Empty.rec (nh a)
mode-to-labels L i p m s a | no nh | no nl with s
...   | low = Empty.rec (nl a)
...   | high = Empty.rec (nh a)

labels-to-rectangle : {N n : ℕ} (L : AxisLabels n) (p : Cell N n) →
  LabelsMember L p → RectangleMember (chosen-mode L) p
labels-to-rectangle L p m i = labels-to-mode L i (coordinate p i) (m i)

rectangle-to-labels : {N n : ℕ} (L : AxisLabels n) (p : Cell N n) →
  RectangleMember (chosen-mode L) p → LabelsMember L p
rectangle-to-labels L p m i = mode-to-labels L i (coordinate p i) (m i)

labels-to-box : {N n : ℕ} (L : AxisLabels n) (p : Cell N n) →
  LabelsMember L p → Member (rectangle-box N (chosen-mode L)) p
labels-to-box L p m = rectangle-to-box (chosen-mode L) p (labels-to-rectangle L p m)

box-to-labels : {N n : ℕ} (L : AxisLabels n) (p : Cell N n) →
  Member (rectangle-box N (chosen-mode L)) p → LabelsMember L p
box-to-labels L p m = rectangle-to-labels L p (box-to-rectangle (chosen-mode L) p m)

labels-member-dec : {N n : ℕ} (L : AxisLabels n) (p : Cell N n) → Dec (LabelsMember L p)
labels-member-dec {N} L p with member-dec (rectangle-box N (chosen-mode L)) p
... | yes h = yes (box-to-labels L p h)
... | no h = no λ m → h (labels-to-box L p m)

labels-down : {N n : ℕ} (L : AxisLabels n) {p q : Cell N n} →
  Face p q → LabelsMember L q → LabelsMember L p
labels-down L h m i s a = facet-down i s h (m i s a)

LabelsIncluded : {n : ℕ} → AxisLabels n → AxisLabels n → Type₀
LabelsIncluded L K = (i : F.Fin _) (s : Side) → active L i s → active K i s

-- More certified axes give a smaller rectangular region.
labels-region-antitone : {N n : ℕ} {L K : AxisLabels n} →
  LabelsIncluded L K → (p : Cell N n) → LabelsMember K p → LabelsMember L p
labels-region-antitone h p m i s a = m i s (h i s a)

HasLabel : {n : ℕ} → AxisLabels n → Type₀
HasLabel L = Σ[ i ∈ F.Fin _ ] Σ[ s ∈ Side ] active L i s

BoundaryWitness : {N n : ℕ} → Cell N n → Type₀
BoundaryWitness p = Σ[ i ∈ F.Fin _ ] Σ[ s ∈ Side ] Facet i s p

-- This theorem consumes an explicit label witness.  Existence for the
-- actual product labels is a separate norm/margin theorem, not assumed
-- by this module or silently manufactured by the decision procedure.
label-gives-boundary : {N n : ℕ} (L : AxisLabels n) → HasLabel L →
  (p : Cell N n) → LabelsMember L p → BoundaryWitness p
label-gives-boundary L (i , s , a) p m = i , s , m i s a
