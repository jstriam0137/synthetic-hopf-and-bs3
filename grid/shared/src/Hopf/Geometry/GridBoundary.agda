{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridBoundary where

-- The finite cube boundary, as an ordinary hProp region of cells.
-- Multiple maximum-face witnesses are propositionally truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz)
open import Cubical.Data.Nat.Order using (_<_; isProp≤; suc-≤-suc; <≤-trans; ≤-sucℕ)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridLabels using
  (AxisLabels; HasLabel; LabelsMember; BoundaryWitness; label-gives-boundary)

private
  some-fin-dec : ∀ {ℓ} {n : ℕ} (P : F.Fin n → Type ℓ) →
    ((i : F.Fin n) → Dec (P i)) → Dec (Σ[ i ∈ F.Fin n ] P i)
  some-fin-dec {n = zero} P d = no λ { (() , _) }
  some-fin-dec {n = suc n} P d with d F.zero | some-fin-dec (λ i → P (F.suc i)) (λ i → d (F.suc i))
  ... | yes p | _ = yes (F.zero , p)
  ... | no p | yes (i , q) = yes (F.suc i , q)
  ... | no p | no q = no λ { (F.zero , a) → p a ; (F.suc i , a) → q (i , a) }

  some-side-dec : ∀ {ℓ} (P : Side → Type ℓ) →
    ((s : Side) → Dec (P s)) → Dec (Σ[ s ∈ Side ] P s)
  some-side-dec P d with d low | d high
  ... | yes l | _ = yes (low , l)
  ... | no l | yes h = yes (high , h)
  ... | no l | no h = no λ { (low , p) → l p ; (high , p) → h p }

Boundary : {N n : ℕ} → Cell N n → Type₀
Boundary p = PT.∥ BoundaryWitness p ∥₁

boundary-prop : {N n : ℕ} (p : Cell N n) → isProp (Boundary p)
boundary-prop p = PT.squash₁

boundary-witness-dec : {N n : ℕ} (p : Cell N n) → Dec (BoundaryWitness p)
boundary-witness-dec p = some-fin-dec _ λ i → some-side-dec _ λ s → facet-dec i s p

boundary-dec : {N n : ℕ} (p : Cell N n) → Dec (Boundary p)
boundary-dec p with boundary-witness-dec p
... | yes h = yes PT.∣ h ∣₁
... | no h = no (PT.rec Empty.isProp⊥ h)

boundary-down : {N n : ℕ} {p q : Cell N n} → Face p q → Boundary q → Boundary p
boundary-down h = PT.map λ { (i , s , m) → i , s , facet-down i s h m }

facet-rank : {N n : ℕ} (i : F.Fin n) (s : Side) (p : Cell N n) →
  Facet i s p → rank p < n
facet-rank {n = suc n} F.zero s (vertex j ∷ ps) h = suc-≤-suc (rank-bound ps)
facet-rank {n = suc n} F.zero s (edge j ∷ ps) h = Empty.rec (snotz (cong line-rank h))
facet-rank {n = suc n} (F.suc i) s (vertex j ∷ ps) h =
  <≤-trans (facet-rank i s ps h) ≤-sucℕ
facet-rank {n = suc n} (F.suc i) s (edge j ∷ ps) h =
  suc-≤-suc (facet-rank i s ps h)

boundary-rank : {N n : ℕ} (p : Cell N n) → Boundary p → rank p < n
boundary-rank p = PT.rec isProp≤ λ { (i , s , h) → facet-rank i s p h }

BoundaryCell : ℕ → ℕ → Type₀
BoundaryCell N n = Σ[ p ∈ Cell N n ] Boundary p

boundary-cell-set : (N n : ℕ) → isSet (BoundaryCell N n)
boundary-cell-set N n = isSetΣ (cell-set N n) (λ p → isProp→isSet (boundary-prop p))

labels-inside-boundary : {N n : ℕ} (L : AxisLabels n) → HasLabel L →
  (p : Cell N n) → LabelsMember L p → Boundary p
labels-inside-boundary L h p m = PT.∣ label-gives-boundary L h p m ∣₁
