{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.GraphCoordinateEquivalence where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F

make : {ℓ : Level} (V E : Type ℓ) → (E → V) → (E → V) → R.Diagram ℓ
R.Vertices (make V E l r) = V
R.Edges (make V E l r) = E
R.source (make V E l r) = l
R.target (make V E l r) = r

coordinate : {ℓ : Level} {V E V' E' : Type ℓ}
  (ev : V ≃ V') (ee : E ≃ E') (l r : E → V) (l' r' : E' → V')
  → ((e : E) → fst ev (l e) ≡ l' (fst ee e))
  → ((e : E) → fst ev (r e) ≡ r' (fst ee e))
  → F.Morphism (make V E l r) (make V' E' l' r')
F.vertices (coordinate ev ee l r l' r' p q) = fst ev
F.edges (coordinate ev ee l r l' r' p q) = fst ee
F.left (coordinate ev ee l r l' r' p q) = p
F.right (coordinate ev ee l r l' r' p q) = q

abstract
  same-labels : {ℓ : Level} {V E : Type ℓ} (l r l' r' : E → V)
    (p : (e : E) → l e ≡ l' e) (q : (e : E) → r e ≡ r' e)
    → isEquiv (F.realize (coordinate (idEquiv V) (idEquiv E) l r l' r' p q))
  same-labels {V = V} {E = E} l r l' r' p q = J
    (λ l' p → (r' : E → V) (q : (e : E) → r e ≡ r' e)
      → isEquiv (F.realize (coordinate (idEquiv V) (idEquiv E) l r l' r'
        (λ e i → p i e) q))) base (funExt p) r' q
    where
    base : (r' : E → V) (q : (e : E) → r e ≡ r' e)
      → isEquiv (F.realize (coordinate (idEquiv V) (idEquiv E) l r l r' (λ _ → refl) q))
    base r' q = J (λ r' q → isEquiv (F.realize
      (coordinate (idEquiv V) (idEquiv E) l r l r' (λ _ → refl) (λ e i → q i e))))
      (subst isEquiv (sym (funExt (F.realize-identity (make V E l r))))
        (snd (idEquiv (R.Realization (make V E l r))))) (funExt q)

  coordinate-is-equiv : {ℓ : Level} {V E V' E' : Type ℓ}
    (ev : V ≃ V') (ee : E ≃ E') (l r : E → V) (l' r' : E' → V')
    (p : (e : E) → fst ev (l e) ≡ l' (fst ee e))
    (q : (e : E) → fst ev (r e) ≡ r' (fst ee e))
    → isEquiv (F.realize (coordinate ev ee l r l' r' p q))
  coordinate-is-equiv {E = E} {V' = V'} {E' = E'} ev = EquivJ
    (λ V ev → {E : _} (ee : E ≃ E') (l r : E → V) (l' r' : E' → V')
      (p : (e : E) → fst ev (l e) ≡ l' (fst ee e))
      (q : (e : E) → fst ev (r e) ≡ r' (fst ee e))
      → isEquiv (F.realize (coordinate ev ee l r l' r' p q)))
    (EquivJ (λ E ee → (l r : E → V') (l' r' : E' → V')
      (p : (e : E) → l e ≡ l' (fst ee e)) (q : (e : E) → r e ≡ r' (fst ee e))
      → isEquiv (F.realize (coordinate (idEquiv V') ee l r l' r' p q))) same-labels) ev {E = E}

module Relabel {ℓ : Level} (D E : R.Diagram ℓ)
  (ev : R.Vertices D ≃ R.Vertices E) (ee : R.Edges D ≃ R.Edges E)
  (p : (d : R.Edges D) → fst ev (R.source D d) ≡ R.source E (fst ee d))
  (q : (d : R.Edges D) → fst ev (R.target D d) ≡ R.target E (fst ee d)) where
  morphism : F.Morphism D E
  morphism = coordinate ev ee (R.source D) (R.target D) (R.source E) (R.target E) p q
  equivalence : R.Realization D ≃ R.Realization E
  equivalence = F.realize morphism , coordinate-is-equiv ev ee
    (R.source D) (R.target D) (R.source E) (R.target E) p q
