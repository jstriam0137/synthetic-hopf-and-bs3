{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.ConstantRestrictionEquiv17 where

-- Equivalence laws for constant cochains, checked on neutral predicates
-- before actual wall rooms are substituted.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Foundations.EquivalenceTransport as Equivalences

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; const17; res17; res-constant17)

  abstract
    coefficient : (X : Type ℓ) (U V : Cell → Type ℓ)
      (j : (p : Cell) → U p → V p) →
      isEquiv (C.const17 U {X = X}) →
      isEquiv (C.res17 j ∘ C.const17 V {X = X})
    coefficient X U V j good = good

    restriction : (X : Type ℓ) (U V : Cell → Type ℓ)
      (j : (p : Cell) → U p → V p) →
      isEquiv (C.const17 U {X = X}) →
      isEquiv (C.const17 V {X = X}) → isEquiv (C.res17 j {X = X})
    restriction X U V j low high = Equivalences.cancelReference
      {P = X} {A = C.Cochain17 V X} {B = C.Cochain17 U X}
      (C.const17 V {X = X}) (C.res17 j {X = X}) (C.const17 U {X = X})
      (C.res-constant17 {X = X} {U = U} {V = V} j) high low
