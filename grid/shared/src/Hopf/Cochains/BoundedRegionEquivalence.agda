{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoundedRegionEquivalence where

-- Two ordinary propositional region predicates with inclusions in both
-- directions have equivalent section spaces.  The forward/backward maps
-- are literally the existing restrictions; their inverse laws use paths
-- in the membership propositions, never strict proof irrelevance.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where

  module C = Cochains.Construction Cell proper inclusive weaken rank

  module Regions (U V : Cell → Type ℓ)
    (propU : (p : Cell) → isProp (U p))
    (propV : (p : Cell) → isProp (V p))
    (j : (p : Cell) → U p → V p)
    (k : (p : Cell) → V p → U p)
    (X : Type ℓ) where

    abstract
      section9 : (s : C.Cochain9 U X) → C.res9 j (C.res9 k s) ≡ s
      section9 s = C.res-compose9 j k s
        ∙ (λ i → C.res9 (λ p u → propU p (k p (j p u)) u i) s)
        ∙ C.res-id9 U s

      retract9 : (s : C.Cochain9 V X) → C.res9 k (C.res9 j s) ≡ s
      retract9 s = C.res-compose9 k j s
        ∙ (λ i → C.res9 (λ p u → propV p (j p (k p u)) u i) s)
        ∙ C.res-id9 V s

    restrictionIso9 : Iso (C.Cochain9 V X) (C.Cochain9 U X)
    Iso.fun restrictionIso9 = C.res9 j
    Iso.inv restrictionIso9 = C.res9 k
    Iso.sec restrictionIso9 = section9
    Iso.ret restrictionIso9 = retract9

    restrictionEquiv9 : C.Cochain9 V X ≃ C.Cochain9 U X
    restrictionEquiv9 = isoToEquiv restrictionIso9

    abstract
      section10 : (s : C.Cochain10 U X) → C.res10 j (C.res10 k s) ≡ s
      section10 s = C.res-compose10 j k s
        ∙ (λ i → C.res10 (λ p u → propU p (k p (j p u)) u i) s)
        ∙ C.res-id10 U s

      retract10 : (s : C.Cochain10 V X) → C.res10 k (C.res10 j s) ≡ s
      retract10 s = C.res-compose10 k j s
        ∙ (λ i → C.res10 (λ p u → propV p (j p (k p u)) u i) s)
        ∙ C.res-id10 V s

    restrictionIso10 : Iso (C.Cochain10 V X) (C.Cochain10 U X)
    Iso.fun restrictionIso10 = C.res10 j
    Iso.inv restrictionIso10 = C.res10 k
    Iso.sec restrictionIso10 = section10
    Iso.ret restrictionIso10 = retract10

    restrictionEquiv10 : C.Cochain10 V X ≃ C.Cochain10 U X
    restrictionEquiv10 = isoToEquiv restrictionIso10

    abstract
      section17 : (s : C.Cochain17 U X) → C.res17 j (C.res17 k s) ≡ s
      section17 s = C.res-compose17 j k s
        ∙ (λ i → C.res17 (λ p u → propU p (k p (j p u)) u i) s)
        ∙ C.res-id17 U s

      retract17 : (s : C.Cochain17 V X) → C.res17 k (C.res17 j s) ≡ s
      retract17 s = C.res-compose17 k j s
        ∙ (λ i → C.res17 (λ p u → propV p (j p (k p u)) u i) s)
        ∙ C.res-id17 V s

    restrictionIso17 : Iso (C.Cochain17 V X) (C.Cochain17 U X)
    Iso.fun restrictionIso17 = C.res17 j
    Iso.inv restrictionIso17 = C.res17 k
    Iso.sec restrictionIso17 = section17
    Iso.ret restrictionIso17 = retract17

    restrictionEquiv17 : C.Cochain17 V X ≃ C.Cochain17 U X
    restrictionEquiv17 = isoToEquiv restrictionIso17

