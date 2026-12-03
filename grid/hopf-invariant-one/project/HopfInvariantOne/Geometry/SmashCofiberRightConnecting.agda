{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberRightConnecting where

-- The right-factor connecting equation, with the suspension/smash
-- equivalence obtained by the actual symmetry maps. It applies to the
-- same canonical right-factor cofiber equivalence used in the quotient
-- and pushout-product computations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (congSuspEquiv)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; ⋀comm→; ⋀comm→∙; ⋀CommIso)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Arrow
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Canonical
import HopfInvariantOne.Geometry.SmashCofiberConnecting as Left

private variable ℓ : Level

module SuspensionSmashRight (A B : Pointed ℓ) where
  module L = Left.SuspensionSmash B A

  source-symmetry : Susp∙ (typ (A ⋀∙ B)) ≃∙ Susp∙ (typ (B ⋀∙ A))
  source-symmetry = congSuspEquiv (isoToEquiv ⋀CommIso) , refl

  target-symmetry : Susp∙ (typ B) ⋀∙ A ≃∙ A ⋀∙ Susp∙ (typ B)
  target-symmetry = isoToEquiv ⋀CommIso , refl

  equivalence : Susp∙ (typ (A ⋀∙ B)) ≃∙ (A ⋀∙ Susp∙ (typ B))
  equivalence = compEquiv∙ (compEquiv∙ source-symmetry L.equivalence) target-symmetry

  forward : Susp∙ (typ (A ⋀∙ B)) →∙ (A ⋀∙ Susp∙ (typ B))
  forward = ≃∙map equivalence

module Right (A : Pointed ℓ) {B B' : Pointed ℓ} (g : B →∙ B') where
  module S = SuspensionSmashRight A B
  module L = Left.Left g A
  module C = Canonical.Right A g
  private
    right-arrow = idfun∙ A ⋀→∙ g
    left-arrow = g ⋀→∙ idfun∙ A
    module Swap = Arrow.Construction right-arrow left-arrow
      ⋀comm→∙ ⋀comm→∙ (⋀comm-sq (idfun∙ A) g)

    boundary-swap : Cof.connecting∙ (left-arrow .fst) ∘∙ Swap.map
      ≡ suspFun∙ (⋀comm→ {A = A} {B = B}) ∘∙ Cof.connecting∙ (right-arrow .fst)
    boundary-swap = Cof.connecting-natural∙ (right-arrow .fst) (left-arrow .fst)
      ⋀comm→ ⋀comm→ (λ x i → ⋀comm-sq (idfun∙ A) g i .fst x)

    final-symmetry : Susp∙ (typ B) ⋀∙ A →∙ A ⋀∙ Susp∙ (typ B)
    final-symmetry = ⋀comm→∙

    suspended-symmetry : Susp∙ (typ (A ⋀∙ B)) →∙ Susp∙ (typ (B ⋀∙ A))
    suspended-symmetry = suspFun∙ ⋀comm→

    smash-boundary = Cof.connecting∙ (g .fst) ⋀→∙ idfun∙ A

  connecting-square : S.forward ∘∙ Cof.connecting∙ (right-arrow .fst)
    ≡ (idfun∙ A ⋀→∙ Cof.connecting∙ (g .fst)) ∘∙ C.forward
  connecting-square =
    ∘∙-assoc final-symmetry (S.L.forward ∘∙ suspended-symmetry)
      (Cof.connecting∙ (right-arrow .fst))
    ∙ cong (final-symmetry ∘∙_)
        (∘∙-assoc S.L.forward suspended-symmetry (Cof.connecting∙ (right-arrow .fst)))
    ∙ cong (λ q → final-symmetry ∘∙ (S.L.forward ∘∙ q)) (sym boundary-swap)
    ∙ cong (final-symmetry ∘∙_)
        (sym (∘∙-assoc S.L.forward (Cof.connecting∙ (left-arrow .fst)) Swap.map))
    ∙ cong (λ q → final-symmetry ∘∙ (q ∘∙ Swap.map)) L.connecting-square
    ∙ cong (final-symmetry ∘∙_) (∘∙-assoc smash-boundary L.C.forward Swap.map)
    ∙ sym (∘∙-assoc final-symmetry smash-boundary (L.C.forward ∘∙ Swap.map))
    ∙ cong (_∘∙ (L.C.forward ∘∙ Swap.map)) (⋀comm-sq (Cof.connecting∙ (g .fst)) (idfun∙ A))
    ∙ ∘∙-assoc (idfun∙ A ⋀→∙ Cof.connecting∙ (g .fst)) ⋀comm→∙
        (L.C.forward ∘∙ Swap.map)

  inverse-connecting-square : S.forward
      ∘∙ (Cof.connecting∙ (right-arrow .fst) ∘∙ C.backward)
    ≡ idfun∙ A ⋀→∙ Cof.connecting∙ (g .fst)
  inverse-connecting-square =
    sym (∘∙-assoc S.forward (Cof.connecting∙ (right-arrow .fst)) C.backward)
    ∙ cong (_∘∙ C.backward) connecting-square
    ∙ ∘∙-assoc (idfun∙ A ⋀→∙ Cof.connecting∙ (g .fst)) C.forward C.backward
    ∙ cong ((idfun∙ A ⋀→∙ Cof.connecting∙ (g .fst)) ∘∙_) C.forward-backward
    ∙ ∘∙-idˡ (idfun∙ A ⋀→∙ Cof.connecting∙ (g .fst))
