{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberConnecting where

-- A specified suspension/smash equivalence with the actual cofiber
-- connecting equation. It is constructed using the terminal arrow and
-- the already proved arrow naturality, so no boundary compatibility is
-- inferred from the mere equivalence type of suspension and smash.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (Unit*∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp; ⋀→∙-idfun)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberContractibleTarget as Contractible
import HopfInvariantOne.Geometry.SmashZero as Zero
import HopfInvariantOne.Geometry.SmashCongruence as SmashEquiv
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Canonical
import HopfInvariantOne.Geometry.SmashCofiberArrowNaturality as Natural

private variable ℓ : Level

unit-left-contractible : (B : Pointed ℓ) → isContr (typ (Unit*∙ {ℓ} ⋀∙ B))
unit-left-contractible B = pt X , λ x i →
  isContr→isProp (Zero.unit-left-maps B X) (const∙ X X) (idfun∙ X) i .fst x
  where X = Unit*∙ ⋀∙ B

module SuspensionSmash (A B : Pointed ℓ) where
  module L = Canonical.Left {A = A} {A' = Unit*∙} (Zero.to-unit A) B
  module D = Contractible.Construction
    ((_⋀→∙_ {A = A} {B = B} (Zero.to-unit A) (idfun∙ B)) .fst)
    (unit-left-contractible B)
  module E = SmashEquiv.Construction (Contractible.Terminal.equivalence (typ A)) (idEquiv∙ B)

  equivalence : Susp∙ (typ (A ⋀∙ B)) ≃∙ (Susp∙ (typ A) ⋀∙ B)
  equivalence = compEquiv∙ (invEquiv∙ D.equivalence) (compEquiv∙ L.equivalence E.equivalence)

  forward : Susp∙ (typ (A ⋀∙ B)) →∙ (Susp∙ (typ A) ⋀∙ B)
  forward = ≃∙map equivalence

  computes : forward ∘∙ Cof.connecting∙ ((Zero.to-unit A ⋀→∙ idfun∙ B) .fst)
    ≡ (Cof.connecting∙ (Zero.to-unit A .fst) ⋀→∙ idfun∙ B) ∘∙ L.forward
  computes =
    ∘∙-assoc (E.forward ∘∙ L.forward) (≃∙map (invEquiv∙ D.equivalence))
      (Cof.connecting∙ ((Zero.to-unit A ⋀→∙ idfun∙ B) .fst))
    ∙ cong ((E.forward ∘∙ L.forward) ∘∙_) (≃∙→ret/sec∙ D.equivalence .fst)
    ∙ ∘∙-idˡ (E.forward ∘∙ L.forward)

module Left {A A' : Pointed ℓ} (f : A →∙ A') (B : Pointed ℓ) where
  module S = SuspensionSmash A B
  module C = Canonical.Left f B

  private
    to-terminal-square : Zero.to-unit A' ∘∙ f ≡ Zero.to-unit A ∘∙ idfun∙ A
    to-terminal-square = Zero.constant-compose f ∙ sym (∘∙-idˡ (Zero.to-unit A))
    module N = Natural.Construction f (Zero.to-unit A)
      (idfun∙ A) (Zero.to-unit A') to-terminal-square B

    plain-boundary : Cof.connecting∙ (Zero.to-unit A .fst) ∘∙ N.Plain.map
      ≡ Cof.connecting∙ (f .fst)
    plain-boundary = Cof.connecting-natural∙ (f .fst) (Zero.to-unit A .fst)
      (idfun∙ A .fst) (Zero.to-unit A' .fst) N.Plain.square-at
      ∙ cong (_∘∙ Cof.connecting∙ (f .fst)) (Contractible.suspension-id (typ A))
      ∙ ∘∙-idʳ (Cof.connecting∙ (f .fst))

    smash-boundary : Cof.connecting∙ ((Zero.to-unit A ⋀→∙ idfun∙ B) .fst) ∘∙ N.Smashed.map
      ≡ Cof.connecting∙ ((f ⋀→∙ idfun∙ B) .fst)
    smash-boundary = Cof.connecting-natural∙
      ((f ⋀→∙ idfun∙ B) .fst) ((Zero.to-unit A ⋀→∙ idfun∙ B) .fst)
      ((idfun∙ A ⋀→∙ idfun∙ B) .fst) ((Zero.to-unit A' ⋀→∙ idfun∙ B) .fst)
      N.Smashed.square-at
      ∙ cong (_∘∙ Cof.connecting∙ ((f ⋀→∙ idfun∙ B) .fst))
          (cong (λ q → suspFun∙ (q .fst)) ⋀→∙-idfun
           ∙ Contractible.suspension-id (typ (A ⋀∙ B)))
      ∙ ∘∙-idʳ (Cof.connecting∙ ((f ⋀→∙ idfun∙ B) .fst))

    coefficient-boundary : S.E.forward ∘∙ (N.Plain.map ⋀→∙ idfun∙ B)
      ≡ Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ B
    coefficient-boundary =
      sym (⋀→∙-comp N.Plain.map (Cof.connecting∙ (Zero.to-unit A .fst))
        (idfun∙ B) (idfun∙ B))
      ∙ cong₂ _⋀→∙_ plain-boundary (∘∙-idˡ (idfun∙ B))

  connecting-square : S.forward ∘∙ Cof.connecting∙ ((f ⋀→∙ idfun∙ B) .fst)
    ≡ (Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ B) ∘∙ C.forward
  connecting-square =
    cong (S.forward ∘∙_) (sym smash-boundary)
    ∙ sym (∘∙-assoc S.forward
        (Cof.connecting∙ ((Zero.to-unit A ⋀→∙ idfun∙ B) .fst)) N.Smashed.map)
    ∙ cong (_∘∙ N.Smashed.map) S.computes
    ∙ ∘∙-assoc S.E.forward S.L.forward N.Smashed.map
    ∙ cong (S.E.forward ∘∙_) (sym N.forward-square)
    ∙ sym (∘∙-assoc S.E.forward (N.Plain.map ⋀→∙ idfun∙ B) C.forward)
    ∙ cong (_∘∙ C.forward) coefficient-boundary

  inverse-connecting-square : S.forward
      ∘∙ (Cof.connecting∙ ((f ⋀→∙ idfun∙ B) .fst) ∘∙ C.backward)
    ≡ Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ B
  inverse-connecting-square =
    sym (∘∙-assoc S.forward (Cof.connecting∙ ((f ⋀→∙ idfun∙ B) .fst)) C.backward)
    ∙ cong (_∘∙ C.backward) connecting-square
    ∙ ∘∙-assoc (Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ B) C.forward C.backward
    ∙ cong ((Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ B) ∘∙_) C.forward-backward
    ∙ ∘∙-idˡ (Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ B)
