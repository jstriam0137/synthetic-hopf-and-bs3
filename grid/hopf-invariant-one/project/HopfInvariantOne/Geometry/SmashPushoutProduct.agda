{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashPushoutProduct where

-- The cofiber of the actual smash pushout-product attachment is the
-- smash of the two actual cofibers. The selected square is the original
-- bifunctor square. Both iterated quotient orders are compared through
-- that one total cofiber. Full quotient and connecting equations are
-- included for the horizontal-first normalization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Quotient
import HopfInvariantOne.Geometry.NaturalSmashCofiber as SmashCof
import HopfInvariantOne.Geometry.SmashCofiberFactorNaturality as Factor
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.IteratedCofiberInterchange as Interchange

module Construction {ℓ : Level} {A A' B B' : Pointed ℓ}
  (f : A →∙ A') (g : B →∙ B') where

  module F = Factor.Construction f g
  module AtB = SmashCof.Left f B
  module AtB' = SmashCof.Left f B'
  module Finish = SmashCof.Right (cofib∙ (f .fst)) g

  module Orders = Interchange.Construction
    ((idfun∙ A ⋀→∙ g) .fst) ((f ⋀→∙ idfun∙ B) .fst)
    ((f ⋀→∙ idfun∙ B') .fst) ((idfun∙ A' ⋀→∙ g) .fst)
    (λ x i → Grid.smash-square f g i .fst x)

  private
    module C = Change.Construction (F.cofiber-map .fst) (F.smash-map .fst)
      (AtB.equivalence .fst) (AtB'.equivalence .fst)
      (λ x i → F.forward-square (~ i) .fst x)
    module Q = Quotient.Construction F.cofiber-map F.smash-map
      AtB.forward AtB'.forward (sym F.forward-square)

  Target : Pointed ℓ
  Target = cofib∙ (f .fst) ⋀∙ cofib∙ (g .fst)

  horizontal-first : cofib∙ (F.cofiber-map .fst) ≃∙ Target
  horizontal-first = compEquiv∙ C.cofiberEquiv Finish.equivalence

  horizontal-forward : cofib∙ (F.cofiber-map .fst) →∙ Target
  horizontal-forward = ≃∙map horizontal-first

  vertical-first : cofib∙ Orders.Second.relative ≃∙ Target
  vertical-first = compEquiv∙ (invEquiv∙ Orders.interchange) horizontal-first

  total-equivalence : cofib∙ Orders.First.attachment ≃∙ Target
  total-equivalence = compEquiv∙ Orders.first-order horizontal-first

  total-forward : cofib∙ Orders.First.attachment →∙ Target
  total-forward = ≃∙map total-equivalence

  quotient-square : horizontal-forward ∘∙ Cof.PointedArrow.quotient F.cofiber-map
    ≡ (idfun∙ (cofib∙ (f .fst)) ⋀→∙ Cof.PointedArrow.quotient g) ∘∙ AtB'.forward
  quotient-square =
    ∘∙-assoc Finish.forward Q.map (Cof.PointedArrow.quotient F.cofiber-map)
    ∙ cong (Finish.forward ∘∙_) Q.quotient-square
    ∙ sym (∘∙-assoc Finish.forward (Cof.PointedArrow.quotient F.smash-map) AtB'.forward)
    ∙ cong (_∘∙ AtB'.forward) Finish.forward-quotient

  ambient-quotient : A' ⋀∙ B' →∙ cofib∙ (F.cofiber-map .fst)
  ambient-quotient = Cof.PointedArrow.quotient F.cofiber-map
    ∘∙ Cof.PointedArrow.quotient F.target-arrow

  ambient-quotient-square : horizontal-forward ∘∙ ambient-quotient
    ≡ Cof.PointedArrow.quotient f ⋀→∙ Cof.PointedArrow.quotient g
  ambient-quotient-square =
    sym (∘∙-assoc horizontal-forward (Cof.PointedArrow.quotient F.cofiber-map)
      (Cof.PointedArrow.quotient F.target-arrow))
    ∙ cong (_∘∙ Cof.PointedArrow.quotient F.target-arrow) quotient-square
    ∙ ∘∙-assoc (idfun∙ (cofib∙ (f .fst)) ⋀→∙ Cof.PointedArrow.quotient g)
        AtB'.forward (Cof.PointedArrow.quotient F.target-arrow)
    ∙ cong ((idfun∙ (cofib∙ (f .fst)) ⋀→∙ Cof.PointedArrow.quotient g) ∘∙_)
        AtB'.forward-quotient
    ∙ sym (⋀→∙-comp (Cof.PointedArrow.quotient f) (idfun∙ (cofib∙ (f .fst)))
        (idfun∙ B') (Cof.PointedArrow.quotient g))
    ∙ cong₂ _⋀→∙_ (∘∙-idʳ (Cof.PointedArrow.quotient f))
        (∘∙-idˡ (Cof.PointedArrow.quotient g))

  order-agreement : ≃∙map vertical-first ∘∙ ≃∙map Orders.interchange
    ≡ horizontal-forward
  order-agreement =
    ∘∙-assoc horizontal-forward (≃∙map (invEquiv∙ Orders.interchange))
      (≃∙map Orders.interchange)
    ∙ cong (horizontal-forward ∘∙_) (≃∙→ret/sec∙ Orders.interchange .fst)
    ∙ ∘∙-idˡ horizontal-forward

  total-order-agreement : ≃∙map vertical-first ∘∙ ≃∙map Orders.second-order
    ≡ total-forward
  total-order-agreement =
    cong (≃∙map vertical-first ∘∙_) (sym Orders.common-comparison)
    ∙ sym (∘∙-assoc (≃∙map vertical-first) (≃∙map Orders.interchange)
        (≃∙map Orders.first-order))
    ∙ cong (_∘∙ ≃∙map Orders.first-order) order-agreement

  -- This is the actual boundary of id_(cofib f) smash g, transported only
  -- by the already checked right-factor smash/cofiber equivalence.
  right-boundary : Target →∙ Susp∙ (typ (cofib∙ (f .fst) ⋀∙ B))
  right-boundary = Cof.connecting∙ (F.smash-map .fst) ∘∙ Finish.backward

  private
    cancel-finish : Finish.backward ∘∙ horizontal-forward ≡ Q.map
    cancel-finish =
      sym (∘∙-assoc Finish.backward Finish.forward Q.map)
      ∙ cong (_∘∙ Q.map) Finish.backward-forward
      ∙ ∘∙-idʳ Q.map

  right-boundary-first : right-boundary ∘∙ horizontal-forward
    ≡ suspFun∙ (AtB.forward .fst) ∘∙ Cof.connecting∙ (F.cofiber-map .fst)
  right-boundary-first =
    ∘∙-assoc (Cof.connecting∙ (F.smash-map .fst)) Finish.backward horizontal-forward
    ∙ cong (Cof.connecting∙ (F.smash-map .fst) ∘∙_) cancel-finish
    ∙ Cof.connecting-natural∙ (F.cofiber-map .fst) (F.smash-map .fst)
        (AtB.forward .fst) (AtB'.forward .fst)
        (λ x i → F.forward-square (~ i) .fst x)

  right-boundary-total : right-boundary ∘∙ total-forward
    ≡ suspFun∙ (AtB.forward .fst)
      ∘∙ (suspFun∙ Orders.First.collapse ∘∙ Cof.connecting∙ Orders.First.attachment)
  right-boundary-total =
    sym (∘∙-assoc right-boundary horizontal-forward (≃∙map Orders.first-order))
    ∙ cong (_∘∙ ≃∙map Orders.first-order) right-boundary-first
    ∙ ∘∙-assoc (suspFun∙ (AtB.forward .fst)) (Cof.connecting∙ (F.cofiber-map .fst))
        (≃∙map Orders.first-order)
    ∙ cong (suspFun∙ (AtB.forward .fst) ∘∙_) Orders.first-connecting
