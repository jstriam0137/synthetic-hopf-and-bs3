{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerTensorQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙; inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Quot
import HopfInvariantOne.Geometry.SmashInnerTensorSource as Source
import HopfInvariantOne.Geometry.SmashInnerCofiberOrder as Order

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module S = Source.At f g using (module K; module N; module Fin; e₂; e₃; m)
  module O = Order.At f g using (module P; middle; normal; computes)
  module Q = Quot.Construction S.N.relative S.N.smash S.N.S.forward S.N.T.forward S.N.natural
  natural = compEquiv∙ S.e₂ S.e₃
  pinned = O.P.vertical-first
  alignment = compEquiv∙ (invEquiv∙ natural) pinned
  p = ≃∙map pinned
  a = ≃∙map alignment
  v = ≃∙map natural
  q = Cof.PointedArrow.quotient f ⋀→∙ idfun∙ (cofib∙ (g .fst))
  in-layer = Cof.PointedArrow.quotient S.N.relative

  private
    compares : a ∘∙ v ≡ p
    compares = ∘∙-assoc p (≃∙map (invEquiv∙ natural)) v
      ∙ cong (p ∘∙_) (≃∙→ret/sec∙ natural .fst) ∙ ∘∙-idˡ p

    quotient : v ∘∙ in-layer ≡ q ∘∙ S.N.T.forward
    quotient = ∘∙-assoc S.Fin.forward S.m in-layer
      ∙ cong (S.Fin.forward ∘∙_) Q.quotient-square
      ∙ sym (∘∙-assoc S.Fin.forward (Cof.PointedArrow.quotient S.N.smash) S.N.T.forward)
      ∙ cong (_∘∙ S.N.T.forward) S.Fin.forward-quotient

  computes : (x : typ O.middle) → O.normal x ≡ a .fst (q .fst (S.N.T.forward .fst x))
  computes x = sym (O.computes x)
    ∙ (λ t → compares (~ t) .fst (inr x))
    ∙ cong (a .fst) (λ t → quotient t .fst x)
