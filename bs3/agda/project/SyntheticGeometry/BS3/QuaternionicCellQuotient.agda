{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.QuaternionicCellQuotient where

-- Successor cell quotient and the actual classifier's truncation map.
-- Cubical h-level 4+n*4 corresponds to Rocq Tr(2+n*4).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import Cubical.Functions.Fibration as Fibration
import SyntheticGeometry.PathProjective as PathProjective
import SyntheticGeometry.QuaternionicProjectiveSpace as Quaternionic
import SyntheticGeometry.BS3.CayleyPlane as Cayley

module Cells {ℓ : Level} (B : Pointed ℓ) where
  module Q = PathProjective.Projective (typ B) (pt B)
    using (HP; coordinates; inclusion; classifier; Total; projection; module Successor)

  quotient : (n : ℕ) → Pointed ℓ
  quotient n = P.cofib∙ (Q.inclusion n)

  successor-cofiber : (n : ℕ) → Q.HP (suc n) ≃ P.cofib (Q.projection n)
  successor-cofiber n = compEquiv (Q.Successor.successor n)
    (P.symPushout (Q.projection n) (λ _ → tt))

  on-inclusion : (n : ℕ) (x : Q.HP n)
    → successor-cofiber n .fst (Q.inclusion n x) ≡ P.inr x
  on-inclusion n x = refl

  collapse-successor : (n : ℕ) → quotient n ≃∙ P.cofib∙ (P.cfcod (Q.projection n))
  collapse-successor n = P.pushoutEquiv (λ _ → tt) (Q.inclusion n)
    (λ _ → tt) (P.cfcod (Q.projection n)) (idEquiv (Q.HP n)) (idEquiv Unit)
    (successor-cofiber n) refl (funExt (on-inclusion n)) , refl

  suspended-total : (n : ℕ) → quotient n ≃∙ (S.Susp (Q.Total n) , S.north)
  suspended-total n = compEquiv∙ (collapse-successor n) (Cayley.Quotient.pointed-quotient (Q.projection n))

  module WithSphere (quaternions : ((pt B ≡ pt B) , refl) ≃∙ S₊∙ 3) where
    module H = Quaternionic.Quaternionic (typ B) (pt B) quaternions
      using (sphere-total; coordinate-sphere)

    cell : (n : ℕ) → quotient n ≃∙ S₊∙ (4 + n · 4)
    cell n = compEquiv∙ (suspended-total n)
      (isoToEquiv (S.IsoType→IsoSusp (equivToIso (H.sphere-total n))) , refl)

    fiber-at-point : (n : ℕ) → fiber (Q.classifier n) (pt B) ≃ S₊ (3 + n · 4)
    fiber-at-point n = compEquiv (Fibration.fiberEquiv (Q.coordinates n) (pt B)) (H.coordinate-sphere n)

    module Connected (connected : isConnected 2 (typ B)) where
      classifier-connected : (n : ℕ) → isConnectedFun (4 + n · 4) (Q.classifier n)
      classifier-connected n b = Tr.rec isPropIsContr
        (λ p → subst (λ b → isConnected (4 + n · 4) (fiber (Q.classifier n) b)) p at-point)
        (isConnectedPath 1 connected (pt B) b .fst)
        where
        at-point : isConnected (4 + n · 4) (fiber (Q.classifier n) (pt B))
        at-point = isConnectedRetractFromIso (4 + n · 4)
          (equivToIso (fiber-at-point n)) (sphereConnected (3 + n · 4))

      truncation-equiv : (n : ℕ) → Tr.∥ Q.HP n ∥ (4 + n · 4) ≃ Tr.∥ typ B ∥ (4 + n · 4)
      truncation-equiv n = connectedTruncEquiv (4 + n · 4) (Q.classifier n) (classifier-connected n)

      truncation-map : (n : ℕ) (x : Tr.∥ Q.HP n ∥ (4 + n · 4))
        → truncation-equiv n .fst x ≡ Tr.map (Q.classifier n) x
      truncation-map n x = refl
