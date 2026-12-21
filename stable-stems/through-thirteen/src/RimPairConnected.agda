{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairConnected where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; compEquiv; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
import JamesPair

-- A 13-connected choice of the pair S⁷ ∨ S¹⁰ → F. The cofiber
-- has a single description both as the relative term of this pair
-- and as the cone on the second axis in the quotient by the first.
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Sigma using (fiberProjIso)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import RimDesuspension public using (F; module Pair; axis)
open JamesPair using (W)
import PairCofiber
import RimSphere as R

abstract
  connected : isConnected 8 (typ W)
  connected = isConnectedFun→isConnected 8
    (isConnectedFunCancel (P.inr {f = λ _ → ptSn 7} {g = λ _ → ptSn 10}) (λ _ → tt) 7
      (inrConnected 7 (λ _ → ptSn 7) (λ _ → ptSn 10) (isConnectedPoint 7 (sphereConnected 7) _))
      (isConnected→isConnectedFun 8 (isConnectedSubtr 8 3 (sphereConnected 10))))

module At (v : S₊∙ 10 →∙ F) where
  h = Pair.f v
  t = Pair.j ∘∙ v
  C = P.cofib∙ (fst h)
  module B = Cogap h

  abstract
    quotient : typ C ≃ P.cofib (fst t)
    quotient = PairCofiber.At.quotient (S₊∙ 7) (S₊∙ 10) (fst h)

    basic : isConnectedFun 10 (fst h)
    basic = isConnectedFunCancel P.inl (fst h) 9
      (inlConnected 9 (λ _ → ptSn 7) (λ _ → ptSn 10)
        (isConnectedFunSubtr 9 1 _ (isConnectedPoint 10 (sphereConnected 10) _)))
      R.M.rim-connected

    accurate : isConnectedFun 13 (fst t) → isConnected 14 (typ C)
    accurate c = subst (isConnected 14) (sym (ua quotient)) (isConnectedCofib 12 {f = fst t} c)

    compare : isConnected 14 (typ C) → isConnectedFun 13 (fst h)
    compare c = isConnectedComp fst (fst B.cogap) 13
      (λ z → isConnectedRetractFromIso 13
        (invIso (fiberProjIso _ (λ x → fst B.quotient x ≡ pt C) z)) (isConnectedPath 13 c _ _))
      (isConnectedFunSubtr 13 3 _ (B.Connectivity.cogap-connected 7 9 connected basic))

    improve : isConnectedFun 13 (fst t) → isConnectedFun 13 (fst h)
    improve c = compare (accurate c)

    relative : isConnectedFun 13 (fst h) → isConnectedFun 19 (fst B.relative-loop)
    relative c = B.Connectivity.relative-loop-connected 7 12 connected c

abstract
  high : T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] isConnectedFun 13 (fst (Pair.f v)) ∥₁
  high = T.map (λ { (v , c) → v , At.improve v c }) axis
