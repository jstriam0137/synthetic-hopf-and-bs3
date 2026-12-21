{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairKernel where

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
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Iso; 1π')
import JamesPair

-- The bottom contribution in degree 18 vanishes. The boundary
-- embeds into the subgroup of the third stem killed by degree two.
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Int.Base using (abs; pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StableStems.Vanishing using (fourth-stem)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import CellObstruction using (Degree; module Arithmetic)
open import RimPairMoore using (V; Model; Target)
import FibreConeExcision as Ex
open IsGroupHom

import RimMoorePeriod

abstract
  moore : (g : S₊ 14 → S₊ 14) → abs (degree 14 g) ≡ 2 → Exponent 2 (π'Gr 17 (P.cofib∙ g))
  moore = RimMoorePeriod.moore (fourth-stem 8)

  connected : (g : S₊ 14 → S₊ 14) → isConnected 15 (P.cofib g)
  connected g = isConnectedCofib 13 {f = g} (isConnectedFunCancel' g (λ _ → tt) 14
    (isConnected→isConnectedFun 15 (sphereConnected 14))
    (isConnected→isConnectedFun 14 (isConnectedSubtr 14 1 (sphereConnected 14))))

module At (v : V) (m : Model v) (p : fst (snd (snd m)) (P.inl tt) ≡ north) where
  S : Pointed₀
  S = Target v , north
  f : P.cofib∙ (fst m) →∙ S
  f = fst (snd (snd m)) , p
  module E = Ex.Attachment 17 14 5 refl (connected (fst m)) f
    (isConnectedFunSubtr 6 11 _ (snd (snd (snd m))))
  open E public using (j; Y)

  abstract
    kernel : (x : π' 18 S) → isInKer (π'∘∙Hom 17 j) x →
      pos 2 ℤ[ π'Gr 17 S ]· x ≡ 1π' 18
    kernel x z = T.rec (ST.squash₂ _ _) (λ { (u , t) →
      cong (pos 2 ℤ[ π'Gr 17 S ]·_) (sym t) ∙ sym (homPresℤ· (π'∘∙Hom 17 f) u (pos 2))
        ∙ cong (fst (π'∘∙Hom 17 f)) (moore (fst m) (fst (snd m)) u) ∙ pres1 (snd (π'∘∙Hom 17 f)) })
      (E.kernel x z)
