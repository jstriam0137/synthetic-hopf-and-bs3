{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairCofiber where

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

-- Killing both arms of a wedge agrees with killing them in turn.
-- Only the restriction to the two arms matters for this comparison.
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Unit using (isContrUnit)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.HITs.Wedge using (_⋁_; cofibInl-⋁)
import HopfInvariantOne.Geometry.CofiberPushoutMap as Square

private
  term : {A : Type₀} → A → Unit
  term _ = tt

  vertex : {A : Type₀} → P.cofib (idfun A) ≃ Unit
  vertex = invEquiv (P.pushoutIdfunEquiv term)

module At (X Y : Pointed₀) {F : Type₀} (h : X ⋁ Y → F) where
  l : typ X → X ⋁ Y
  l = P.inl
  r : typ X → F
  r = h ∘ l
  b : typ Y → P.cofib r
  b y = P.inr (h (P.inr y))

  private
    module S = Square.Construction term l term r (idfun _) (idfun _) h
      (λ _ → refl) (λ _ → refl)

    first : P.cofib b ≃ P.cofib S.map
    first = P.pushoutEquiv term b term S.map
      (isoToEquiv (invIso (cofibInl-⋁ {A = X} {B = Y}))) (idEquiv _) (idEquiv _) refl refl

    L = fst S.left-cofiber-map
    R = fst S.right-cofiber-map
    e : P.cofib (idfun Unit) ≃ P.cofib (idfun (typ X))
    e = compEquiv vertex (invEquiv vertex)
    c : isContr (P.cofib (idfun (typ X)))
    c = isOfHLevelRespectEquiv 0 (invEquiv vertex) isContrUnit

    last : P.Pushout L R ≃ P.cofib h
    last = compEquiv
      (P.pushoutEquiv L R (idfun _) R (idEquiv _) e (idEquiv _)
        (funExt λ _ → isContr→isProp c _ _) refl)
      (invEquiv (P.pushoutIdfunEquiv' R))

  abstract
    quotient : P.cofib h ≃ P.cofib b
    quotient = invEquiv (compEquiv first (compEquiv (isoToEquiv S.cofiberPushoutIso) last))
