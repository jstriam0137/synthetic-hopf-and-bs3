{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.CertificateCover where

-- Downward-closed ordinary proposition-valued regions give the decidable
-- certificate cover required by cochain excision.  No strict witness
-- equality or implicit distribution of a facewise union is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)

module Construction {ℓ : Level}
  (Cell : Type ℓ) (inclusive : Cell → Cell → Type ℓ)
  (reflexive : (p : Cell) → inclusive p p)
  where

  Region : Type (ℓ-suc ℓ)
  Region = Cell → Type ℓ

  Certificate : Region → Cell → Type ℓ
  Certificate V p = (q : Cell) → inclusive q p → V q

  DownwardClosed : Region → Type ℓ
  DownwardClosed V = {p q : Cell} → inclusive q p → V p → V q

  certificateIsProp : (V : Region) → ((q : Cell) → isProp (V q))
    → (p : Cell) → isProp (Certificate V p)
  certificateIsProp V prop p = isPropΠ λ q → isPropΠ λ _ → prop q

  certificatePoint : {V : Region} {p : Cell} → Certificate V p → V p
  certificatePoint {p = p} u = u p (reflexive p)

  extendCertificate : {V : Region} → DownwardClosed V
    → {p : Cell} → V p → Certificate V p
  extendCertificate down v q h = down h v

  certificateEquiv : (V : Region) → ((q : Cell) → isProp (V q))
    → DownwardClosed V → (p : Cell) → Certificate V p ≃ V p
  certificateEquiv V prop down p = isoToEquiv
    (iso certificatePoint (extendCertificate down)
      (λ v → prop p _ v)
      (λ u → certificateIsProp V prop p _ u))

  decidableCertificate : (V : Region) → DownwardClosed V
    → ((p : Cell) → Dec (V p)) → (p : Cell) → Dec (Certificate V p)
  decidableCertificate V down decide p with decide p
  ... | yes v = yes (extendCertificate down v)
  ... | no nv = no (λ u → nv (certificatePoint u))

  mapCertificate : {U V : Region}
    → ((q : Cell) → U q → V q)
    → {p : Cell} → Certificate U p → Certificate V p
  mapCertificate j u q h = j q (u q h)

  module Cover
    (U L R O : Region)
    (propU : (p : Cell) → isProp (U p))
    (propL : (p : Cell) → isProp (L p))
    (propR : (p : Cell) → isProp (R p))
    (propO : (p : Cell) → isProp (O p))
    (downL : DownwardClosed L) (downR : DownwardClosed R)
    (lu : (p : Cell) → L p → U p)
    (ru : (p : Cell) → R p → U p)
    (ol : (p : Cell) → O p → L p)
    (or : (p : Cell) → O p → R p)
    (both : (p : Cell) → L p → R p → O p)
    (neither : (p : Cell) → (L p → ⊥) → (R p → ⊥) → U p → ⊥)
    (dl : (p : Cell) → Dec (L p)) (dr : (p : Cell) → Dec (R p))
    where

    leftDecision : (p : Cell) → Dec (Certificate L p)
    leftDecision = decidableCertificate L downL dl

    rightDecision : (p : Cell) → Dec (Certificate R p)
    rightDecision = decidableCertificate R downR dr

    bothCertificates : (p : Cell)
      → Certificate L p → Certificate R p → Certificate O p
    bothCertificates p l r q h = both q (l q h) (r q h)

    neitherCertificate : (p : Cell)
      → (Certificate L p → ⊥) → (Certificate R p → ⊥)
      → Certificate U p → ⊥
    neitherCertificate p nl nr u = neither p
      (λ l → nl (extendCertificate downL l))
      (λ r → nr (extendCertificate downR r))
      (certificatePoint u)

    leftInclusion : (p : Cell) → Certificate L p → Certificate U p
    leftInclusion p = mapCertificate lu

    rightInclusion : (p : Cell) → Certificate R p → Certificate U p
    rightInclusion p = mapCertificate ru

    overlapLeft : (p : Cell) → Certificate O p → Certificate L p
    overlapLeft p = mapCertificate ol

    overlapRight : (p : Cell) → Certificate O p → Certificate R p
    overlapRight p = mapCertificate or

    certificateCommute : (p : Cell) (u : Certificate O p)
      → leftInclusion p (overlapLeft p u)
        ≡ rightInclusion p (overlapRight p u)
    certificateCommute p u i q h =
      propU q (lu q (ol q (u q h))) (ru q (or q (u q h))) i

    unionCertificateProp : (p : Cell) → isProp (Certificate U p)
    unionCertificateProp = certificateIsProp U propU

    leftCertificateProp : (p : Cell) → isProp (Certificate L p)
    leftCertificateProp = certificateIsProp L propL

    rightCertificateProp : (p : Cell) → isProp (Certificate R p)
    rightCertificateProp = certificateIsProp R propR

    overlapCertificateProp : (p : Cell) → isProp (Certificate O p)
    overlapCertificateProp = certificateIsProp O propO

