{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.CochainExcision where

-- The field part of a cochain rank step: glue over cell, rank witness,
-- and ordinary incidence/certificate.  The result is supplied both as
-- pointwise dependent paths and as one PathP for use with TotalSquare.
--
-- For certificate-based cochains, U/L/R/O below are the certificate types.
-- The cover operations and decisions are explicit hypotheses; a pointwise
-- union of regions is not silently treated as a union of certificates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec)
open import Hopf.Cochains.IncidenceExcision

private
  variable
    ℓP ℓK ℓR ℓT : Level

module FieldExcision
  (P : Type ℓP) (K : P → Type ℓK)
  (U L R O : P → Type ℓR)
  (propU : (p : P) → isProp (U p))
  (propL : (p : P) → isProp (L p))
  (propR : (p : P) → isProp (R p))
  (propO : (p : P) → isProp (O p))
  (lu : (p : P) → L p → U p)
  (ru : (p : P) → R p → U p)
  (ol : (p : P) → O p → L p)
  (or : (p : P) → O p → R p)
  (both : (p : P) → L p → R p → O p)
  (neither : (p : P) → (L p → ⊥) → (R p → ⊥) → U p → ⊥)
  (dl : (p : P) → Dec (L p)) (dr : (p : P) → Dec (R p))
  (T : (p : P) → K p → U p → Type ℓT)
  (commute : (p : P) (o : O p) → lu p (ol p o) ≡ ru p (or p o))
  where

  module At (p : P) (k : K p) =
    IncidenceSquare (propU p) (propL p) (propR p) (propO p)
      (lu p) (ru p) (ol p) (or p) (both p) (neither p)
      (T p k) (commute p)

  Fields : Type (ℓ-max ℓP (ℓ-max ℓK (ℓ-max ℓR ℓT)))
  Fields = (p : P) (k : K p) (u : U p) → T p k u

  LeftFields : Type (ℓ-max ℓP (ℓ-max ℓK (ℓ-max ℓR ℓT)))
  LeftFields = (p : P) (k : K p) (l : L p) → T p k (lu p l)

  RightFields : Type (ℓ-max ℓP (ℓ-max ℓK (ℓ-max ℓR ℓT)))
  RightFields = (p : P) (k : K p) (r : R p) → T p k (ru p r)

  left : Fields → LeftFields
  left s p k l = s p k (lu p l)

  right : Fields → RightFields
  right s p k r = s p k (ru p r)

  MatchedFields : Type (ℓ-max ℓP (ℓ-max ℓK (ℓ-max ℓR ℓT)))
  MatchedFields = Σ LeftFields λ l → Σ RightFields λ r →
    (p : P) (k : K p) (o : O p) →
      PathP (λ i → T p k (commute p o i)) (l p k (ol p o)) (r p k (or p o))

  fieldRestriction : Fields → MatchedFields
  fieldRestriction s =
    left s , right s , (λ p k o i → s p k (commute p o i))

  fieldsPointwiseIso : Iso MatchedFields
    ((p : P) (k : K p) → At.GluingData p k)
  Iso.fun fieldsPointwiseIso (l , r , h) p k =
    l p k , r p k , h p k
  Iso.inv fieldsPointwiseIso s =
    (λ p k → s p k .fst) ,
    (λ p k → s p k .snd .fst) ,
    (λ p k → s p k .snd .snd)
  Iso.sec fieldsPointwiseIso _ = refl
  Iso.ret fieldsPointwiseIso _ = refl

  fieldsEquiv : Fields ≃ MatchedFields
  fieldsEquiv = compEquiv
    (equivΠCod (λ p → equivΠCod (λ k → At.incidenceEquiv p k (dl p) (dr p))))
    (isoToEquiv (invIso fieldsPointwiseIso))

  fieldsGluing : isEquiv fieldRestriction
  fieldsGluing = snd fieldsEquiv

  OverlapFamily : I → Type (ℓ-max ℓP (ℓ-max ℓK (ℓ-max ℓR ℓT)))
  OverlapFamily i = (p : P) (k : K p) (o : O p) → T p k (commute p o i)

  PathPMatchedFields : Type (ℓ-max ℓP (ℓ-max ℓK (ℓ-max ℓR ℓT)))
  PathPMatchedFields = Σ LeftFields λ l → Σ RightFields λ r →
    PathP OverlapFamily
      (λ p k o → l p k (ol p o))
      (λ p k o → r p k (or p o))

  fieldsPathPIso : Iso MatchedFields PathPMatchedFields
  Iso.fun fieldsPathPIso (l , r , h) = l , r , (λ i p k o → h p k o i)
  Iso.inv fieldsPathPIso (l , r , h) = l , r , (λ p k o i → h i p k o)
  Iso.sec fieldsPathPIso _ = refl
  Iso.ret fieldsPathPIso _ = refl

  fieldRestrictionPathP : Fields → PathPMatchedFields
  fieldRestrictionPathP s =
    left s , right s , (λ i p k o → s p k (commute p o i))

  fieldsPathPEquiv : Fields ≃ PathPMatchedFields
  fieldsPathPEquiv = compEquiv fieldsEquiv (isoToEquiv fieldsPathPIso)

  fieldsPathPGluing : isEquiv fieldRestrictionPathP
  fieldsPathPGluing = snd fieldsPathPEquiv

  glueFields : MatchedFields → Fields
  glueFields = invEq fieldsEquiv

  glueFields-restrict : (d : MatchedFields) → fieldRestriction (glueFields d) ≡ d
  glueFields-restrict = secEq fieldsEquiv

  restrict-glueFields : (s : Fields) → glueFields (fieldRestriction s) ≡ s
  restrict-glueFields = retEq fieldsEquiv

