{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.IncidenceExcision where

-- Ordinary proposition-valued incidence descent.  The overlap of the two
-- inclusions is an explicit path in U.  Reindexing through that path uses
-- transport; the equivalent gluing interface retains PathP matching.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Hopf.Cochains.SectionPullback
open import Hopf.Carriers.Base.CarrierExtension using (dependentPrecomposeIso)

private
  variable
    ℓU ℓL ℓR ℓO ℓT ℓP ℓK : Level

equivOfPropMaps : {A : Type ℓL} {B : Type ℓR}
  → isProp A → isProp B → (f : A → B) → (B → A) → isEquiv f
equivOfPropMaps propA propB f g =
  isoToIsEquiv (iso f g (λ b → propB _ b) (λ a → propA _ a))

emptySectionsContr : {A : Type ℓL} (P : A → Type ℓT)
  → (A → ⊥) → isContr ((a : A) → P a)
emptySectionsContr P empty =
  (λ a → Empty.rec (empty a)) ,
  (λ s → funExt (λ a → Empty.rec (empty a)))

module IncidenceSquare
  {U : Type ℓU} {L : Type ℓL} {R : Type ℓR} {O : Type ℓO}
  (propU : isProp U) (propL : isProp L)
  (propR : isProp R) (propO : isProp O)
  (lu : L → U) (ru : R → U)
  (ol : O → L) (or : O → R)
  (both : L → R → O)
  (neither : (L → ⊥) → (R → ⊥) → U → ⊥)
  (T : U → Type ℓT)
  (commute : (o : O) → lu (ol o) ≡ ru (or o))
  where

  Sections : Type (ℓ-max ℓU ℓT)
  Sections = (u : U) → T u

  LeftSections : Type (ℓ-max ℓL ℓT)
  LeftSections = (l : L) → T (lu l)

  RightSections : Type (ℓ-max ℓR ℓT)
  RightSections = (r : R) → T (ru r)

  OverlapSections : Type (ℓ-max ℓO ℓT)
  OverlapSections = (o : O) → T (ru (or o))

  restrictLeft : Sections → LeftSections
  restrictLeft s l = s (lu l)

  restrictRight : Sections → RightSections
  restrictRight s r = s (ru r)

  restrictLeftOverlap : LeftSections → OverlapSections
  restrictLeftOverlap s o = transport (λ i → T (commute o i)) (s (ol o))

  restrictRightOverlap : RightSections → OverlapSections
  restrictRightOverlap s o = s (or o)

  incidenceSquare : (s : Sections)
    → restrictLeftOverlap (restrictLeft s)
      ≡ restrictRightOverlap (restrictRight s)
  incidenceSquare s = funExt λ o →
    fromPathP (λ i → s (commute o i))

  -- Decidability is ordinary data.  In each branch the appropriate
  -- parallel maps are equivalences of dependent function spaces.
  sectionIncidencePullback : Dec L → Dec R
    → IsPullback {lb = restrictLeftOverlap} {rb = restrictRightOverlap}
      restrictLeft restrictRight incidenceSquare
  sectionIncidencePullback (yes l) dr =
    pullbackAlongEquivalences {lb = restrictLeftOverlap} {rb = restrictRightOverlap}
      restrictLeft restrictRight incidenceSquare
      (isoToIsEquiv (dependentPrecomposeIso
        (lu , equivOfPropMaps propL propU lu (λ _ → l)) T))
      (isoToIsEquiv (dependentPrecomposeIso
        (or , equivOfPropMaps propO propR or (both l))
        (λ r → T (ru r))))
  sectionIncidencePullback (no nl) (yes r) =
    pullbackAlongOtherEquivalences {lb = restrictLeftOverlap} {rb = restrictRightOverlap}
      restrictLeft restrictRight incidenceSquare
      (isoToIsEquiv (dependentPrecomposeIso
        (ru , equivOfPropMaps propR propU ru (λ _ → r)) T))
      (snd (compEquiv
        (isoToEquiv (dependentPrecomposeIso
          (ol , equivOfPropMaps propO propL ol (λ l → both l r))
          (λ l → T (lu l))))
        (equivΠCod (λ o → pathToEquiv (λ i → T (commute o i))))))
  sectionIncidencePullback (no nl) (no nr) =
    pullbackAlongEquivalences {lb = restrictLeftOverlap} {rb = restrictRightOverlap}
      restrictLeft restrictRight incidenceSquare
      (isEquivFromIsContr restrictLeft
        (emptySectionsContr T (neither nl nr))
        (emptySectionsContr (λ l → T (lu l)) nl))
      (isEquivFromIsContr restrictRightOverlap
        (emptySectionsContr (λ r → T (ru r)) nr)
        (emptySectionsContr (λ o → T (ru (or o))) (nr ∘ or)))

  -- This is the data a later cochain layer actually glues: both local
  -- fields, and their dependent path over the specified incidence path.
  GluingData : Type (ℓ-max ℓL (ℓ-max ℓR (ℓ-max ℓO ℓT)))
  GluingData = Σ LeftSections λ l → Σ RightSections λ r →
    (o : O) → PathP (λ i → T (commute o i)) (l (ol o)) (r (or o))

  gluingToPullback : GluingData ≃ Pullback restrictLeftOverlap restrictRightOverlap
  gluingToPullback = Σ-cong-equiv-snd λ l → Σ-cong-equiv-snd λ r →
    compEquiv
      (equivΠCod (λ o →
        PathP≃Path (λ i → T (commute o i)) (l (ol o)) (r (or o))))
      funExtEquiv

  incidenceRestriction : Sections → GluingData
  incidenceRestriction s =
    restrictLeft s , restrictRight s , (λ o i → s (commute o i))

  sectionIncidenceGluing : Dec L → Dec R → isEquiv incidenceRestriction
  sectionIncidenceGluing dl dr =
    isEquiv[equivFunA≃B∘f]→isEquiv[f]
      incidenceRestriction gluingToPullback
      (sectionIncidencePullback dl dr)

  incidenceEquiv : Dec L → Dec R → Sections ≃ GluingData
  incidenceEquiv dl dr = incidenceRestriction , sectionIncidenceGluing dl dr

  glue : Dec L → Dec R → GluingData → Sections
  glue dl dr = invEq (incidenceEquiv dl dr)

  glue-restrict : (dl : Dec L) (dr : Dec R) (d : GluingData)
    → incidenceRestriction (glue dl dr d) ≡ d
  glue-restrict dl dr = secEq (incidenceEquiv dl dr)

  restrict-glue : (dl : Dec L) (dr : Dec R) (s : Sections)
    → glue dl dr (incidenceRestriction s) ≡ s
  restrict-glue dl dr = retEq (incidenceEquiv dl dr)

-- The canonical overlap path can be taken from h-propositionality.  It is
-- still an ordinary path and is retained by the dependent matching type.
module PropositionalIncidenceSquare
  {U : Type ℓU} {L : Type ℓL} {R : Type ℓR} {O : Type ℓO}
  (propU : isProp U) (propL : isProp L)
  (propR : isProp R) (propO : isProp O)
  (lu : L → U) (ru : R → U)
  (ol : O → L) (or : O → R)
  (both : L → R → O)
  (neither : (L → ⊥) → (R → ⊥) → U → ⊥)
  (T : U → Type ℓT)
  where
  commute : (o : O) → lu (ol o) ≡ ru (or o)
  commute o = propU (lu (ol o)) (ru (or o))

  open IncidenceSquare propU propL propR propO lu ru ol or both neither T commute public

