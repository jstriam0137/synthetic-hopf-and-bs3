{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Mod2SphereThom where

-- Direct mod-2 counterpart of the predecessor SphericalThom argument.
-- Uses the pinned generic Eilenberg--Mac Lane Gysin/Thom construction.
-- No coefficient-change map or mod-2 generator hypothesis is assumed.
-- Predecessor construction and pushout transport: MIT, see
-- ../Predecessor/LICENSE and ../Predecessor/SOURCE_MAP.json.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (fone)
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Pushout.Properties
  using (3-span; 3span; 3-span-equiv; spanEquivToPushoutPath)
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Connected
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
import Cubical.Cohomology.EilenbergMacLane.Gysin as Gysin
import HopfInvariantOne.Geometry.EMThomSquare as Square
open import HopfInvariantOne.ExactCouple.FiniteBaseGenerator using (module F2Line)

open PlusBis

record Classes (d : ℕ) (X : Type₀) : Type₀ where
  field
    lower : AbGroupEquiv ℤ/2 (coHomGr d ℤ/2 X)
    upper : AbGroupEquiv ℤ/2 (coHomGr (d +' d) ℤ/2 X)
    cup-square : _⌣_ {G'' = ℤ/2Ring} (lower .fst .fst fone) (lower .fst .fst fone)
      ≡ upper .fst .fst fone

  lower-nonzero : ¬ (lower .fst .fst fone ≡ 0ₕ d)
  lower-nonzero = F2Line.generator-nonzero lower

  upper-nonzero : ¬ (upper .fst .fst fone ≡ 0ₕ (d +' d))
  upper-nonzero = F2Line.generator-nonzero upper

  cup-square-nonzero : ¬ (_⌣_ {G'' = ℤ/2Ring}
    (lower .fst .fst fone) (lower .fst .fst fone) ≡ 0ₕ (d +' d))
  cup-square-nonzero p = upper-nonzero (sym cup-square ∙ p)

module SphereFamily (k m : ℕ) (different : ¬ (suc k ≡ m))
  (b₀ : S₊ (suc (suc k))) (P : S₊ (suc (suc k)) → Type₀)
  (chart : P b₀ ≃ S₊ (suc k)) (total : Σ _ P ≃ S₊ (suc m)) where

  private
    d = suc (suc k)
    B : Pointed₀
    B = S₊ d , b₀

    simply-connected : isConnected 3 (typ B)
    simply-connected = isConnectedSubtr 3 k
      (subst (λ j → isConnected j (typ B)) (+-comm 3 k) (sphereConnected d))

    connected : isConnected 2 (typ B)
    connected = isConnectedSubtr 2 1 simply-connected

    P* : P b₀
    P* = invEq chart (ptSn (suc k))

    chart∙ : (P b₀ , P*) ≃∙ S₊∙ (suc k)
    chart∙ = chart , secEq chart (ptSn (suc k))

  module T = Gysin.Thom B P P* connected ℤ/2CommRing
  module GT = Gysin.genThom B T.Q simply-connected ℤ/2CommRing d
    (T.Q≃ (suc k) chart∙)
  module C = Square.Oriented B P P* connected ℤ/2CommRing (suc k)
    chart∙ GT.c GT.c-id

  private
    constants : AbGroupEquiv ℤ/2 (coHomGr 0 ℤ/2 (typ B))
    constants = invGroupEquiv (H⁰conn connected ℤ/2)

    baseLine : AbGroupEquiv ℤ/2 (coHomGr d ℤ/2 (typ B))
    baseLine = invGroupEquiv (Hⁿ[Sⁿ,G]≅G ℤ/2 (suc k))
    module Base = F2Line baseLine

    reducedLine : AbGroupEquiv ℤ/2 (coHomRedGr d ℤ/2 T.EP∙)
    reducedLine = compGroupEquiv constants (C.Φ.ϕGrEquiv zero)
    module Reduced = F2Line reducedLine

    total-vanishes : isContr (coHom d ℤ/2 (Σ _ P))
    total-vanishes = isOfHLevelRetractFromIso 0
      (compIso
        (equivToIso (invGroupEquiv (coHomEquiv d (equivToIso total)) .fst))
        (equivToIso ((Hⁿ[Sᵐ,G]Full ℤ/2 d m .snd
          (snotz , (λ p → different (cong predℕ p)))) .fst)))
      isContrUnit*

    generator-restricts-to-euler : T.j* d .fst Reduced.generator ≡ C.eulerClass
    generator-restricts-to-euler = cong (C.restrict d) C.thom-unit
      ∙ C.restrict-thomClass

    base-generator-hit : isInIm (T.j* d) Base.generator
    base-generator-hit = T.Ker-p*⊂Im-j* d Base.generator
      (isContr→isProp total-vanishes _ _)

  -- The target generator is hit by actual Gysin exactness.  The source
  -- is an actual Z/2-line by the Thom equivalence.  Hence its generator
  -- must hit that nonzero element; no choice is made from the mere image.
  euler-is-generator : C.eulerClass ≡ Base.generator
  euler-is-generator = sym generator-restricts-to-euler
    ∙ Reduced.generator-detects-nonzero-image (T.j* d) Base.generator
      Base.generator-nonzero base-generator-hit

  euler-nonzero : ¬ (C.eulerClass ≡ 0ₕ d)
  euler-nonzero p = Base.generator-nonzero (sym euler-is-generator ∙ p)

  projection : S₊ (suc m) → typ B
  projection x = fst (invEq total x)

  attachment : Type₀
  attachment = Pushout (λ _ → tt) projection

  private
    familySpan projectionSpan : 3-span {ℓ-zero} {ℓ-zero} {ℓ-zero}
    familySpan = 3span {A2 = Σ _ P} (λ _ → tt) fst
    projectionSpan = 3span (λ _ → tt) projection

    spans : 3-span-equiv familySpan projectionSpan
    3-span-equiv.e0 spans = idEquiv Unit
    3-span-equiv.e2 spans = total
    3-span-equiv.e4 spans = idEquiv (typ B)
    3-span-equiv.H1 spans _ = refl
    3-span-equiv.H3 spans z = cong fst (retEq total z)

    overTotal : Classes d C.ThomSpace
    Classes.lower overTotal = compGroupEquiv constants (C.thomEquiv zero)
    Classes.upper overTotal = compGroupEquiv baseLine (C.thomEquiv d)
    Classes.cup-square overTotal =
      cong₂ (_⌣_ {G'' = ℤ/2Ring}) C.thom-unit C.thom-unit
      ∙ C.thom-square ∙ cong (C.thom d) euler-is-generator

  attachment-path : C.ThomSpace ≡ attachment
  attachment-path = spanEquivToPushoutPath spans

  classes : Classes d attachment
  classes = subst (Classes d) attachment-path overTotal

  private
    base-gap : (i : ℕ) → suc i < d → isContr (coHom (suc i) ℤ/2 (typ B))
    base-gap i below = isOfHLevelRetractFromIso 0
      (equivToIso ((Hⁿ[Sᵐ,G]Full ℤ/2 (suc i) (suc k) .snd
        (snotz , (λ p → <-irrefl (subst (suc i <_) (sym p) below)))) .fst))
      isContrUnit*

    thom-gap : (i : ℕ) → suc i < d
      → isContr (coHom (suc i +' d) ℤ/2 C.ThomSpace)
    thom-gap i below = isOfHLevelRetractFromIso 0
      (invIso (equivToIso (C.thomEquiv (suc i) .fst))) (base-gap i below)

  -- The complete open interval between the lower and upper cell degrees,
  -- expressed as i+d with 0<i<d.  This uses actual cohomology groups and
  -- the generic Thom equivalence, rather than a list of vanishing inputs.
  cohomology-gap : (i : ℕ) → 0 < i → i < d
    → isContr (coHom (i +' d) ℤ/2 attachment)
  cohomology-gap zero positive below = Empty.rec (<-irrefl positive)
  cohomology-gap (suc i) positive below =
    subst (λ X → isContr (coHom (suc i +' d) ℤ/2 X)) attachment-path
      (thom-gap i below)
