{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Base.CarrierNaturality where

-- A complete local carrier operation includes its boundary map and the
-- entire constant normalization.  Paths in Package compare all of them.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Hopf.Foundations.NormalizedMaps
import Hopf.Foundations.NormalizedCellOperators as Op
open import Hopf.Carriers.Base.CarrierNaturalityBase public

private
  variable
    ℓX ℓS ℓT ℓU ℓB ℓA ℓP ℓQ : Level

TotalCell : {X : Type ℓX} {B : Type ℓB}
  → (X → B) → Type (ℓ-max ℓX ℓB)
TotalCell {X = X} {B = B} constant =
  Σ B (λ b → Σ X (λ y → b ≡ constant y))

constantCell : {X : Type ℓX} {B : Type ℓB}
  (constant : X → B) → X → TotalCell constant
constantCell constant x = constant x , x , refl

Package : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  → (X → S) → (X → B) → Type (ℓ-max ℓX (ℓ-max ℓS ℓB))
Package unit constant =
  Σ (NormalizedMap unit constant) (Op.Operators unit constant)

packageNormalizedIso : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) →
  Iso (Package unit constant)
    (NormalizedMap unit (constantCell constant))
packageNormalizedIso unit constant .Iso.fun ((boundary , keep) , operator , normal) =
  (λ s → boundary s , operator s) , (λ x i → keep x i , normal x i)
packageNormalizedIso unit constant .Iso.inv (f , normal) =
  ((λ s → fst (f s)) , (λ x i → fst (normal x i))) ,
  ((λ s → snd (f s)) , (λ x i → snd (normal x i)))
packageNormalizedIso unit constant .Iso.sec _ = refl
packageNormalizedIso unit constant .Iso.ret _ = refl

packageContractible : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X ≃ S) (constant : X → B) →
  isContr (Package (equivFun unit) constant)
packageContractible unit constant =
  isOfHLevelRetractFromIso 0 (packageNormalizedIso (equivFun unit) constant)
    (normalizedMapsContractible unit (constantCell constant))

packagePath : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X ≃ S) (constant : X → B) →
  (p q : Package (equivFun unit) constant) → p ≡ q
packagePath unit constant = isContr→isProp (packageContractible unit constant)

fillPackage : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X ≃ S) (constant : X → B) (φ : I)
  (partial : Partial φ (Package (equivFun unit) constant)) →
  Sub (Package (equivFun unit) constant) φ partial
fillPackage unit constant = fillContractible (packageContractible unit constant)

-- The target unit below is literally restriction ∘ sourceUnit.  Thus
-- these operations need no extra equality premise, and copy the entire
-- normalization without inserting path-unit corrections.  In a concrete
-- cochain application, res-constant supplies the displayed conversion.
strictPrecomposeNormalized : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B) →
  NormalizedMap (restriction ∘ sourceUnit) constant →
  NormalizedMap sourceUnit constant
strictPrecomposeNormalized sourceUnit restriction constant (f , keep) =
  (f ∘ restriction) , keep

strictPrecomposeOperators : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B)
  (boundary : NormalizedMap (restriction ∘ sourceUnit) constant) →
  Op.Operators (restriction ∘ sourceUnit) constant boundary →
  Op.Operators sourceUnit constant
    (strictPrecomposeNormalized sourceUnit restriction constant boundary)
strictPrecomposeOperators sourceUnit restriction constant boundary (operator , normal) =
  (operator ∘ restriction) , normal

strictPrecomposePackage : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B) →
  Package (restriction ∘ sourceUnit) constant → Package sourceUnit constant
strictPrecomposePackage sourceUnit restriction constant (boundary , operator) =
  strictPrecomposeNormalized sourceUnit restriction constant boundary ,
  strictPrecomposeOperators sourceUnit restriction constant boundary operator

strictPrecomposePackageBoundary : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B)
  (p : Package (restriction ∘ sourceUnit) constant) (s : S) →
  fst (fst (strictPrecomposePackage sourceUnit restriction constant p)) s
    ≡ fst (fst p) (restriction s)
strictPrecomposePackageBoundary sourceUnit restriction constant p s = refl

strictPrecomposePackageValue : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B)
  (p : Package (restriction ∘ sourceUnit) constant) (s : S) →
  fst (snd (strictPrecomposePackage sourceUnit restriction constant p)) s
    ≡ fst (snd p) (restriction s)
strictPrecomposePackageValue sourceUnit restriction constant p s = refl

strictPrecomposePackageCompose : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {U : Type ℓU} {B : Type ℓB}
  (sourceUnit : X → S) (first : S → T) (second : T → U) (constant : X → B)
  (p : Package (second ∘ first ∘ sourceUnit) constant) →
  strictPrecomposePackage sourceUnit first constant
    (strictPrecomposePackage (first ∘ sourceUnit) second constant p)
    ≡ strictPrecomposePackage sourceUnit (second ∘ first) constant p
strictPrecomposePackageCompose sourceUnit first second constant p = refl

strictPrecomposePackageIdentity : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) (p : Package unit constant) →
  strictPrecomposePackage unit (λ s → s) constant p ≡ p
strictPrecomposePackageIdentity unit constant p = refl

-- Pulling back an existing path does not require a solid ambient source.
-- In particular this is valid when S is the sections of a sphere region.
strictPrecomposePackagePath : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B)
  {p q : Package (restriction ∘ sourceUnit) constant} → p ≡ q →
  strictPrecomposePackage sourceUnit restriction constant p
    ≡ strictPrecomposePackage sourceUnit restriction constant q
strictPrecomposePackagePath sourceUnit restriction constant =
  cong (strictPrecomposePackage sourceUnit restriction constant)

-- Natural transport of dependent data.  This generic lemma is also
-- valid for noncontractible fibers; no arbitrary filler is assumed.
transportBackNaturality : {A : Type ℓA} {B : Type ℓB}
  (P : A → Type ℓP) (Q : B → Type ℓQ)
  (f : A → B) (g : (a : A) → P a → Q (f a))
  {a b : A} (p : a ≡ b) (x : P b) →
  g a (subst P (sym p) x) ≡ subst Q (sym (cong f p)) (g b x)
transportBackNaturality P Q f g {a = a} p x =
  J (λ b p → (x : P b) →
      g a (subst P (sym p) x) ≡ subst Q (sym (cong f p)) (g b x))
    (λ x → cong (g a) (transportRefl x) ∙ sym (transportRefl (g a x))) p x

strictPrecomposeChangeBoundary : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (sourceUnit : X → S) (restriction : S → T) (constant : X → B)
  {a b : NormalizedMap (restriction ∘ sourceUnit) constant} (p : a ≡ b)
  (operator : Op.Operators (restriction ∘ sourceUnit) constant b) →
  strictPrecomposeOperators sourceUnit restriction constant a
    (Op.changeBoundary (restriction ∘ sourceUnit) constant p operator)
    ≡ Op.changeBoundary sourceUnit constant
        (cong (strictPrecomposeNormalized sourceUnit restriction constant) p)
        (strictPrecomposeOperators sourceUnit restriction constant b operator)
strictPrecomposeChangeBoundary sourceUnit restriction constant =
  transportBackNaturality
    (Op.Operators (restriction ∘ sourceUnit) constant)
    (Op.Operators sourceUnit constant)
    (strictPrecomposeNormalized sourceUnit restriction constant)
    (strictPrecomposeOperators sourceUnit restriction constant)

changeBoundaryPath : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B)
  {a b : NormalizedMap unit constant} (p : a ≡ b)
  (operator : Op.Operators unit constant b) →
  (a , Op.changeBoundary unit constant p operator) ≡ (b , operator)
changeBoundaryPath unit constant p operator i =
  p i , subst-filler (Op.Operators unit constant) (sym p) operator (~ i)

changeBoundarySquare : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B)
  {a b : NormalizedMap unit constant} {p q : a ≡ b} → p ≡ q →
  (operator : Op.Operators unit constant b) →
  Op.changeBoundary unit constant p operator ≡ Op.changeBoundary unit constant q operator
changeBoundarySquare unit constant square operator =
  cong (λ p → Op.changeBoundary unit constant p operator) square
