{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Base.CarrierNaturalityBase where

-- Ordinary proposition-valued inclusion data has all the higher
-- coherence needed for finite cubical diagrams.  Specified faces must
-- still agree on their intersections: Partial/Sub retain that condition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

private
  variable
    ℓA ℓB : Level
    A : Type ℓA
    B : Type ℓB

fillContractible : isContr A → (φ : I) (u : Partial φ A) → Sub A φ u
fillContractible = extend

fillProp : isProp A → A → (φ : I) (u : Partial φ A) → Sub A φ u
fillProp prop base = extend (inhProp→isContr base prop)

propPath : isProp A → (x y : A) → x ≡ y
propPath prop = prop

propPathNatural : (propA : isProp A) (propB : isProp B)
  (f : A → B) (x y : A) →
  cong f (propA x y) ≡ propB (f x) (f y)
propPathNatural propA propB f x y =
  isProp→isSet propB (f x) (f y) _ _

propPathCompose : (prop : isProp A) (x y z : A) →
  prop x y ∙ prop y z ≡ prop x z
propPathCompose prop x y z = isProp→isSet prop x z _ _

propPathIdentity : (prop : isProp A) (x : A) → prop x x ≡ refl
propPathIdentity prop x = isProp→isSet prop x x _ _

-- The first argument gives the left edge, the second the right edge;
-- bottom and top retain their actual prescribed paths.
contractibleSquare : isContr A →
  {a₀₀ a₀₁ a₁₀ a₁₁ : A}
  (left : a₀₀ ≡ a₀₁) (right : a₁₀ ≡ a₁₁)
  (bottom : a₀₀ ≡ a₁₀) (top : a₀₁ ≡ a₁₁) →
  PathP (λ i → left i ≡ right i) bottom top
contractibleSquare contr left right bottom top =
  isProp→PathP
    (λ i → isContr→isProp (isContr→isContrPath contr (left i) (right i)))
    bottom top

propSquare : isProp A →
  {a₀₀ a₀₁ a₁₀ a₁₁ : A}
  (left : a₀₀ ≡ a₀₁) (right : a₁₀ ≡ a₁₁)
  (bottom : a₀₀ ≡ a₁₀) (top : a₀₁ ≡ a₁₁) →
  PathP (λ i → left i ≡ right i) bottom top
propSquare prop left right bottom top =
  isProp→PathP (λ i → isProp→isSet prop (left i) (right i)) bottom top

-- This can be iterated for paths between squares and for any finite
-- dependent cube.  It never truncates or discards a specified boundary.
dependentPathContractible : {F : I → Type ℓA}
  → ((i : I) → isContr (F i))
  → (x : F i0) (y : F i1) → isContr (PathP F x y)
dependentPathContractible h = isOfHLevelPathP 0 (h i1)

propSquareUnique : (prop : isProp A)
  {a₀₀ a₀₁ a₁₀ a₁₁ : A}
  (left : a₀₀ ≡ a₀₁) (right : a₁₀ ≡ a₁₁)
  (bottom : a₀₀ ≡ a₁₀) (top : a₀₁ ≡ a₁₁)
  (s t : PathP (λ i → left i ≡ right i) bottom top) → s ≡ t
propSquareUnique prop left right bottom top =
  isContr→isProp
    (dependentPathContractible
      (λ i → isProp→isContrPath prop (left i) (right i)) bottom top)
