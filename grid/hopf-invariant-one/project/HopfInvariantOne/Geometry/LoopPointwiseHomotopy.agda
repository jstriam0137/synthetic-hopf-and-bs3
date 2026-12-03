{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopPointwiseHomotopy where

-- Pointwise concatenation of maps into an actual loop space induces
-- addition on the actual abelian homotopy groups.  No H-space or
-- multiplication-preservation hypothesis is supplied by the caller.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^→∘∙; Ω^→const)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.EMHomotopyEvaluation using (πAbMap-identity)
import HopfInvariantOne.Geometry.FiniteProductHomotopy as Finite

private
  variable
    ℓ ℓ' ℓ'' : Level

-- This is the precise based map used by the geometric pairing assembly.
pointwise-product : {X : Pointed ℓ} {D : Pointed ℓ'}
  → X →∙ Ω D → X →∙ Ω D → X →∙ Ω D
pointwise-product f g .fst x = f .fst x ∙ g .fst x
pointwise-product f g .snd = cong₂ _∙_ (f .snd) (g .snd) ∙ sym (rUnit refl)

-- Universe-polymorphic versions of the actual π functor computations.
-- The proof uses the pinned full pointed iterated-loop composition law.
map-compose : {A : Pointed ℓ} {B : Pointed ℓ'} {C : Pointed ℓ''}
  (n : ℕ) (g : B →∙ C) (f : A →∙ B) (x : πAb n A .fst)
  → πAbMap n (g ∘∙ f) .fst x ≡ πAbMap n g .fst (πAbMap n f .fst x)
map-compose {C = C} n g f = ST.elim
  (λ _ → isProp→isSet (AbGroupStr.is-set (πAb n C .snd) _ _))
  (λ p → cong ST.∣_∣₂ (cong (λ u → u .fst p) (Ω^→∘∙ (2 + n) g f)))

map-compose-path : {A : Pointed ℓ} {B : Pointed ℓ'} {C : Pointed ℓ''}
  (n : ℕ) (g : B →∙ C) (f : A →∙ B) (h : A →∙ C)
  → g ∘∙ f ≡ h → (x : πAb n A .fst)
  → πAbMap n g .fst (πAbMap n f .fst x) ≡ πAbMap n h .fst x
map-compose-path n g f h p x = sym (map-compose n g f x)
  ∙ cong (λ u → πAbMap n u .fst x) p

map-constant-zero : {A : Pointed ℓ} {B : Pointed ℓ'}
  (n : ℕ) (x : πAb n A .fst)
  → πAbMap n (const∙ A B) .fst x ≡ AbGroupStr.0g (πAb n B .snd)
map-constant-zero {A = A} {B = B} n = ST.elim
  (λ _ → isProp→isSet (AbGroupStr.is-set (πAb n B .snd) _ _))
  (λ p → cong ST.∣_∣₂ (cong (λ u → u .fst p) (Ω^→const {A = A} {B = B} (2 + n))))

map-identity-point : (n : ℕ) (X : Pointed ℓ) (x : πAb n X .fst)
  → πAbMap n (idfun∙ X) .fst x ≡ x
map-identity-point n X x = cong (λ u → u .fst x) (πAbMap-identity n X)

module BinaryProduct (D : Pointed ℓ) where
  K = Ω D

  family : Fin 2 → Pointed ℓ
  family _ = K

  Space : Pointed ℓ
  Space = Finite.Product family

  choose : typ K → typ K → Fin 2 → typ K
  choose x y (zero , _) = x
  choose x y (suc zero , _) = y
  choose x y (suc (suc n) , ())

  paired : {X : Pointed ℓ'} → X →∙ K → X →∙ K → X →∙ Space
  paired f g .fst x = choose (f .fst x) (g .fst x)
  paired f g .snd = funExt λ
    { (zero , _) → f .snd
    ; (suc zero , _) → g .snd
    ; (suc (suc n) , ()) }

  first second : Space →∙ K
  first = Finite.projection family fzero
  second = Finite.projection family fone

  first-paired : {X : Pointed ℓ'} (f g : X →∙ K) → first ∘∙ paired f g ≡ f
  first-paired f g = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

  second-paired : {X : Pointed ℓ'} (f g : X →∙ K) → second ∘∙ paired f g ≡ g
  second-paired f g = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

  left right : K →∙ Space
  left = paired (idfun∙ K) (const∙ K K)
  right = paired (const∙ K K) (idfun∙ K)

  multiplication : Space →∙ K
  multiplication .fst x = x fzero ∙ x fone
  multiplication .snd = sym (rUnit refl)

  multiplication-left : multiplication ∘∙ left ≡ idfun∙ K
  multiplication-left = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p → sym (rUnit p))

  multiplication-right : multiplication ∘∙ right ≡ idfun∙ K
  multiplication-right = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p → sym (lUnit p))

  multiplication-paired : {X : Pointed ℓ'} (f g : X →∙ K)
    → multiplication ∘∙ paired f g ≡ pointwise-product f g
  multiplication-paired f g = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

  module Homotopy (n : ℕ) where
    module P = AbGroupStr (πAb n Space .snd)
    module G = AbGroupStr (πAb n K .snd)
    module Coordinates = Finite.Homotopy family n

    coordinate-injective : (x y : πAb n Space .fst)
      → πAbMap n first .fst x ≡ πAbMap n first .fst y
      → πAbMap n second .fst x ≡ πAbMap n second .fst y → x ≡ y
    coordinate-injective x y p q = sym (retEq (Coordinates.equivalence .fst) x)
      ∙ cong (invEq (Coordinates.equivalence .fst)) (funExt λ
        { (zero , _) → p
        ; (suc zero , _) → q
        ; (suc (suc k) , ()) })
      ∙ retEq (Coordinates.equivalence .fst) y

    first-left : (x : πAb n K .fst)
      → πAbMap n first .fst (πAbMap n left .fst x) ≡ x
    first-left x = map-compose-path n first left (idfun∙ K)
      (first-paired (idfun∙ K) (const∙ K K)) x ∙ map-identity-point n K x

    first-right : (x : πAb n K .fst)
      → πAbMap n first .fst (πAbMap n right .fst x) ≡ G.0g
    first-right x = map-compose-path n first right (const∙ K K)
      (first-paired (const∙ K K) (idfun∙ K)) x ∙ map-constant-zero n x

    second-left : (x : πAb n K .fst)
      → πAbMap n second .fst (πAbMap n left .fst x) ≡ G.0g
    second-left x = map-compose-path n second left (const∙ K K)
      (second-paired (idfun∙ K) (const∙ K K)) x ∙ map-constant-zero n x

    second-right : (x : πAb n K .fst)
      → πAbMap n second .fst (πAbMap n right .fst x) ≡ x
    second-right x = map-compose-path n second right (idfun∙ K)
      (second-paired (const∙ K K) (idfun∙ K)) x ∙ map-identity-point n K x

    decomposition : (x : πAb n Space .fst)
      → x ≡ P._+_ (πAbMap n left .fst (πAbMap n first .fst x))
          (πAbMap n right .fst (πAbMap n second .fst x))
    decomposition x = coordinate-injective x _
      (sym (IsGroupHom.pres· (πAbMap n first .snd) _ _
        ∙ cong₂ G._+_ (first-left (πAbMap n first .fst x))
            (first-right (πAbMap n second .fst x))
        ∙ G.+IdR (πAbMap n first .fst x)))
      (sym (IsGroupHom.pres· (πAbMap n second .snd) _ _
        ∙ cong₂ G._+_ (second-left (πAbMap n first .fst x))
            (second-right (πAbMap n second .fst x))
        ∙ G.+IdL (πAbMap n second .fst x)))

    multiplication-add : (x : πAb n Space .fst)
      → πAbMap n multiplication .fst x
        ≡ G._+_ (πAbMap n first .fst x) (πAbMap n second .fst x)
    multiplication-add x = cong (πAbMap n multiplication .fst) (decomposition x)
      ∙ IsGroupHom.pres· (πAbMap n multiplication .snd) _ _
      ∙ cong₂ G._+_
        (map-compose-path n multiplication left (idfun∙ K) multiplication-left _
          ∙ map-identity-point n K (πAbMap n first .fst x))
        (map-compose-path n multiplication right (idfun∙ K) multiplication-right _
          ∙ map-identity-point n K (πAbMap n second .fst x))

pointwise-product-homotopy : {X : Pointed ℓ} {D : Pointed ℓ'}
  (n : ℕ) (f g : X →∙ Ω D) (x : πAb n X .fst)
  → πAbMap n (pointwise-product f g) .fst x
    ≡ AbGroupStr._+_ (πAb n (Ω D) .snd) (πAbMap n f .fst x) (πAbMap n g .fst x)
pointwise-product-homotopy {D = D} n f g x =
  cong (λ u → πAbMap n u .fst x) (sym (P.multiplication-paired f g))
  ∙ map-compose n P.multiplication (P.paired f g) x
  ∙ P.Homotopy.multiplication-add n (πAbMap n (P.paired f g) .fst x)
  ∙ cong₂ (AbGroupStr._+_ (πAb n (Ω D) .snd))
    (map-compose-path n P.first (P.paired f g) f (P.first-paired f g) x)
    (map-compose-path n P.second (P.paired f g) g (P.second-paired f g) x)
  where module P = BinaryProduct D

pointwise-product-hom : {X : Pointed ℓ} {D : Pointed ℓ'}
  (n : ℕ) (f g : X →∙ Ω D)
  → πAbMap n (pointwise-product f g)
    ≡ addGroupHom (πAb n X) (πAb n (Ω D)) (πAbMap n f) (πAbMap n g)
pointwise-product-hom n f g = GroupHom≡ (funExt (pointwise-product-homotopy n f g))
