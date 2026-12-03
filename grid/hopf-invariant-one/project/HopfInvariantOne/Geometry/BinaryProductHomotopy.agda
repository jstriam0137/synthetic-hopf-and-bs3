{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.BinaryProductHomotopy where

-- Homotopy groups split a pointed binary product into its two axes.
-- Neither factor nor target needs to be homogeneous. In particular any
-- pointed map on a product induces the sum of its two axis restrictions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy
  using (map-compose; map-compose-path; map-constant-zero; map-identity-point)
import HopfInvariantOne.Geometry.FiniteProductHomotopy as Finite

private variable ℓ ℓ' : Level

module BinaryProduct (A B : Pointed ℓ) where
  family : Fin 2 → Pointed ℓ
  family (zero , _) = A
  family (suc zero , _) = B
  family (suc (suc _) , ())

  Space : Pointed ℓ
  Space = Finite.Product family

  choose : typ A → typ B → typ Space
  choose x y (zero , _) = x
  choose x y (suc zero , _) = y
  choose x y (suc (suc _) , ())

  paired : {X : Pointed ℓ'} → X →∙ A → X →∙ B → X →∙ Space
  paired f g .fst x = choose (f .fst x) (g .fst x)
  paired f g .snd = funExt λ
    { (zero , _) → f .snd
    ; (suc zero , _) → g .snd
    ; (suc (suc k) , ()) }

  first : Space →∙ A
  first = Finite.projection family fzero
  second : Space →∙ B
  second = Finite.projection family fone

  first-paired : {X : Pointed ℓ'} (f : X →∙ A) (g : X →∙ B) → first ∘∙ paired f g ≡ f
  first-paired f g = ΣPathP (refl , sym (rUnit (f .snd)))
  second-paired : {X : Pointed ℓ'} (f : X →∙ A) (g : X →∙ B) → second ∘∙ paired f g ≡ g
  second-paired f g = ΣPathP (refl , sym (rUnit (g .snd)))

  left : A →∙ Space
  left = paired (idfun∙ A) (const∙ A B)
  right : B →∙ Space
  right = paired (const∙ B A) (idfun∙ B)

  module Homotopy (n : ℕ) where
    module P = AbGroupStr (πAb n Space .snd)
    module GA = AbGroupStr (πAb n A .snd)
    module GB = AbGroupStr (πAb n B .snd)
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

    first-left : (x : πAb n A .fst)
      → πAbMap n first .fst (πAbMap n left .fst x) ≡ x
    first-left x = map-compose-path n first left (idfun∙ A)
      (first-paired (idfun∙ A) (const∙ A B)) x ∙ map-identity-point n A x

    first-right : (x : πAb n B .fst)
      → πAbMap n first .fst (πAbMap n right .fst x) ≡ GA.0g
    first-right x = map-compose-path n first right (const∙ B A)
      (first-paired (const∙ B A) (idfun∙ B)) x ∙ map-constant-zero n x

    second-left : (x : πAb n A .fst)
      → πAbMap n second .fst (πAbMap n left .fst x) ≡ GB.0g
    second-left x = map-compose-path n second left (const∙ A B)
      (second-paired (idfun∙ A) (const∙ A B)) x ∙ map-constant-zero n x

    second-right : (x : πAb n B .fst)
      → πAbMap n second .fst (πAbMap n right .fst x) ≡ x
    second-right x = map-compose-path n second right (idfun∙ B)
      (second-paired (const∙ B A) (idfun∙ B)) x ∙ map-identity-point n B x

    decomposition : (x : πAb n Space .fst)
      → x ≡ P._+_ (πAbMap n left .fst (πAbMap n first .fst x))
          (πAbMap n right .fst (πAbMap n second .fst x))
    decomposition x = coordinate-injective x _
      (sym (IsGroupHom.pres· (πAbMap n first .snd) _ _
        ∙ cong₂ GA._+_ (first-left (πAbMap n first .fst x))
            (first-right (πAbMap n second .fst x))
        ∙ GA.+IdR (πAbMap n first .fst x)))
      (sym (IsGroupHom.pres· (πAbMap n second .snd) _ _
        ∙ cong₂ GB._+_ (second-left (πAbMap n first .fst x))
            (second-right (πAbMap n second .fst x))
        ∙ GB.+IdL (πAbMap n second .fst x)))

    map-on-pair : {X : Pointed ℓ'} {Z : Pointed ℓ} (k : Space →∙ Z)
      (f : X →∙ A) (g : X →∙ B) (x : πAb n X .fst)
      → πAbMap n (k ∘∙ paired f g) .fst x
        ≡ AbGroupStr._+_ (πAb n Z .snd)
          (πAbMap n (k ∘∙ left) .fst (πAbMap n f .fst x))
          (πAbMap n (k ∘∙ right) .fst (πAbMap n g .fst x))
    map-on-pair {Z = Z} k f g x = map-compose n k (paired f g) x
      ∙ cong (πAbMap n k .fst) (decomposition z)
      ∙ IsGroupHom.pres· (πAbMap n k .snd) _ _
      ∙ cong₂ (AbGroupStr._+_ (πAb n Z .snd))
          (sym (map-compose n k left _) ∙ cong (πAbMap n (k ∘∙ left) .fst)
            (map-compose-path n first (paired f g) f (first-paired f g) x))
          (sym (map-compose n k right _) ∙ cong (πAbMap n (k ∘∙ right) .fst)
            (map-compose-path n second (paired f g) g (second-paired f g) x))
      where z = πAbMap n (paired f g) .fst x
