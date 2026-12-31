{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryRowReduction where

-- Eliminate a single binary coordinate by Gaussian elimination.
-- If the functional kills the leading axis, leave it in place and
-- recurse on the tail. Only mere evidence of nonvanishing is needed.
open import Cubical.Foundations.Prelude
import Cubical.Data.Sum as Sum
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Nat using (snotz)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import PlaneComplement public using (Bit; Plane; zero; one; both)
import BinaryHyperplane as Three
open IsGroupHom

Add : Group₀ → Group₀
Add = DirProd Bit
Cut : Group₀ → Type₀
Cut A = (p : GroupHom (Add A) Bit) → isInIm p one → GroupEquiv A (kerGroup p)

private module B = GroupStr (snd Bit)
module Row {A : Group₀} (p : GroupHom (Add A) Bit) where
  private module G = GroupStr (snd A)
  pivot = fst p (one , G.1g)

  tail : GroupHom A Bit
  fst tail x = fst p (zero , x)
  snd tail = makeIsGroupHom λ x y → pres· (snd p) (zero , x) (zero , y)

  private
    abstract
      formula : (i : fst Bit) (x : fst A) →
        fst p (i , x) ≡ fst p (i , G.1g) B.· fst tail x
      formula i x = cong (fst p) (≡-× (sym (B.·IdR i)) (sym (G.·IdL x)))
        ∙ pres· (snd p) (i , G.1g) (zero , x)

    project : GroupHom (kerGroup p) A
    fst project y = snd (fst y)
    snd project = makeIsGroupHom λ x y → refl

  module Use (o : pivot ≡ one) where
    private
      abstract
        unit : (i : fst Bit) → fst p (i , G.1g) ≡ i
        unit = ℤ/2-elim {A = λ i → fst p (i , G.1g) ≡ i} (pres1 (snd p)) o

        inj : isInjective project
        inj ((i , x) , h) z = kerGroup≡ p
          (≡-× (sym (unit i) ∙ cong (λ y → fst p (i , y)) (sym z) ∙ h) z)

        onto : isSurjective project
        onto x = let i = B.inv (fst tail x) in T.∣ ((i , x) ,
          formula i x ∙ cong (B._· fst tail x) (unit i) ∙ B.·InvL _) , refl ∣₁

    chart : GroupEquiv A (kerGroup p)
    chart = invGroupEquiv (BijectionIsoToGroupEquiv (bijIso project inj onto))

  module Keep (z : pivot ≡ zero) where
    abstract
      read : (i : fst Bit) (x : fst A) → fst p (i , x) ≡ fst tail x
      read i x = formula i x ∙ cong (B._· fst tail x)
        (ℤ/2-elim {A = λ j → fst p (j , G.1g) ≡ zero} (pres1 (snd p)) z i) ∙ B.·IdL _

      hit : isInIm p one → isInIm tail one
      hit = T.map (λ { ((i , x) , t) → x , sym (read i x) ∙ t })

    private
      f : GroupHom (Add (kerGroup tail)) (kerGroup p)
      fst f (i , x , h) = (i , x) , read i x ∙ h
      snd f = makeIsGroupHom λ x y → kerGroup≡ p refl

      abstract
        inj : isInjective f
        inj x t = ≡-× (cong (λ y → fst (fst y)) t)
          (kerGroup≡ tail (cong (λ y → snd (fst y)) t))

        onto : isSurjective f
        onto ((i , x) , h) = T.∣ (i , x , sym (read i x) ∙ h) , kerGroup≡ p refl ∣₁

    chart : GroupEquiv (Add (kerGroup tail)) (kerGroup p)
    chart = BijectionIsoToGroupEquiv (bijIso f inj onto)

step : {A : Group₀} → Cut A → Cut (Add A)
step c p h = Sum.rec
  (λ z → compGroupEquiv (GroupEquivDirProd idGroupEquiv (c R.tail (R.Keep.hit z h)))
    (R.Keep.chart z))
  R.Use.chart (both R.pivot)
  where module R = Row p

-- Retain the established three-variable pivot order as the base case.
three : Cut Plane
three p h = Three.At.With.kernel p one (λ q → snotz (cong fst q))
  (λ x → T.∣ both (fst p x) ∣₁)
  (λ z → T.rec Empty.isProp⊥ (λ { (v , t) → snotz (cong fst (sym t ∙ z v)) }) h)
  idGroupEquiv

four : Cut (Add Plane)
four = step three
