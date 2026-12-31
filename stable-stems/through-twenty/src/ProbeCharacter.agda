{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeCharacter where

-- Covariant transport of characters on reduced binary cohomology.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom
open ST using (∣_∣₂)
module B = AbGroupStr (snd Scalars)

χ : Pointed₀ → Type
χ X = AbGroupHom (H X 59) Scalars

map : {X Y : Pointed₀} → (X →∙ Y) → χ X → χ Y
map f x = compGroupHom (coHomHom∙ {G = ℤ/2} 59 f) x

sum : {X : Pointed₀} → χ X → χ X → χ X
sum {X} = addGroupHom (H X 59) Scalars

module Joint (X Y : Pointed₀) (a : χ X) (b : χ Y) where
  D = Product∙ X Y
  p : D →∙ X
  p = fst , refl
  q : D →∙ Y
  q = snd , refl
  h = sum (map (left-inclusion X Y) a) (map (right-inclusion X Y) b)
  private
    module F = Exact.Functor ℤ/2 59 using (compose; constant; homotopy; identity)
    l = left-inclusion X Y
    r = right-inclusion X Y

  abstract
    first : (x : fst (H X 59)) → fst h (coHomFun∙ 59 p x) ≡ fst a x
    first x = cong₂ B._+_ (cong (fst a) (F.compose l p x ∙ F.homotopy _ (idfun∙ X) (λ _ → refl) x
      ∙ F.identity X x)) (cong (fst b) (F.compose r p x
      ∙ F.homotopy _ (const∙ Y X) (λ _ → refl) x ∙ F.constant Y X x)
      ∙ pres1 (snd b)) ∙ B.+IdR _

    second : (x : fst (H Y 59)) → fst h (coHomFun∙ 59 q x) ≡ fst b x
    second x = cong₂ B._+_ (cong (fst a) (F.compose l q x
      ∙ F.homotopy _ (const∙ X Y) (λ _ → refl) x ∙ F.constant X Y x)
      ∙ pres1 (snd a)) (cong (fst b) (F.compose r q x ∙ F.homotopy _ (idfun∙ Y) (λ _ → refl) x
        ∙ F.identity Y x)) ∙ B.+IdL _

module Read {X Y : Pointed₀} (f : X →∙ Y) (a : χ X) where
  private module F = Exact.Functor ℤ/2 59 using (compose; constant; homotopy)

  abstract
    along : {Z : Pointed₀} (g : Y →∙ Z) (h : X →∙ Z) →
      ((x : typ X) → fst g (fst f x) ≡ fst h x) → (t : fst (H Z 59)) →
      fst (map f a) (coHomFun∙ 59 g t) ≡ fst a (coHomFun∙ 59 h t)
    along g h e t = cong (fst a) (F.compose f g t ∙ F.homotopy _ h e t)

    off : {Z : Pointed₀} (g : Y →∙ Z) →
      ((x : typ X) → fst g (fst f x) ≡ pt Z) → (t : fst (H Z 59)) →
      fst (map f a) (coHomFun∙ 59 g t) ≡ false
    off {Z} g e t = along g (const∙ X Z) e t ∙ cong (fst a) (F.constant X Z t) ∙ pres1 (snd a)

    along-class : (d : ℕ) (g : Y →∙ K d) (h : X →∙ K d) →
      ∣ g ∘∙ f ∣₂ ≡ ∣ h ∣₂ → (t : fst (H (K d) 59)) →
      fst (map f a) (coHomFun∙ 59 g t) ≡ fst a (coHomFun∙ 59 h t)
    along-class d g h e t = cong (fst a) (F.compose f g t ∙ T.rec (ST.squash₂ _ _)
      (cong (λ u → coHomFun∙ {G = ℤ/2} 59 u t)) (Iso.fun ST.PathIdTrunc₀Iso e))

    fifth : (z : fst (H Y 53)) → coHomFun∙ 54 f (SqRed⁺ 53 1 z) ≡ 0ₕ∙ 54 →
      fst (map f a) (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false
    fifth z e = cong (fst a) (SqRed⁺-natural 54 5 f (SqRed⁺ 53 1 z)
      ∙ cong (SqRed⁺ 54 5) e ∙ pres1 (snd (SqRed⁺Hom {A = X} 54 5))) ∙ pres1 (snd a)

    seventh : (z : fst (H Y 52)) → coHomFun∙ 52 f z ≡ 0ₕ∙ 52 →
      fst (map f a) (SqRed⁺ 52 7 z) ≡ false
    seventh z e = cong (fst a) (SqRed⁺-natural 52 7 f z
      ∙ cong (SqRed⁺ 52 7) e ∙ pres1 (snd (SqRed⁺Hom {A = X} 52 7))) ∙ pres1 (snd a)

    fourth : (z : fst (H Y 52)) → coHomFun∙ 52 f z ≡ 0ₕ∙ 52 →
      fst (map f a) (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))) ≡ false
    fourth z e = cong (fst a) (SqRed⁺-natural 55 4 f (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))
      ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 f (SqRed⁺ 52 1 z)
        ∙ cong (SqRed⁺ 53 2) (SqRed⁺-natural 52 1 f z
          ∙ cong (SqRed⁺ 52 1) e ∙ pres1 (snd (SqRed⁺Hom {A = X} 52 1)))
        ∙ pres1 (snd (SqRed⁺Hom {A = X} 53 2)))
      ∙ pres1 (snd (SqRed⁺Hom {A = X} 55 4))) ∙ pres1 (snd a)
