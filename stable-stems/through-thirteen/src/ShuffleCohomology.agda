{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ShuffleCohomology where

-- The two intermediate cones have no classes in the degrees used
-- by the secondary operation. In degree 32 every class on the
-- three-cell cone comes from the top cell, so an even projection
-- suffices to kill its pullback.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun; suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import HopfInvariantOne.Geometry.CofiberCohomologyPuppe using (module CofiberTerm)
open import HigherStems.ScalarComposition using (degree)
open import FourCell using (module At)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import EvenPullback

EmptyAt : ℕ → Pointed₀ → Type₀
EmptyAt n A = (x : coHomRed n ℤ/2 A) → x ≡ 0ₕ∙ n

Null : (n : ℕ) {A B : Pointed₀} → (A →∙ B) → Type₀
Null n {B = B} a = (x : coHomRed n ℤ/2 B) → coHomFun∙ n a x ≡ 0ₕ∙ n

abstract
  suspend-null : (d : ℕ) {A B : Pointed₀} (a : A →∙ B) → Null d a → Null (suc d) (suspFun∙ (fst a))
  suspend-null d {A} {B} a z x = cong (coHomFun∙ (suc d) (suspFun∙ (fst a)))
    (sym (S.up-down {B} x)) ∙ S.up-natural a (fst (S.down {B}) x)
      ∙ cong (fst (S.up {A})) (z _) ∙ IsGroupHom.pres1 (snd (S.up {A}))
    where module S = Suspension ℤ/2 d

  top : (d : ℕ) {A B W : Pointed₀} (a : A →∙ B) (v : W →∙ PointedArrow.Cofiber a) →
    EmptyAt d B → Null d (connecting∙ (fst a) ∘∙ v) → Null d v
  top d a v empty z x = PT.rec (ST.squash₂ _ _) (λ { (y , p) →
    cong (coHomFun∙ d v) (sym p) ∙ Functor.compose ℤ/2 d v (connecting∙ (fst a)) y ∙ z y })
    (CofiberTerm.kernel-quotient-image-connecting a ℤ/2 d x (empty _))

double = suspFun∙ (fst (suspFun∙ (fst (degree 29 2))))

abstract
  even : Null 32 double
  even = suspend-null 31 (suspFun∙ (fst (degree 29 2))) (suspend-null 30 (degree 29 2) (EvenPullback.At.zero 28))

private off = Sphere.Initial.other-degree

module For (g : S₊∙ 29 →∙ S₊∙ 26) where
  C = PointedArrow.Cofiber g
  abstract
    eighteen : EmptyAt 18 C
    eighteen = At.gap g 17 (off 28 16 (<→≢ (11 , refl))) (off 25 17 (<→≢ (7 , refl)))

    nineteen : EmptyAt 19 C
    nineteen = At.gap g 18 (off 28 17 (<→≢ (10 , refl))) (off 25 18 (<→≢ (6 , refl)))

    twenty-one : EmptyAt 21 C
    twenty-one = At.gap g 20 (off 28 19 (<→≢ (8 , refl))) (off 25 20 (<→≢ (4 , refl)))

    twenty-five : EmptyAt 25 C
    twenty-five = At.gap g 24 (off 28 23 (<→≢ (4 , refl))) (off 25 24 (<→≢ (0 , refl)))

    thirty-two : EmptyAt 32 C
    thirty-two = At.gap g 31 (off 28 30 (λ e → <→≢ (1 , refl) (sym e)))
      (off 25 31 (λ e → <→≢ (5 , refl) (sym e)))

module Next (g : S₊∙ 29 →∙ S₊∙ 26) (J : S₊∙ 31 →∙ PointedArrow.Cofiber g) where
    D = PointedArrow.Cofiber J
    abstract
      eighteen : EmptyAt 18 D
      eighteen = At.gap J 17 (off 30 16 (<→≢ (13 , refl))) (For.eighteen g)

      nineteen : EmptyAt 19 D
      nineteen = At.gap J 18 (off 30 17 (<→≢ (12 , refl))) (For.nineteen g)

      twenty-one : EmptyAt 21 D
      twenty-one = At.gap J 20 (off 30 19 (<→≢ (10 , refl))) (For.twenty-one g)

      twenty-five : EmptyAt 25 D
      twenty-five = At.gap J 24 (off 30 23 (<→≢ (6 , refl))) (For.twenty-five g)

      kill : (a : S₊∙ 32 →∙ D) → fst (connecting∙ (fst J) ∘∙ a) ≡ fst double → Null 32 a
      kill a e = top 32 J a (For.thirty-two g) λ x →
        Functor.homotopy ℤ/2 32 (connecting∙ (fst J) ∘∙ a) double (funExt⁻ e) x ∙ even x
