{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeJointCharacter where

-- Add the three readings to a character on the common base of the
-- comparison. Rotations which already come from the base vanish.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
open import ProbeCharacter using (χ; map; sum; module Read; module Joint; module B)
open import ProbeCharacterConditions using (Projective; Second; Drops)
open import TowerProbe using (P; G; v; ip; iv; a; x)
open import TowerProbeComparison using (X; module I; g; c)
open import ProbeComparisonEntries using (α; ν; main; iG; ic)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

abstract
  along : {A B : Pointed₀} (f : A →∙ B) (h : χ A) → Drops A h → Drops B (map f h)
  along f h (a , b , c) = (λ z → cong (fst h)
    (SqRed⁺-natural 55 4 f (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))
      ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 f (SqRed⁺ 52 1 z)
        ∙ cong (SqRed⁺ 53 2) (SqRed⁺-natural 52 1 f z))) ∙ a _) ,
    (λ z → cong (fst h) (SqRed⁺-natural 54 5 f (SqRed⁺ 53 1 z)
      ∙ cong (SqRed⁺ 54 5) (SqRed⁺-natural 53 1 f z)) ∙ b _) ,
    λ z → cong (fst h) (SqRed⁺-natural 52 7 f z) ∙ c _

  both : {A : Pointed₀} (f h : χ A) → Drops A f → Drops A h → Drops A (sum f h)
  both f h (a , b , c) (d , e , r) = (λ z → cong₂ B._+_ (a z) (d z)) ,
    (λ z → cong₂ B._+_ (b z) (e z)) , λ z → cong₂ B._+_ (c z) (r z)

module With (p : χ P) (h : χ (K 51)) (i : χ I.Z) where
  on-G = sum (map ip p) (map iv h)
  private
    module J = Joint G I.Z on-G i using (first; h; second)
    module F = Exact.Functor ℤ/2 59 using (compose; identity)
  test = J.h

  abstract
    base : (z : fst (H G 59)) → fst test (coHomFun∙ 59 g z) ≡ fst on-G z
    base = J.first

    low : (z : fst (H I.Z 59)) → fst test (coHomFun∙ 59 c z) ≡ fst i z
    low = J.second

    middle : (z : fst (H (K 51) 59)) → fst test (coHomFun∙ 59 α z) ≡ fst p (coHomFun∙ 59 a z)
    middle z = cong (fst test) (sym (F.compose g x z)) ∙ base (coHomFun∙ 59 x z)
      ∙ cong₂ B._+_ (Read.along-class ip p 51 x a main z)
        (Read.off iv h x (λ _ → snd x) z) ∙ B.+IdR _

    high : (z : fst (H (K 51) 59)) → fst test (coHomFun∙ 59 ν z) ≡ fst h z
    high z = cong (fst test) (sym (F.compose g v z)) ∙ base (coHomFun∙ 59 v z)
      ∙ cong₂ B._+_ (Read.off ip p v (λ _ → refl) z)
        (Read.along iv h v (idfun∙ (K 51)) (λ _ → refl) z ∙ cong (fst h) (F.identity (K 51) z))
      ∙ B.+IdL _

    drops : Projective p → Second h → Drops I.Z i → Drops X test
    drops e f k = both (map iG on-G) (map ic i) (along iG on-G
      (both (map ip p) (map iv h) proj (along iv h (Second.drops f)))) (along ic i k)
      where
      module J₀ = Projective {p} e
      module D = Read ip p
      proj : Drops G (map ip p)
      proj = (λ z → D.fourth z (J₀.gap52 _)) , (λ z → D.fifth z (J₀.gap54 _)) ,
        λ z → D.seventh z (J₀.gap52 _)
