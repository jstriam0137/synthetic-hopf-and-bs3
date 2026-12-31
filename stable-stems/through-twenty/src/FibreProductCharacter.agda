{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreProductCharacter where

-- Restrict one factor of the base of a fibre. To retain a linear
-- functional on the fibre it suffices to realize its restriction
-- on that factor through the new test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion; right-inclusion)
open import ProbeComparisonProduct using (_∧c_)
import ProbeComparisonProduct
import FibreRestrictionKernel

module Over {U Z Y T₀ : Pointed₀} (f : Product∙ U Z →∙ Y) (a : T₀ →∙ Z)
    (small : isConnected 42 (typ U)) (other : isConnected 42 (typ Z))
    (top : isConnected 43 (typ Y)) (test-base : isConnected 42 (typ T₀)) where
  W = fiber∙ f
  r : W →∙ Product∙ U Z
  r = fst , refl
  module S = ProbeComparisonProduct.Split 59 (21 , refl) {U} {Z} small other
  X = Product∙ U T₀
  u : X →∙ S.D
  fst u x = fst x , fst a (snd x)
  snd u i = pt U , snd a i
  module Pull = FibreRestrictionKernel.Along 40 59 f u
    (small ∧c other) top (small ∧c test-base) (22 , refl) using (h; module At-map)
  module B = AbGroupStr (snd Scalars)
  W′ = fiber∙ (f ∘∙ u)
  restrict : W′ →∙ W
  restrict = Pull.h
  module At-test (χ : AbGroupHom (H W 59) Scalars) (test : AbGroupHom (H T₀ 59) Scalars)
      (right : (z : fst (H Z 59)) → fst χ (coHomFun∙ 59 r (coHomFun∙ 59 S.q z)) ≡
        fst test (coHomFun∙ 59 a z)) where
    private
      l = left-inclusion U T₀
      j = right-inclusion U T₀
      module F = Exact.Functor ℤ/2 59 using (compose; homotopy)
    abstract
      base : (z : fst (H S.D 59)) → coHomFun∙ 59 u z ≡ 0ₕ∙ 59 → fst χ (coHomFun∙ 59 r z) ≡ false
      base z e = cong (fst χ) (cong (coHomFun∙ 59 r) (S.combine z)
          ∙ pres· (snd (coHomHom∙ 59 r)) x y) ∙ pres· (snd χ) (coHomFun∙ 59 r x) (coHomFun∙ 59 r y)
        ∙ cong₂ B._+_ (cong (fst χ) (cong (coHomFun∙ 59 r) (cong (coHomFun∙ 59 S.p) first
          ∙ pres1 (snd (coHomHom∙ 59 S.p))) ∙ pres1 (snd (coHomHom∙ 59 r))) ∙ pres1 (snd χ))
          (right (coHomFun∙ 59 S.r z) ∙ cong (fst test) second ∙ pres1 (snd test)) ∙ B.+IdL _
        where
        x y : fst (H S.D 59)
        x = coHomFun∙ 59 S.p (coHomFun∙ 59 S.l z)
        y = coHomFun∙ 59 S.q (coHomFun∙ 59 S.r z)
        first : coHomFun∙ 59 S.l z ≡ 0ₕ∙ 59
        first = F.homotopy S.l (u ∘∙ l) (λ x i → x , snd a (~ i)) z ∙ sym (F.compose l u z)
          ∙ cong (coHomFun∙ 59 l) e ∙ pres1 (snd (coHomHom∙ 59 l))
        second : coHomFun∙ 59 a (coHomFun∙ 59 S.r z) ≡ 0ₕ∙ 59
        second = F.compose a S.r z ∙ F.homotopy _ (u ∘∙ j) (λ _ → refl) z ∙ sym (F.compose j u z)
          ∙ cong (coHomFun∙ 59 j) e ∙ pres1 (snd (coHomHom∙ 59 j))

      kernel : (z : fst (H W 59)) → coHomFun∙ 59 restrict z ≡ 0ₕ∙ 59 → fst χ z ≡ false
      kernel z e = T.rec (B.is-set _ _) (λ { (v , t , d) → cong (fst χ) (sym t) ∙ base v d })
        (Pull.At-map.obtain z e)
