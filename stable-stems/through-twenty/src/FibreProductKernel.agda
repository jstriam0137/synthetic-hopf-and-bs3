{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreProductKernel where

-- If we change just the right factor of a product, any class on the
-- fibre lost in this change comes from the right factor itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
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

module Over (d : ℕ) (bound : 2 + d ≤ 82) (bound′ : suc d ≤ 82)
    {U Z Y T₀ : Pointed₀} (f : Product∙ U Z →∙ Y) (a : T₀ →∙ Z)
    (small : isConnected 42 (typ U)) (other : isConnected 42 (typ Z))
    (top : isConnected 43 (typ Y)) (test-base : isConnected 42 (typ T₀)) where
  W = fiber∙ f
  r : W →∙ Product∙ U Z
  r = fst , refl
  module S = ProbeComparisonProduct.Split d bound {U} {Z} small other
  X = Product∙ U T₀
  u : X →∙ S.D
  fst u x = fst x , fst a (snd x)
  snd u i = pt U , snd a i
  module Pull = FibreRestrictionKernel.Along 40 d f u
    (small ∧c other) top (small ∧c test-base) bound′ using (h; module At-map)
  module B = AbGroupStr (snd Scalars)
  W′ = fiber∙ (f ∘∙ u)
  restrict : W′ →∙ W
  restrict = Pull.h

  right = S.q ∘∙ r
  Result : fst (H W d) → Type
  Result x = Σ[ z ∈ fst (H Z d) ] (coHomFun∙ d right z ≡ x) × (coHomFun∙ d a z ≡ 0ₕ∙ d)
  private
    l = left-inclusion U T₀
    j = right-inclusion U T₀
    module F = Exact.Functor ℤ/2 d using (compose; homotopy)
    module A = AbGroupStr (snd (H S.D d))
    abstract
      base : (z : fst (H S.D d)) → coHomFun∙ d u z ≡ 0ₕ∙ d → Result (coHomFun∙ d r z)
      base z e = coHomFun∙ d S.r z ,
        (sym (F.compose r S.q (coHomFun∙ d S.r z)) ∙ cong (coHomFun∙ d r)
          (sym (A.+IdL _) ∙ cong (A._+ coHomFun∙ d S.q (coHomFun∙ d S.r z))
            (sym (cong (coHomFun∙ d S.p) first ∙ pres1 (snd (coHomHom∙ d S.p)))) ∙ sym (S.combine z))) ,
        second
        where
        first : coHomFun∙ d S.l z ≡ 0ₕ∙ d
        first = F.homotopy S.l (u ∘∙ l) (λ x i → x , snd a (~ i)) z ∙ sym (F.compose l u z)
          ∙ cong (coHomFun∙ d l) e ∙ pres1 (snd (coHomHom∙ d l))
        second : coHomFun∙ d a (coHomFun∙ d S.r z) ≡ 0ₕ∙ d
        second = F.compose a S.r z ∙ F.homotopy _ (u ∘∙ j) (λ _ → refl) z ∙ sym (F.compose j u z)
          ∙ cong (coHomFun∙ d j) e ∙ pres1 (snd (coHomHom∙ d j))
  abstract
    kernel : (z : fst (H W d)) → coHomFun∙ d restrict z ≡ 0ₕ∙ d → T.∥ Result z ∥₁
    kernel z e = T.map (λ { (v , t , d′) → subst Result t (base v d′) }) (Pull.At-map.obtain z e)
