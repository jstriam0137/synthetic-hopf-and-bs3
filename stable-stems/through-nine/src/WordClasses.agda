{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordClasses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
import Cubical.HITs.James.Base as J
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isSet-Sn→∙EM)
import Cubical.ZCohomology.GroupStructure as Z
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
import OddJames
open import CohomologyCoordinates

-- The first coordinate is evaluation on a letter. Derivation takes
-- its coefficient to the same based sphere map at every word.
module First (A : AbGroup ℓ-zero) (k : ℕ) where
  private
    d = suc k
    X = S₊∙ d
    W = J.James X
    Y = EM∙ A d
    K = coHomK-ptd d
    module L = OddJames.Letters X A k
    module C = With.At A k
    maps = X →∙ Y

    restrict : Iso (K →∙ Y) maps
    Iso.fun restrict f = (λ x → fst f T.∣ x ∣ₕ) , snd f
    Iso.inv restrict g = T.rec (hLevelEM A d) (fst g) , snd g
    Iso.sec restrict g = refl
    Iso.ret restrict f = →∙Homogeneous≡ (isHomogeneousEM {G = A} d)
      (funExt (T.elim (λ _ → isOfHLevelPath (2 + d) (hLevelEM A d) _ _) λ _ → refl))

    constant : isConnected 2 W → Iso maps S.∥ (W → maps) ∥₂
    Iso.fun (constant conn) g = S.∣ (λ _ → g) ∣₂
    Iso.inv (constant conn) = S.rec (isSet-Sn→∙EM A d) (λ f → f J.[])
    Iso.sec (constant conn) = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (funExt λ w → cong (T.rec (isSet-Sn→∙EM A d) f)
        (isContr→isProp conn T.∣ J.[] ∣ₕ T.∣ w ∣ₕ))
    Iso.ret (constant conn) g = refl

  abstract
    linear : isConnected 2 W → (c : W → coHomK d)
      → ((x : S₊ d) (w : W) → c (x J.∷ w) ≡ Z._+ₖ_ {n = d} T.∣ x ∣ₕ (c w))
      → Coordinates d c Y
    linear conn c law = detect (realize d c Y) (S.map L.derive) L.injective
      (subst isEquiv (sym (funExt compute)) (isoToIsEquiv (compIso restrict (constant conn))))
      where
      compute : (f : K →∙ Y) → S.map L.derive (realize d c Y f) ≡ Iso.fun (constant conn) (Iso.fun restrict f)
      compute f = cong S.∣_∣₂ (funExt λ w → C.compute X _ (L.prefix (fst f ∘ c) w)
        (Iso.fun restrict f) λ x → cong (fst f) (law x w) ∙ C.add f _ _)

-- A step raises the degree by the dimension of a letter. The lower
-- coordinate now has coefficients in the space of based sphere maps.
module Step (A : AbGroup ℓ-zero) (d k : ℕ) where
  private
    n = 2 + k
    m = d + n
    X = S₊∙ (suc d)
    W = J.James X
    Y = EM∙ A (suc m)
    K = coHomK-ptd (suc m)
    R = X →∙ Y ∙
    module L = OddJames.Letters X A m
    module C = With.At A m

  abstract
    raise : (c : W → coHomK n) (b : W → coHomK (suc m))
      (s : (K →∙ Y) → (coHomK-ptd n →∙ R)) → isEquiv s
      → ((f : K →∙ Y) (w : W) (x : typ X) →
          fst f (b (x J.∷ w)) ≡
          E._+ₖ_ {G = A} {n = suc m}
            (fst (fst (s f) (c w)) x) (fst f (b w)))
      → Coordinates n c (EM∙ A n) → Coordinates (suc m) b Y
    raise c b s e law small = detect (realize (suc m) b Y) (S.map L.derive) L.injective
      (subst isEquiv (sym (funExt compute)) (snd (compEquiv (s , e)
        (realize n c R , subst (Coordinates n c) (sym (With.sphere A (suc d) n)) small))))
      where
      compute : (f : K →∙ Y) → S.map L.derive (realize (suc m) b Y f) ≡ realize n c R (s f)
      compute f = cong S.∣_∣₂ (funExt λ w → C.compute X _ (L.prefix (fst f ∘ b) w)
        (fst (s f) (c w)) (law f w))
