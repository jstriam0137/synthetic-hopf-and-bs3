{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixCupSphere where

-- The coefficient comparison need only hold on S⁶ × S⁶. The
-- connectivity of pointed mapping spaces extends it to K(ℤ,6)².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import StemSeven.SixCupTest using (Compatible; Essential)
import StemSeven.SixCupTest as U
open import StemSeven.SixParity using (NoOne; six)
open import StemSeven.SquareTests using (Six)

private
  K = coHomK-ptd 6
  module One (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 14 (typ Y))
    (A : Pointed₀) (c : isConnected 7 (typ A))
    (f g : typ K → A →∙ Y) (p : (s : S₊ 6) (a : typ A) →
      fst (f Tr.∣ s ∣ₕ) a ≡ fst (g Tr.∣ s ∣ₕ) a) where

    small : isOfHLevel 8 (A →∙ Y)
    small = isConnected→∙ {A = A} {B = Y} 7 7 c level

    abstract
      agree : (u : typ K) → f u ≡ g u
      agree = Tr.elim (λ x → isOfHLevelPath 8 small (f x) (g x))
        λ s → →∙Homogeneous≡ hom (funExt (p s))

  module Both (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 14 (typ Y))
    (f g : typ K → typ K → typ Y)
    (fl : (x : typ K) → f (pt K) x ≡ pt Y) (fr : (x : typ K) → f x (pt K) ≡ pt Y)
    (gl : (x : typ K) → g (pt K) x ≡ pt Y) (gr : (x : typ K) → g x (pt K) ≡ pt Y)
    (p : (s t : S₊ 6) → f Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ g Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ) where

    module L = One Y hom level (S₊∙ 6) (sphereConnected 6)
      (λ x → (λ t → f x Tr.∣ t ∣ₕ) , fr x) (λ x → (λ t → g x Tr.∣ t ∣ₕ) , gr x) p
    module R = One Y hom level K (isConnectedKn 5)
      (λ y → (λ x → f x y) , fl y) (λ y → (λ x → g x y) , gl y)
      (λ t x → cong (λ v → fst v t) (L.agree x))

    abstract
      extend : (x y : typ K) → f x y ≡ g x y
      extend x y = cong (λ v → fst v x) (R.agree y)

L = coHomK-ptd 6 →∙ EM∙ ℤ/2 6
H = coHomK-ptd 12 →∙ EM∙ ℤ/2 12

module On (l : L) (h : H) where
  private
    Y = EM∙ ℤ/2 12
    a : typ K → typ K → typ Y
    a x y = fst h (x ⌣ₖ y)
    cup = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = 6} {m = 6}
    b : typ K → typ K → typ Y
    b x y = cup (fst l x) (fst l y)

  Test = (s t : S₊ 6) → a Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ b Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ

  abstract
    compare : Test → Compatible (fst l) (fst h)
    compare p = Both.extend Y (isHomogeneousEM 12) (hLevelEM ℤ/2 12) a b
      (λ x → snd h) (λ x → cong (fst h) (snd (⌣ₖ∙ 6 6 x)) ∙ snd h)
      (λ x → cong (λ z → cup z (fst l x)) (snd l) ∙ Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} 6 6 (fst l x))
      (λ x → cong (cup (fst l x)) (snd l) ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} 6 6 (fst l x))
      p

    criterion : Essential (fst h) → Test → Six
    criterion e p = six (U.On.result (fst l) (fst h) e (compare p))

