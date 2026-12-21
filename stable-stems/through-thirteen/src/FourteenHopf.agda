{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenHopf where

private
  module FourteenCup where
    -- The coefficient comparison need only hold on S¹⁴ × S¹⁴. The
    -- connectivity of pointed mapping spaces extends it to K(ℤ,14)².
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
    open import FourteenReduction using (Compatible; Essential)
    import FourteenReduction as U
    open import FourteenParity using (NoOne)

    private
      K = coHomK-ptd 14
      module One (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 30 (typ Y))
        (A : Pointed₀) (c : isConnected 15 (typ A))
        (f g : typ K → A →∙ Y) (p : (s : S₊ 14) (a : typ A) →
          fst (f Tr.∣ s ∣ₕ) a ≡ fst (g Tr.∣ s ∣ₕ) a) where

        small : isOfHLevel 16 (A →∙ Y)
        small = isConnected→∙ {A = A} {B = Y} 15 15 c level

        abstract
          agree : (u : typ K) → f u ≡ g u
          agree = Tr.elim (λ x → isOfHLevelPath 16 small (f x) (g x))
            λ s → →∙Homogeneous≡ hom (funExt (p s))

      module Both (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 30 (typ Y))
        (f g : typ K → typ K → typ Y)
        (fl : (x : typ K) → f (pt K) x ≡ pt Y) (fr : (x : typ K) → f x (pt K) ≡ pt Y)
        (gl : (x : typ K) → g (pt K) x ≡ pt Y) (gr : (x : typ K) → g x (pt K) ≡ pt Y)
        (p : (s t : S₊ 14) → f Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ g Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ) where

        module L = One Y hom level (S₊∙ 14) (sphereConnected 14)
          (λ x → (λ t → f x Tr.∣ t ∣ₕ) , fr x) (λ x → (λ t → g x Tr.∣ t ∣ₕ) , gr x) p
        module R = One Y hom level K (isConnectedKn 13)
          (λ y → (λ x → f x y) , fl y) (λ y → (λ x → g x y) , gl y)
          (λ t x → cong (λ v → fst v t) (L.agree x))

        abstract
          extend : (x y : typ K) → f x y ≡ g x y
          extend x y = cong (λ v → fst v x) (R.agree y)

    L = coHomK-ptd 14 →∙ EM∙ ℤ/2 14
    H = coHomK-ptd 28 →∙ EM∙ ℤ/2 28

    module On (l : L) (h : H) where
      private
        Y = EM∙ ℤ/2 28
        a : typ K → typ K → typ Y
        a x y = fst h (x ⌣ₖ y)
        cup = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = 14} {m = 14}
        b : typ K → typ K → typ Y
        b x y = cup (fst l x) (fst l y)

      Test = (s t : S₊ 14) → a Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ b Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ

      abstract
        compare : Test → Compatible (fst l) (fst h)
        compare p = Both.extend Y (isHomogeneousEM 28) (hLevelEM ℤ/2 28) a b
          (λ x → snd h) (λ x → cong (fst h) (snd (⌣ₖ∙ 14 14 x)) ∙ snd h)
          (λ x → cong (λ z → cup z (fst l x)) (snd l) ∙ Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} 14 14 (fst l x))
          (λ x → cong (cup (fst l x)) (snd l) ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} 14 14 (fst l x))
          p

        criterion : Essential (fst h) → Test → NoOne
        criterion e p = U.On.result (fst l) (fst h) e (compare p)

open import Cubical.Foundations.Prelude
import Cubical.HITs.Truncation as Tr
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import StemSeven.CupIteration

open import Cubical.Data.Nat using (ℕ; suc)

-- Reduction of cup products, uniform in both positive degrees.
module RightDegree (m : ℕ) where
  private module Loop where
    -- Left multiplication by a circle commutes with right multiplication
    -- by a fixed class, including the change of basepoint on loops.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; +-assoc)
    open import Cubical.HITs.S1 using (base; loop)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Homotopy.EilenbergMacLane.Base
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Homotopy.Loopspace using (Ω→)
    open import HopfInvariantOne.Geometry.EMCircleDetection using (circle-loop)
    open import HopfInvariantOne.Geometry.CircleCupEquivalence using (circle-generator; cup-circle)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; circle-loop-natural)
    open import HopfInvariantOne.SteenrodSource.CupArithmetic

    right : (n : ℕ) → EM ℤ/2 (suc m) → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (n + (suc m))
    right n b = (λ x → mul n (suc m) x b) , mul-zero-left n (suc m) b

    private
      a : (n : ℕ) (x : EM ℤ/2 1) (y : EM ℤ/2 n) (b : EM ℤ/2 (suc m)) →
        mul 1 (n + (suc m)) x (mul n (suc m) y b) ≡ mul (suc n) (suc m) (mul 1 n x y) b
      a n x y b = sym (degree-loop _ (+-assoc 1 n (suc m)) _)
        ∙ fromPathP (mul-assoc 1 n (suc m) x y b)

    abstract
      loop-right : (n : ℕ) (y : EM ℤ/2 n) (b : EM ℤ/2 (suc m)) →
        cup-loop (n + (suc m)) (mul n (suc m) y b) ≡ fst (Ω→ (right (suc n) b)) (cup-loop n y)
      loop-right n y b = cong circle-loop
        (→∙Homogeneous≡ (isHomogeneousEM (suc (n + (suc m))))
          (funExt λ s → a n (fst circle-generator s) y b))
        ∙ circle-loop-natural (right (suc n) b) (cup-circle n y)

      loop-filler : {Y : Type₀} {u v : Y} (r : v ≡ u) (p : u ≡ u) (q : v ≡ v)
        → p ≡ sym r ∙∙ q ∙∙ r → PathP (λ j → r (~ j) ≡ r (~ j)) p q
      loop-filler r p q e = _◁_ {A = λ j → r (~ j) ≡ r (~ j)} e
        (λ j → doubleCompPath-filler (sym r) q r (~ j))

  module CupSteps where
    -- Iterate the meridian rule in the same index as the mod-two
    -- product. Compare the two conventions for addition only once.
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
    open import Cubical.Foundations.Pointed
    open import Cubical.HITs.S1 using (base; loop)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import HopfInvariantOne.Geometry.CircleCupEquivalence using (cup-circle)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
    open import Cubical.ZCohomology.GroupStructure using (0ₖ)
    open Loop

    module At (y : coHomK (suc m)) where
      b = red m y
      product : (n : ℕ) → S₊ (suc n) → coHomK (suc (n + (suc m)))
      product zero base = 0ₖ _
      product zero (loop i) = Kn→ΩKn+1 (suc m) y i
      product (suc n) north = 0ₖ _
      product (suc n) south = 0ₖ _
      product (suc n) (merid s i) = Kn→ΩKn+1 (suc (n + (suc m))) (product n s) i

      abstract
        compare : (n : ℕ) (s : S₊ (suc n)) →
          PathP (λ i → coHomK (suc (Cubical.Data.Nat.+-suc n m (~ i))))
            (_⌣ₖ_ {n = suc n} {m = (suc m)} Tr.∣ s ∣ₕ y) (product n s)
        compare zero base = refl
        compare zero (loop i) j = Kn→ΩKn+1 (suc m) y i
        compare (suc n) north j = 0ₖ _
        compare (suc n) south j = 0ₖ _
        compare (suc n) (merid s i) j = Kn→ΩKn+1 _ (compare n s j) i

        step : (n : ℕ) (s : S₊ (suc n)) →
          red (n + (suc m)) (product n s) ≡ mul (suc n) (suc m) (gen n s) b
        step zero base = sym (mul-zero-left 1 (suc m) b)
        step zero (loop i) j = loop-filler (snd (cup-circle (suc m) b)) (cong (red (suc m)) (Kn→ΩKn+1 (suc m) y))
          (cong (fst (cup-circle (suc m) b)) loop) (link m y) j i
        step (suc n) north = sym (mul-zero-left (suc (suc n)) (suc m) b)
        step (suc n) south = sym (mul-zero-left (suc (suc n)) (suc m) b)
        step (suc n) (merid s i) j = loop-filler (snd (right (suc (suc n)) b))
          (cong (red (suc (n + (suc m)))) (Kn→ΩKn+1 (suc (n + (suc m))) (product n s)))
          (cong (fst (right (suc (suc n)) b)) (cup-loop (suc n) (gen n s)))
          (link (n + (suc m)) (product n s)
            ∙ cong (cup-loop (suc (n + (suc m)))) (step n s) ∙ loop-right (suc n) (gen n s) b) j i

-- No map S²⁷ → S¹⁴ has Hopf invariant one.
open import Cubical.Data.Nat using (module PlusBis)
open FourteenCup using (L; H; module On)
open import FourteenParity using (NoOne; Even; even; onto)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import SuspensionComposition using (iterate)

l : L
l = red 13 , point 13
h : H
h = red 27 , point 27
module A = On l h
private module CupSteps = RightDegree.CupSteps 13

abstract
  test : A.Test
  test s t = cong (red 27) (CupSteps.At.compare Tr.∣ t ∣ₕ 13 s) ∙ CupSteps.At.step Tr.∣ t ∣ₕ 13 s
    ∙ mul-source 14 14 (gen 13 s) (gen 13 t) ∙ degree-loop 28 (PlusBis.+'≡+ 14 14) _

  excludes : NoOne
  excludes = A.criterion (nonzero 27) test

  parity : Even
  parity = even excludes

  double : isSurjective (iterate 25 12 2)
  double = onto excludes
