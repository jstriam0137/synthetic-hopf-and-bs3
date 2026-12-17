{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelveHopf where

private
  module TwelveCup where
    -- The coefficient comparison need only hold on S⁶ × S⁶. The
    -- connectivity of pointed mapping spaces extends it to K(ℤ,12)².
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
    open import TwelveReduction using (Compatible; Essential)
    import TwelveReduction as U
    open import TwelveParity using (NoOne)

    private
      K = coHomK-ptd 12
      module One (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 26 (typ Y))
        (A : Pointed₀) (c : isConnected 13 (typ A))
        (f g : typ K → A →∙ Y) (p : (s : S₊ 12) (a : typ A) →
          fst (f Tr.∣ s ∣ₕ) a ≡ fst (g Tr.∣ s ∣ₕ) a) where

        small : isOfHLevel 14 (A →∙ Y)
        small = isConnected→∙ {A = A} {B = Y} 13 13 c level

        abstract
          agree : (u : typ K) → f u ≡ g u
          agree = Tr.elim (λ x → isOfHLevelPath 14 small (f x) (g x))
            λ s → →∙Homogeneous≡ hom (funExt (p s))

      module Both (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 26 (typ Y))
        (f g : typ K → typ K → typ Y)
        (fl : (x : typ K) → f (pt K) x ≡ pt Y) (fr : (x : typ K) → f x (pt K) ≡ pt Y)
        (gl : (x : typ K) → g (pt K) x ≡ pt Y) (gr : (x : typ K) → g x (pt K) ≡ pt Y)
        (p : (s t : S₊ 12) → f Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ g Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ) where

        module L = One Y hom level (S₊∙ 12) (sphereConnected 12)
          (λ x → (λ t → f x Tr.∣ t ∣ₕ) , fr x) (λ x → (λ t → g x Tr.∣ t ∣ₕ) , gr x) p
        module R = One Y hom level K (isConnectedKn 11)
          (λ y → (λ x → f x y) , fl y) (λ y → (λ x → g x y) , gl y)
          (λ t x → cong (λ v → fst v t) (L.agree x))

        abstract
          extend : (x y : typ K) → f x y ≡ g x y
          extend x y = cong (λ v → fst v x) (R.agree y)

    L = coHomK-ptd 12 →∙ EM∙ ℤ/2 12
    H = coHomK-ptd 24 →∙ EM∙ ℤ/2 24

    module On (l : L) (h : H) where
      private
        Y = EM∙ ℤ/2 24
        a : typ K → typ K → typ Y
        a x y = fst h (x ⌣ₖ y)
        cup = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = 12} {m = 12}
        b : typ K → typ K → typ Y
        b x y = cup (fst l x) (fst l y)

      Test = (s t : S₊ 12) → a Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ b Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ

      abstract
        compare : Test → Compatible (fst l) (fst h)
        compare p = Both.extend Y (isHomogeneousEM 24) (hLevelEM ℤ/2 24) a b
          (λ x → snd h) (λ x → cong (fst h) (snd (⌣ₖ∙ 12 12 x)) ∙ snd h)
          (λ x → cong (λ z → cup z (fst l x)) (snd l) ∙ Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} 12 12 (fst l x))
          (λ x → cong (cup (fst l x)) (snd l) ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} 12 12 (fst l x))
          p

        criterion : Essential (fst h) → Test → NoOne
        criterion e p = U.On.result (fst l) (fst h) e (compare p)

open import Cubical.Foundations.Prelude
import Cubical.HITs.Truncation as Tr
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import StemSeven.CupIteration

private
  module Loop where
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

    right : (n : ℕ) → EM ℤ/2 12 → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (n + 12)
    right n b = (λ x → mul n 12 x b) , mul-zero-left n 12 b

    private
      a : (n : ℕ) (x : EM ℤ/2 1) (y : EM ℤ/2 n) (b : EM ℤ/2 12) →
        mul 1 (n + 12) x (mul n 12 y b) ≡ mul (suc n) 12 (mul 1 n x y) b
      a n x y b = sym (degree-loop _ (+-assoc 1 n 12) _)
        ∙ fromPathP (mul-assoc 1 n 12 x y b)

    abstract
      loop-right : (n : ℕ) (y : EM ℤ/2 n) (b : EM ℤ/2 12) →
        cup-loop (n + 12) (mul n 12 y b) ≡ fst (Ω→ (right (suc n) b)) (cup-loop n y)
      loop-right n y b = cong circle-loop
        (→∙Homogeneous≡ (isHomogeneousEM (suc (n + 12)))
          (funExt λ s → a n (fst circle-generator s) y b))
        ∙ circle-loop-natural (right (suc n) b) (cup-circle n y)

      loop-filler : {Y : Type₀} {u v : Y} (r : v ≡ u) (p : u ≡ u) (q : v ≡ v)
        → p ≡ sym r ∙∙ q ∙∙ r → PathP (λ j → r (~ j) ≡ r (~ j)) p q
      loop-filler r p q e = _◁_ {A = λ j → r (~ j) ≡ r (~ j)} e
        (λ j → doubleCompPath-filler (sym r) q r (~ j))

private
  module CupSteps where
    -- Evaluate the cup on the spherical generator and iterate its
    -- meridian relation. The degree indices here are concrete because
    -- the two cup products use different definitions of addition.
    open import Cubical.Foundations.Pointed
    open import Cubical.HITs.S1 using (base; loop)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import HopfInvariantOne.Geometry.CircleCupEquivalence using (cup-circle)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
    open Loop

    module At (y : coHomK 12) where
      b = red 11 y
      abstract
        step1 : (s : S₊ 1) → red 12 (_⌣ₖ_ {n = 1} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 1 12 (gen 0 s) b
        step1 base = sym (mul-zero-left 1 12 b)
        step1 (loop i) j = loop-filler (snd (cup-circle 12 b)) (cong (red 12) (Kn→ΩKn+1 12 y))
          (cong (fst (cup-circle 12 b)) loop) (link 11 y) j i

        step2 : (s : S₊ 2) → red 13 (_⌣ₖ_ {n = 2} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 2 12 (gen 1 s) b
        step2 north = sym (mul-zero-left 2 12 b)
        step2 south = sym (mul-zero-left 2 12 b)
        step2 (merid s i) j = loop-filler (snd (right 2 b))
          (cong (red 13) (Kn→ΩKn+1 13 (_⌣ₖ_ {n = 1} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 2 b)) (cup-loop 1 (gen 0 s)))
          (link 12 (_⌣ₖ_ {n = 1} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 13) (step1 s) ∙ loop-right 1 (gen 0 s) b) j i

        step3 : (s : S₊ 3) → red 14 (_⌣ₖ_ {n = 3} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 3 12 (gen 2 s) b
        step3 north = sym (mul-zero-left 3 12 b)
        step3 south = sym (mul-zero-left 3 12 b)
        step3 (merid s i) j = loop-filler (snd (right 3 b))
          (cong (red 14) (Kn→ΩKn+1 14 (_⌣ₖ_ {n = 2} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 3 b)) (cup-loop 2 (gen 1 s)))
          (link 13 (_⌣ₖ_ {n = 2} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 14) (step2 s) ∙ loop-right 2 (gen 1 s) b) j i

        step4 : (s : S₊ 4) → red 15 (_⌣ₖ_ {n = 4} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 4 12 (gen 3 s) b
        step4 north = sym (mul-zero-left 4 12 b)
        step4 south = sym (mul-zero-left 4 12 b)
        step4 (merid s i) j = loop-filler (snd (right 4 b))
          (cong (red 15) (Kn→ΩKn+1 15 (_⌣ₖ_ {n = 3} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 4 b)) (cup-loop 3 (gen 2 s)))
          (link 14 (_⌣ₖ_ {n = 3} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 15) (step3 s) ∙ loop-right 3 (gen 2 s) b) j i

        step5 : (s : S₊ 5) → red 16 (_⌣ₖ_ {n = 5} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 5 12 (gen 4 s) b
        step5 north = sym (mul-zero-left 5 12 b)
        step5 south = sym (mul-zero-left 5 12 b)
        step5 (merid s i) j = loop-filler (snd (right 5 b))
          (cong (red 16) (Kn→ΩKn+1 16 (_⌣ₖ_ {n = 4} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 5 b)) (cup-loop 4 (gen 3 s)))
          (link 15 (_⌣ₖ_ {n = 4} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 16) (step4 s) ∙ loop-right 4 (gen 3 s) b) j i

        step6 : (s : S₊ 6) → red 17 (_⌣ₖ_ {n = 6} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 6 12 (gen 5 s) b
        step6 north = sym (mul-zero-left 6 12 b)
        step6 south = sym (mul-zero-left 6 12 b)
        step6 (merid s i) j = loop-filler (snd (right 6 b))
          (cong (red 17) (Kn→ΩKn+1 17 (_⌣ₖ_ {n = 5} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 6 b)) (cup-loop 5 (gen 4 s)))
          (link 16 (_⌣ₖ_ {n = 5} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 17) (step5 s) ∙ loop-right 5 (gen 4 s) b) j i

        step7 : (s : S₊ 7) → red 18 (_⌣ₖ_ {n = 7} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 7 12 (gen 6 s) b
        step7 north = sym (mul-zero-left 7 12 b)
        step7 south = sym (mul-zero-left 7 12 b)
        step7 (merid s i) j = loop-filler (snd (right 7 b))
          (cong (red 18) (Kn→ΩKn+1 18 (_⌣ₖ_ {n = 6} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 7 b)) (cup-loop 6 (gen 5 s)))
          (link 17 (_⌣ₖ_ {n = 6} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 18) (step6 s) ∙ loop-right 6 (gen 5 s) b) j i

        step8 : (s : S₊ 8) → red 19 (_⌣ₖ_ {n = 8} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 8 12 (gen 7 s) b
        step8 north = sym (mul-zero-left 8 12 b)
        step8 south = sym (mul-zero-left 8 12 b)
        step8 (merid s i) j = loop-filler (snd (right 8 b))
          (cong (red 19) (Kn→ΩKn+1 19 (_⌣ₖ_ {n = 7} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 8 b)) (cup-loop 7 (gen 6 s)))
          (link 18 (_⌣ₖ_ {n = 7} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 19) (step7 s) ∙ loop-right 7 (gen 6 s) b) j i

        step9 : (s : S₊ 9) → red 20 (_⌣ₖ_ {n = 9} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 9 12 (gen 8 s) b
        step9 north = sym (mul-zero-left 9 12 b)
        step9 south = sym (mul-zero-left 9 12 b)
        step9 (merid s i) j = loop-filler (snd (right 9 b))
          (cong (red 20) (Kn→ΩKn+1 20 (_⌣ₖ_ {n = 8} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 9 b)) (cup-loop 8 (gen 7 s)))
          (link 19 (_⌣ₖ_ {n = 8} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 20) (step8 s) ∙ loop-right 8 (gen 7 s) b) j i

        step10 : (s : S₊ 10) → red 21 (_⌣ₖ_ {n = 10} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 10 12 (gen 9 s) b
        step10 north = sym (mul-zero-left 10 12 b)
        step10 south = sym (mul-zero-left 10 12 b)
        step10 (merid s i) j = loop-filler (snd (right 10 b))
          (cong (red 21) (Kn→ΩKn+1 21 (_⌣ₖ_ {n = 9} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 10 b)) (cup-loop 9 (gen 8 s)))
          (link 20 (_⌣ₖ_ {n = 9} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 21) (step9 s) ∙ loop-right 9 (gen 8 s) b) j i

        step11 : (s : S₊ 11) → red 22 (_⌣ₖ_ {n = 11} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 11 12 (gen 10 s) b
        step11 north = sym (mul-zero-left 11 12 b)
        step11 south = sym (mul-zero-left 11 12 b)
        step11 (merid s i) j = loop-filler (snd (right 11 b))
          (cong (red 22) (Kn→ΩKn+1 22 (_⌣ₖ_ {n = 10} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 11 b)) (cup-loop 10 (gen 9 s)))
          (link 21 (_⌣ₖ_ {n = 10} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 22) (step10 s) ∙ loop-right 10 (gen 9 s) b) j i

        step12 : (s : S₊ 12) → red 23 (_⌣ₖ_ {n = 12} {m = 12} Tr.∣ s ∣ₕ y) ≡ mul 12 12 (gen 11 s) b
        step12 north = sym (mul-zero-left 12 12 b)
        step12 south = sym (mul-zero-left 12 12 b)
        step12 (merid s i) j = loop-filler (snd (right 12 b))
          (cong (red 23) (Kn→ΩKn+1 23 (_⌣ₖ_ {n = 11} {m = 12} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 12 b)) (cup-loop 11 (gen 10 s)))
          (link 22 (_⌣ₖ_ {n = 11} {m = 12} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 23) (step11 s) ∙ loop-right 11 (gen 10 s) b) j i

-- No map S²³ → S¹² has Hopf invariant one.
open import Cubical.Data.Nat using (module PlusBis)
open TwelveCup using (L; H; module On)
open import TwelveParity using (NoOne; Even; even; onto)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import SuspensionComposition using (iterate)

l : L
l = red 11 , point 11
h : H
h = red 23 , point 23
module A = On l h

abstract
  test : A.Test
  test s t = CupSteps.At.step12 Tr.∣ t ∣ₕ s
    ∙ mul-source 12 12 (gen 11 s) (gen 11 t) ∙ degree-loop 24 (PlusBis.+'≡+ 12 12) _

  excludes : NoOne
  excludes = A.criterion (nonzero 23) test

  parity : Even
  parity = even excludes

  double : isSurjective (iterate 21 10 2)
  double = onto excludes
