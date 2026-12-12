{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ExcludeTwo where

open import Cubical.Foundations.Prelude

private
  module FourCupSteps where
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

    right : (n : ℕ) → EM ℤ/2 4 → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (n + 4)
    right n b = (λ x → mul n 4 x b) , mul-zero-left n 4 b

    private
      a : (n : ℕ) (x : EM ℤ/2 1) (y : EM ℤ/2 n) (b : EM ℤ/2 4) →
        mul 1 (n + 4) x (mul n 4 y b) ≡ mul (suc n) 4 (mul 1 n x y) b
      a n x y b = sym (degree-loop _ (+-assoc 1 n 4) _)
        ∙ fromPathP (mul-assoc 1 n 4 x y b)

    abstract
      loop-right : (n : ℕ) (y : EM ℤ/2 n) (b : EM ℤ/2 4) →
        cup-loop (n + 4) (mul n 4 y b) ≡ fst (Ω→ (right (suc n) b)) (cup-loop n y)
      loop-right n y b = cong circle-loop
        (→∙Homogeneous≡ (isHomogeneousEM (suc (n + 4)))
          (funExt λ s → a n (fst circle-generator s) y b))
        ∙ circle-loop-natural (right (suc n) b) (cup-circle n y)

    open import StemSeven.CupLoopProduct using (loop-filler)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (north; south; merid)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import HopfInvariantOne.Geometry.CircleCupEquivalence using (cup-circle)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
    open import HopfInvariantOne.SteenrodSource.CupArithmetic
    open import StemSeven.CupIteration

    module At (y : coHomK 4) where
      b = red 3 y
      abstract
        step1 : (s : S₊ 1) → red 4 (_⌣ₖ_ {n = 1} {m = 4} Tr.∣ s ∣ₕ y) ≡ mul 1 4 (gen 0 s) b
        step1 base = sym (mul-zero-left 1 4 b)
        step1 (loop i) j = loop-filler (snd (cup-circle 4 b)) (cong (red 4) (Kn→ΩKn+1 4 y))
          (cong (fst (cup-circle 4 b)) loop) (link 3 y) j i

        step2 : (s : S₊ 2) → red 5 (_⌣ₖ_ {n = 2} {m = 4} Tr.∣ s ∣ₕ y) ≡ mul 2 4 (gen 1 s) b
        step2 north = sym (mul-zero-left 2 4 b)
        step2 south = sym (mul-zero-left 2 4 b)
        step2 (merid s i) j = loop-filler (snd (right 2 b))
          (cong (red 5) (Kn→ΩKn+1 5 (_⌣ₖ_ {n = 1} {m = 4} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 2 b)) (cup-loop 1 (gen 0 s)))
          (link 4 (_⌣ₖ_ {n = 1} {m = 4} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 5) (step1 s) ∙ loop-right 1 (gen 0 s) b) j i

        step3 : (s : S₊ 3) → red 6 (_⌣ₖ_ {n = 3} {m = 4} Tr.∣ s ∣ₕ y) ≡ mul 3 4 (gen 2 s) b
        step3 north = sym (mul-zero-left 3 4 b)
        step3 south = sym (mul-zero-left 3 4 b)
        step3 (merid s i) j = loop-filler (snd (right 3 b))
          (cong (red 6) (Kn→ΩKn+1 6 (_⌣ₖ_ {n = 2} {m = 4} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 3 b)) (cup-loop 2 (gen 1 s)))
          (link 5 (_⌣ₖ_ {n = 2} {m = 4} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 6) (step2 s) ∙ loop-right 2 (gen 1 s) b) j i

        step4 : (s : S₊ 4) → red 7 (_⌣ₖ_ {n = 4} {m = 4} Tr.∣ s ∣ₕ y) ≡ mul 4 4 (gen 3 s) b
        step4 north = sym (mul-zero-left 4 4 b)
        step4 south = sym (mul-zero-left 4 4 b)
        step4 (merid s i) j = loop-filler (snd (right 4 b))
          (cong (red 7) (Kn→ΩKn+1 7 (_⌣ₖ_ {n = 3} {m = 4} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 4 b)) (cup-loop 3 (gen 2 s)))
          (link 6 (_⌣ₖ_ {n = 3} {m = 4} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 7) (step3 s) ∙ loop-right 3 (gen 2 s) b) j i

private
  module FourCup where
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
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    open import StemSeven.CupIteration

    open import HopfInvariantOne.SteenrodSource.CupArithmetic
    open import Cubical.Data.Nat using (module PlusBis)

    Compatible : (coHomK 4 → EM ℤ/2 4) → (coHomK 8 → EM ℤ/2 8) → Type₀
    Compatible l h = (x y : coHomK 4) → h (x ⌣ₖ y) ≡ Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = 4} {m = 4} (l x) (l y)

    private
      K = coHomK-ptd 4
      module One (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 10 (typ Y))
        (A : Pointed₀) (c : isConnected 5 (typ A))
        (f g : typ K → A →∙ Y) (p : (s : S₊ 4) (a : typ A) →
          fst (f Tr.∣ s ∣ₕ) a ≡ fst (g Tr.∣ s ∣ₕ) a) where

        small : isOfHLevel 6 (A →∙ Y)
        small = isConnected→∙ {A = A} {B = Y} 5 5 c level

        abstract
          agree : (u : typ K) → f u ≡ g u
          agree = Tr.elim (λ x → isOfHLevelPath 6 small (f x) (g x))
            λ s → →∙Homogeneous≡ hom (funExt (p s))

      module Both (Y : Pointed₀) (hom : isHomogeneous Y) (level : isOfHLevel 10 (typ Y))
        (f g : typ K → typ K → typ Y)
        (fl : (x : typ K) → f (pt K) x ≡ pt Y) (fr : (x : typ K) → f x (pt K) ≡ pt Y)
        (gl : (x : typ K) → g (pt K) x ≡ pt Y) (gr : (x : typ K) → g x (pt K) ≡ pt Y)
        (p : (s t : S₊ 4) → f Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ g Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ) where

        module L = One Y hom level (S₊∙ 4) (sphereConnected 4)
          (λ x → (λ t → f x Tr.∣ t ∣ₕ) , fr x) (λ x → (λ t → g x Tr.∣ t ∣ₕ) , gr x) p
        module R = One Y hom level K (isConnectedKn 3)
          (λ y → (λ x → f x y) , fl y) (λ y → (λ x → g x y) , gl y)
          (λ t x → cong (λ v → fst v t) (L.agree x))

        abstract
          extend : (x y : typ K) → f x y ≡ g x y
          extend x y = cong (λ v → fst v x) (R.agree y)

    L = coHomK-ptd 4 →∙ EM∙ ℤ/2 4
    H = coHomK-ptd 8 →∙ EM∙ ℤ/2 8

    module On (l : L) (h : H) where
      private
        Y = EM∙ ℤ/2 8
        a : typ K → typ K → typ Y
        a x y = fst h (x ⌣ₖ y)
        cup = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = 4} {m = 4}
        b : typ K → typ K → typ Y
        b x y = cup (fst l x) (fst l y)

      Test = (s t : S₊ 4) → a Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ b Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ

      abstract
        compare : Test → Compatible (fst l) (fst h)
        compare p = Both.extend Y (isHomogeneousEM 8) (hLevelEM ℤ/2 8) a b
          (λ x → snd h) (λ x → cong (fst h) (snd (⌣ₖ∙ 4 4 x)) ∙ snd h)
          (λ x → cong (λ z → cup z (fst l x)) (snd l) ∙ Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} 4 4 (fst l x))
          (λ x → cong (cup (fst l x)) (snd l) ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} 4 4 (fst l x))
          p

    module A = On (red 3 , point 3) (red 7 , point 7)
    abstract
      product : Compatible (red 3) (red 7)
      product = A.compare (λ s t → FourCupSteps.At.step4 Tr.∣ t ∣ₕ s
        ∙ mul-source 4 4 (gen 3 s) (gen 3 t) ∙ degree-loop 8 (PlusBis.+'≡+ 4 4) _)

private
  module FourObstruction where
    -- On a complex with H⁶(-; F₂)=0, a degree-four class in the
    -- image of Sq¹ has vanishing cup square by instability and Adem.
    import Cubical.Data.Nat
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Nat.Order using (≤-refl; <-asym)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
    open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
    open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
    open import HopfInvariantOne.Algebra.PrimaryAdem using (SquareAction)
    open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top; SqH)
    import HopfInvariantOne.SteenrodSource.TotalSquares as Sq
    import HopfInvariantOne.SteenrodSource.TotalAdem as Adem

    private
      module Universal (G : Cubical.Algebra.AbGroup.Base.AbGroup ℓ-zero) (q : SquareAction G) where
        open SquareAction q
        open AbGroupStr (snd G)
        open IsGroupHom
        abstract
          obstruction : (x : fst G) → fst (Sq 3) x ≡ 0g → fst (Sq 5) x ≡ 0g →
            fst (Sq 4) (fst (Sq 1) x) ≡ 0g
          obstruction x a b = sym
            (adem 2 3 tt x ∙ cong₂ _+_ refl (
              +IdR _ ∙ cong (fst (Sq 5)) (Sq-zero x) ∙ b) ∙ +IdR _)
            ∙ cong (fst (Sq 2)) a ∙ pres1 (snd (Sq 2))

    module On (C : Type₀) where
      private
        module T = Sq.Construction C using (total; ι; ι-injective; ι-zero; Sq; Sq-below; Sq-above)
        module A = Adem.Construction C using (action)
        module U = Universal T.total A.action

      abstract
        zero : ((x : coHom 6 ℤ/2 C) → x ≡ 0ₕ 6) →
          (a : coHom 3 ℤ/2 C) (u : coHom 4 ℤ/2 C) → SqH 3 1 (2 , refl) a ≡ u →
          _⌣_ {G'' = ℤ/2Ring} u u ≡ 0ₕ 8
        zero gap a u p = T.ι-injective 8
          (sym (T.Sq-below 4 4 ≤-refl u ∙ cong (T.ι 8) (SqH-top 4 ≤-refl u))
            ∙ cong (fst (T.Sq 4)) (sym (T.Sq-below 3 1 (2 , refl) a ∙ cong (T.ι 4) p))
            ∙ U.obstruction (T.ι 3 a)
              (T.Sq-below 3 3 ≤-refl a ∙ cong (T.ι 6) (gap _) ∙ T.ι-zero 6)
              (T.Sq-above 3 5 (<-asym (1 , refl)) a)
            ∙ sym (T.ι-zero 8))

private
  module DegreeTwoCup where
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; _·_)
    open import Cubical.Data.Nat using (ℕ; suc; snotz)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
    open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
    open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
    open import StemSeven.PairCollapse using (inc; collapse)
    open import StemSeven.EnhancedChain using (Enhanced)
    import StemSeven.SeventhFactor as Top
    import StemSeven.SeventhBoundary as Bound
    import StemSeven.ConeFactor as F
    import StemSeven.NineRunLift as Cell
    import StemSeven.ConeBoundary as D
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    import Cubical.Cohomology.EilenbergMacLane.Base as M
    import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
    open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
    open import StemSeven.CupIteration using (red)
    open FourCup using (product)

    import StemSeven.RimRunCoefficients as Low

    module On (e : Enhanced) (y : S₊ 7 → Cell.On.X₇ e) where
      C = P.cofib y
      private
        cup : (a b : M.coHom 4 ℤ/2 C) → M.coHom 8 ℤ/2 C
        cup = Cup._⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4}

        modzero : (a : M.coHom 4 ℤ/2 C) → cup a a ≡ M.0ₕ 8
        modzero a = T.rec (ST.squash₂ _ _) (λ { (x , p) →
            FourObstruction.On.zero C (Low.On.gap e y) x a p }) (Low.On.square e y a)

      abstract
        vanish : (z : coHom 4 C) → ST.map (red 7 ∘_) (z ⌣ z) ≡ M.0ₕ 8
        vanish = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (funExt λ x → product (f x) (f x)) ∙ modzero ST.∣ red 3 ∘ f ∣₂

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; _·_)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.SeventhFactor as Top
import StemSeven.SeventhBoundary as Bound
import StemSeven.ConeFactor as F
import StemSeven.NineRunLift as Cell
import StemSeven.ConeBoundary as D
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
import StemSeven.DegreeTwoKernel as K
import StemSeven.DegreeTwoCell as Two
import StemSeven.DegreeTwoReflect as Reduce

import StemSeven.FourthCupNonzero as Old

private
  abstract
    reflect : {A B : Type₀} (i : A → B) → isConnectedFun 8 i →
      (x z : coHom 4 B) → coHomFun 4 i x ≡ coHomFun 4 i z → x ≡ z
    reflect i c = ST.elim2 (λ x z → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f g p →
      Iso.inv ST.PathIdTrunc₀Iso (T.map (λ q →
        funExt (Iso.inv (elim.isIsoPrecompose i 5
          (λ b → (f b ≡ g b) , Tr.isOfHLevelTrunc 6 _ _) (isConnectedFunSubtr 5 3 i c))
          (funExt⁻ q))) (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘ i} {b = g ∘ i}) p))

    extend : {A B : Type₀} (i : A → B) → isConnectedFun 8 i →
      (x : coHom 4 A) → Σ[ z ∈ coHom 4 B ] coHomFun 4 i z ≡ x
    extend {A} {B} i c x = Iso.inv k x , Iso.sec k x
      where
      k : Iso (coHom 4 B) (coHom 4 A)
      k = ST.setTruncIso (elim.isIsoPrecompose i 6 (λ _ → coHomK 4 , Tr.isOfHLevelTrunc 6)
        (isConnectedFunSubtr 6 2 i c))

    cup : {A B : Type₀} (f : A → B) (z : coHom 4 B) →
      coHomFun 8 f (z ⌣ z) ≡ (coHomFun 4 f z ⌣ coHomFun 4 f z)
    cup f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    connected : {A : Type₀} (u : S₊ 7 → A) → isConnectedFun 8 (inc u)
    connected u = inrConnected 8 (λ _ → tt) u (isConnected→isConnectedFun 8 (sphereConnected 7))

  module At (e : Enhanced) (y : S₊ 7 → Cell.On.X₇ e) (d : Two.Twice (collapse ∘ y)) where
    open Cell.On e using (X₇; X₈)
    open K.On e y d using (Y; w; old; detect)
    open Enhanced e using (a₇)
    open Old.On e using (u; twice; square)
    i : X₇ → Y
    i = inc w ∘ inc y
    h = inc a₇
    c : isConnectedFun 8 i
    c = isConnectedComp (inc w) (inc y) 8 (connected w) (connected y)
    G = coHomGr 4 Y
    t = extend i c (coHomFun 4 h u)
    z : coHom 4 Y
    z = fst t

    abstract
      low : coHomFun 4 old z ≡ u
      low = reflect h (connected a₇) _ _
        (sym (compose z) ∙ snd t)
        where
        compose : (v : coHom 4 Y) → coHomFun 4 i v ≡ coHomFun 4 h (coHomFun 4 old v)
        compose = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

      two : pos 2 ℤ[ G ]· z ≡ 0ₕ 4
      two = reflect i c _ _ (homPresℤ· (coHomMorph 4 i) z (pos 2)
        ∙ cong (pos 2 ℤ[ coHomGr 4 X₇ ]·_) (snd t)
        ∙ sym (homPresℤ· (coHomMorph 4 h) u (pos 2))
        ∙ cong (coHomFun 4 h) twice)

      zero : z ⌣ z ≡ 0ₕ 8
      zero = detect (z ⌣ z)
        (sym (homPresℤ· square-map z (pos 2)) ∙ cong (fst square-map) two
          ∙ IsGroupHom.pres1 (snd square-map))
        (cup (inc w) z ∙ Reduce.On.reflect e y d _ (DegreeTwoCup.On.vanish e y (coHomFun 4 (inc w) z)))
        where
        square-map : GroupHom G (coHomGr 8 Y)
        square-map = (_⌣ z) , makeIsGroupHom (λ a b → rightDistr-⌣ 4 4 a b z)

      impossible : ⊥
      impossible = square (cong (λ x → x ⌣ x) (sym low) ∙ sym (cup old z)
        ∙ cong (coHomFun 8 old) zero)

abstract
  exclude : (e : Enhanced) (y : S₊ 7 → Cell.On.X₇ e) → ¬ Two.Twice (collapse ∘ y)
  exclude e y d = At.impossible e y d
