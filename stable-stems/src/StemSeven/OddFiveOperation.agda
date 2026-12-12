{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddFiveOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure

private
  module CrossEight where
    -- The cross effect of an operation from degree 8 to degree 16
    -- is bilinear. Its odd part is additive. This specializes the
    -- argument of CrossEffect and CrossCorrection to Hopf dimensions.
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; assoc; symDistr)
    open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)

    module Eight (T : Pointed₀) (conn : isConnected 17 (typ (Ω T))) (level : isOfHLevel 18 (typ (Ω T))) where
      private
        X = coHomK 8
        K = coHomK-ptd 8
        o = 0ₖ 8
        L = typ (Ω T)
        map-set : isSet (Ω T →∙ Ω T)
        map-set = isConnected→∙ {A = Ω T} {B = Ω T} 17 1 conn level

        mul : L → (Ω T →∙ Ω T)
        mul p = (λ q → p ∙ q ∙ sym p) ,
          cong (p ∙_) (sym (lUnit (sym p))) ∙ Cubical.Foundations.GroupoidLaws.rCancel p

        small : isOfHLevel 10 (K →∙ Ω T)
        small = isConnected→∙ {A = K} {B = Ω T} 9 9 (isConnectedKn 7) level

        tiny : isSet (K →∙ (K →∙ Ω T ∙))
        tiny = isConnected→∙ {A = K} {B = (K →∙ Ω T ∙)} 9 1 (isConnectedKn 7) small

      abstract
        commute : (p q : L) → p ∙ q ≡ q ∙ p
        commute p q = sym (Cubical.Foundations.Path.compPathr-cancel p (p ∙ q))
          ∙ cong (_∙ p) (sym (Cubical.Foundations.GroupoidLaws.assoc p q (sym p))
            ∙ cong (λ h → fst h q) eq ∙ sym (lUnit (q ∙ refl)) ∙ sym (rUnit q))
          where
          eq : mul p ≡ mul refl
          eq = Tr.rec (map-set _ _) (cong mul)
            (fst (isConnectedSubtr 1 15 (isConnectedPath 16 conn p refl)))

      module Vanish (h : X → X → X → L)
        (first : (y z : X) → h o y z ≡ refl)
        (second : (x z : X) → h x o z ≡ refl)
        (third : (x y : X) → h x y o ≡ refl) where
        private
          A : X → K →∙ (K →∙ Ω T ∙)
          A x = (λ y → h x y , third x y) ,
            →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (second x))

        abstract
          zero : (x y z : X) → h x y z ≡ refl
          zero x y z = cong (λ a → fst (fst a y) z) eq ∙ first y z
            where
            eq : A x ≡ A o
            eq = Tr.rec (tiny _ _) (cong A)
              (fst (isConnectedSubtr 1 7 (isConnectedPath 8 (isConnectedKn 7) x o)))

    module On (T : Pointed₀) (conn : isConnected 17 (typ (Ω T))) (level : isOfHLevel 18 (typ (Ω T)))
      (u : coHomK-ptd 8 →∙ Ω T) where
      private
        X = coHomK 8
        o = 0ₖ 8
        L = typ (Ω T)

        f = fst u
        n = -ₖ_ {n = 8}
        module A = Eight T conn level

        d : X → X → L
        d x y = sym (f x ∙ f y) ∙ f (x +ₖ y)
        h : X → X → X → L
        h x y z = sym (d x y ∙ d x z) ∙ d x (y +ₖ z)

        right : (x : X) → d x o ≡ refl
        right x = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (f x ∙_) (snd u) ∙ sym (rUnit _)) (cong f (rUnitₖ 8 x)) ∙ lCancel _
        swap : (x y : X) → d x y ≡ d y x
        swap x y = cong₂ (λ (p q : L) → sym p ∙ q) (A.commute (f x) (f y)) (cong f (commₖ 8 x y))
        left : (x : X) → d o x ≡ refl
        left x = swap o x ∙ right x

        first : (y z : X) → h o y z ≡ refl
        first y z = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong₂ _∙_ (left y) (left z) ∙ sym (rUnit refl)) (left (y +ₖ z)) ∙ lCancel _
        second : (x z : X) → h x o z ≡ refl
        second x z = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (_∙ d x z) (right x) ∙ sym (lUnit _)) (cong (d x) (lUnitₖ 8 z)) ∙ lCancel _
        third : (x y : X) → h x y o ≡ refl
        third x y = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (d x y ∙_) (right x) ∙ sym (rUnit _)) (cong (d x) (rUnitₖ 8 y)) ∙ lCancel _

        module V = A.Vanish h first second third

        abstract
          bilinear : (x y z : X) → d x y ∙ d x z ≡ d x (y +ₖ z)
          bilinear x y z = rUnit _ ∙ cong ((d x y ∙ d x z) ∙_) (sym (V.zero x y z))
            ∙ compPathl-cancel _ _

          negative : (x y : X) → d x (n y) ≡ sym (d x y)
          negative x y = sym (compPathl-cancel (sym (d x y)) (d x (n y)))
            ∙ cong (sym (d x y) ∙_) (bilinear x y (n y) ∙ cong (d x) (rCancelₖ 8 y) ∙ right x)
            ∙ sym (rUnit _)

          simultaneous : (x y : X) → d (n x) (n y) ≡ d x y
          simultaneous x y = negative (n x) y ∙ cong sym (swap (n x) y ∙ negative y x) ∙ swap y x

          arithmetic : (a b c e t : L) → ((a ∙ b) ∙ t) ∙ sym ((c ∙ e) ∙ t) ≡ (a ∙ sym c) ∙ (b ∙ sym e)
          arithmetic a b c e t = cong (((a ∙ b) ∙ t) ∙_) (symDistr (c ∙ e) t)
            ∙ assoc _ _ _ ∙ cong (_∙ sym (c ∙ e)) (compPathr-cancel (sym t) (a ∙ b))
            ∙ cong ((a ∙ b) ∙_) (symDistr c e)
            ∙ assoc (a ∙ b) (sym e) (sym c)
            ∙ cong (_∙ sym c) (sym (assoc a b (sym e)))
            ∙ sym (assoc a (b ∙ sym e) (sym c))
            ∙ cong (a ∙_) (A.commute (b ∙ sym e) (sym c))
            ∙ assoc a (sym c) (b ∙ sym e)

      odd : coHomK-ptd 8 →∙ Ω T
      odd = (λ x → f x ∙ sym (f (n x))) , rCancel (f o)

      abstract
        additive : (x y : X) → fst odd (x +ₖ y) ≡ fst odd x ∙ fst odd y
        additive x y = cong₂ (λ p q → p ∙ sym q)
          (sym (compPathl-cancel (f x ∙ f y) (f (x +ₖ y))))
          (cong f (-distrₖ 8 x y)
            ∙ sym (compPathl-cancel (f (n x) ∙ f (n y)) (f (n x +ₖ n y)))
            ∙ cong ((f (n x) ∙ f (n y)) ∙_) (simultaneous x y))
          ∙ arithmetic (f x) (f y) (f (n x)) (f (n y)) (d x y)

-- Evaluate an arbitrary operation on an integral class and its
-- negative. The difference comes from a delooping automatically.
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.FiveReduction using (T; connected; truncated)
open import StemSeven.HopfLoopPower using (Coefficients; module Action)

Target = typ (Ω T)
Operation = coHomK 8 → Target

module On (A : Type₀) where
  B = Coefficients T A
  module H = GroupStr (snd B)

  apply : Operation → coHom 8 A → fst B
  apply q = ST.map (λ f → funExt (λ x → q (f x)))

  module Based (q : coHomK-ptd 8 →∙ Ω T) where
    open CrossEight.On T (isConnectedPath 17 connected _ _) (isOfHLevelPath' 18 truncated _ _) q
      public using (odd; additive)
    lift-op = fst (Action.operation 8 T (fst odd) additive A)
    abstract
      compare : (x : coHom 8 A) →
        lift-op x ≡ H._·_ (apply (fst q) x) (H.inv (apply (fst q) (-ₕ x)))
      compare = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (λ j i a → congFunct (λ g → g a)
          (funExt (λ z → fst q (f z))) (sym (funExt (λ z → fst q (-ₖ f z)))) (~ j) i)

      detect : (x : coHom 8 A) → lift-op x ≡ H.1g →
        apply (fst q) x ≡ apply (fst q) (-ₕ x)
      detect x p = sym (H.·IdR y) ∙ cong (H._·_ y) (sym (H.·InvL z))
        ∙ H.·Assoc y (H.inv z) z ∙ cong (H._· z) (sym (compare x) ∙ p) ∙ H.·IdL z
        where
        y : fst B
        y = apply (fst q) x
        z : fst B
        z = apply (fst q) (-ₕ x)
