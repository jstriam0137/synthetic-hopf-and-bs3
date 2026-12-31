{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShortSections where

-- Evaluation on a highly connected base. If the fibre at one
-- point is homogeneous, a bound on the space of sections gives
-- the same bound on the fibre. Only a coarse truncation of the
-- original family is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Equiv using (isEquiv; compEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as T
import SectionDescent as D

module Over {B : Type₀} (c : isConnected 4 B) where
  private
    c₃ = isConnectedSubtr 3 1 c

    loops : (n : ℕ) (X : B → Pointed₀) → ((x : B) → isOfHLevel (suc n) (typ (X x))) →
      isContr ((x : B) → typ (X x)) → (x : B) → isContr (typ (Ω (X x)))
    loops zero X h a x = isProp→isContrPath (h x) _ _
    loops (suc n) X h a = D.all-fibres c₃ _ sets all
      where
      b : (x : B) → typ (X x)
      b x = pt (X x)
      all : isContr ((x : B) → typ (Ω (X x)))
      all = isOfHLevelRetractFromIso 0 (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl))
        (isContr→isContrPath a b b)
      sets : (x : B) → isSet (typ (Ω (X x)))
      sets x = D.homogeneous-set (Ω (X x)) (isHomogeneousPath _ _)
        (loops n (λ z → Ω (X z)) (λ z → h z _ _) all x)

  module At (b : B) (X : B → Type₀) (s : (x : B) → X x) where
    private
      F : B → Pointed₀
      F x = X x , s x
      G : B → Pointed₀
      G x = Ω (Ω (F x))
      P = (x : B) → X x

    abstract
      height : isHomogeneous (F b) → (n : ℕ) → ((x : B) → isOfHLevel (3 + n) (X x))
        → isGroupoid P → (x : B) → isGroupoid (X x)
      height h n u t x = T.rec (isProp→isOfHLevelSuc 2 (isPropIsOfHLevel 3))
        (λ p → subst (λ y → isGroupoid (X y)) p first)
        (fst (isConnectedPath 3 c b x))
        where
        all : isContr ((x : B) → typ (G x))
        all = isOfHLevelRetractFromIso 0
          (iso (λ w i j y → w y i j) (λ p y i j → p i j y) (λ _ → refl) (λ _ → refl))
          (inhProp→isContr refl (t s s refl refl))
        sets : (x : B) → isSet (typ (G x))
        sets y = D.homogeneous-set (G y) (isHomogeneousPath _ _)
          (loops n G (λ z → u z _ _ _ _) all y)
        centre : isContr (typ (G b))
        centre = D.all-fibres c₃ _ sets all b
        first : isGroupoid (X b)
        first = isOfHLevelΩ→isOfHLevel 1 λ y →
          subst (λ Y → isSet (typ (Ω Y))) (h y)
            (D.homogeneous-set (Ω (F b)) (isHomogeneousPath _ _) centre)

      evaluate : isHomogeneous (F b) → (n : ℕ) → ((x : B) → isOfHLevel (3 + n) (X x))
        → isGroupoid P → isEquiv (λ (t : P) → t b)
      evaluate h n u t = snd (compEquiv (_ , elim.isEquivPrecompose (λ _ → b) 3
        (λ x → X x , height h n u t x) (isConnectedPoint 3 c b))
        (_ , isoToIsEquiv (iso (λ v → v tt) (λ a _ → a) (λ _ → refl) (λ _ → refl))))
