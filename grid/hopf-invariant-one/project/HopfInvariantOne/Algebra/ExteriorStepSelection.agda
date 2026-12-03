{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorStepSelection where

-- Applying one actual primitive coefficient functional to the genuine
-- repeated-generator differential selects precisely the decrement of
-- that coordinate. Every differential coefficient also lies in the
-- actual augmentation ideal. Both statements concern the existing
-- Step list, with its internally proved degree decrease.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ᴺ_)
open import Cubical.Data.Nat.Properties using (+-suc)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Primitive

private
  module BS = CommRingStr (BoolCR .snd)
  module BT = RingTheory (CommRing→Ring BoolCR)

data All {A : Type₀} (P : A → Type₀) : List A → Type₀ where
  nil : All P []
  cons : ∀ {a as} → P a → All P as → All P (a ∷ as)

map-all : ∀ {A B : Type₀} {P : A → Type₀} {Q : B → Type₀} (f : A → B)
  → ((a : A) → P a → Q (f a)) → {as : List A} → All P as → All Q (map f as)
map-all f sends nil = nil
map-all f sends (cons pa rest) = cons (sends _ pa) (map-all f sends rest)

liftStep : (n k : ℕ) {a : E.Index n} → D.Step n a → D.Step (suc n) (k , a)
liftStep n k s .D.Step.destination = k , s .D.Step.destination
liftStep n k s .D.Step.coefficient = s .D.Step.coefficient , CommRingStr.0r (E.Ring n .snd)
liftStep n k s .D.Step.lowers = sym (+-suc k (E.degree n (s .D.Step.destination)))
  ∙ cong (k +ᴺ_) (s .D.Step.lowers)

firstStep : (n k : ℕ) (a : E.Index n) → D.Step (suc n) (suc k , a)
firstStep n k a .D.Step.destination = k , a
firstStep n k a .D.Step.coefficient = CommRingStr.0r (E.Ring n .snd) , CommRingStr.1r (E.Ring n .snd)
firstStep n k a .D.Step.lowers = refl

mapMaybe : ∀ {A B : Type₀} → (A → B) → Maybe A → Maybe B
mapMaybe f nothing = nothing
mapMaybe f (just x) = just (f x)

decrement : (n : ℕ) (i : Fin.Fin n) (a : E.Index n) → Maybe (D.Step n a)
decrement zero () a
decrement (suc n) Fin.zero (zero , a) = nothing
decrement (suc n) Fin.zero (suc k , a) = just (firstStep n k a)
decrement (suc n) (Fin.suc i) (k , a) = mapMaybe (liftStep n k) (decrement n i a)

evaluate : {n : ℕ} {a : E.Index n} → (E.Index n → Bool) → Maybe (D.Step n a) → Bool
evaluate f nothing = false
evaluate f (just s) = f (s .D.Step.destination)

stepSum : (n : ℕ) (i : Fin.Fin n) (f : E.Index n → Bool) {a : E.Index n} → List (D.Step n a) → Bool
stepSum n i f [] = false
stepSum n i f (s ∷ ss) = BS._+_
  (BS._·_ (Primitive.linear n i .fst (s .D.Step.coefficient)) (f (s .D.Step.destination)))
  (stepSum n i f ss)

private
  sum-lift-zero : (n k : ℕ) (f : E.Index (suc n) → Bool) {a : E.Index n} (ss : List (D.Step n a))
    → stepSum (suc n) Fin.zero f (map (liftStep n k) ss) ≡ false
  sum-lift-zero n k f [] = refl
  sum-lift-zero n k f (s ∷ ss) = cong₂ BS._+_
    (cong (λ b → BS._·_ b (f (k , s .D.Step.destination)))
      (IsCommRingHom.pres0 (Augmentation.ring-augmentation n .snd))
      ∙ BT.0LeftAnnihilates (f (k , s .D.Step.destination)))
    (sum-lift-zero n k f ss)

  sum-lift-suc : (n k : ℕ) (i : Fin.Fin n) (f : E.Index (suc n) → Bool)
    {a : E.Index n} (ss : List (D.Step n a))
    → stepSum (suc n) (Fin.suc i) f (map (liftStep n k) ss)
      ≡ stepSum n i (λ v → f (k , v)) ss
  sum-lift-suc n k i f [] = refl
  sum-lift-suc n k i f (s ∷ ss) = cong
    (BS._+_ (BS._·_ (Primitive.linear n i .fst (s .D.Step.coefficient)) (f (k , s .D.Step.destination))))
    (sum-lift-suc n k i f ss)

  evaluate-lift : (n k : ℕ) (f : E.Index (suc n) → Bool) {a : E.Index n} (m : Maybe (D.Step n a))
    → evaluate f (mapMaybe (liftStep n k) m) ≡ evaluate (λ v → f (k , v)) m
  evaluate-lift n k f nothing = refl
  evaluate-lift n k f (just s) = refl

step-selection : (n : ℕ) (i : Fin.Fin n) (a : E.Index n) (f : E.Index n → Bool)
  → stepSum n i f (D.steps n a) ≡ evaluate f (decrement n i a)
step-selection zero () a f
step-selection (suc n) Fin.zero (zero , a) f = sum-lift-zero n zero f (D.steps n a)
step-selection (suc n) Fin.zero (suc k , a) f = cong₂ BS._+_
  (cong (λ b → BS._·_ b (f (k , a))) (IsCommRingHom.pres1 (Augmentation.ring-augmentation n .snd))
    ∙ BS.·IdL (f (k , a))) (sum-lift-zero n (suc k) f (D.steps n a)) ∙ BS.+IdR (f (k , a))
step-selection (suc n) (Fin.suc i) (zero , a) f = sum-lift-suc n zero i f (D.steps n a)
  ∙ step-selection n i a (λ v → f (zero , v)) ∙ sym (evaluate-lift n zero f (decrement n i a))
step-selection (suc n) (Fin.suc i) (suc k , a) f = cong₂ BS._+_
  (cong (λ b → BS._·_ b (f (k , a))) (IsGroupHom.pres1 (Primitive.linear n i .snd))
    ∙ BT.0LeftAnnihilates (f (k , a)))
  (sum-lift-suc n (suc k) i f (D.steps n a)
    ∙ step-selection n i a (λ v → f (suc k , v))
    ∙ sym (evaluate-lift n (suc k) f (decrement n i a)))
  ∙ BS.+IdL (evaluate f (decrement (suc n) (Fin.suc i) (suc k , a)))

Augmented : {n : ℕ} {a : E.Index n} → D.Step n a → Type₀
Augmented {n} s = Primitive.augmentation n .fst (s .D.Step.coefficient) ≡ false

steps-augmented : (n : ℕ) (a : E.Index n) → All Augmented (D.steps n a)
steps-augmented zero a = nil
steps-augmented (suc n) (zero , a) = map-all (liftStep n zero) (λ s p → p) (steps-augmented n a)
steps-augmented (suc n) (suc k , a) = cons
  (IsCommRingHom.pres0 (Augmentation.ring-augmentation n .snd))
  (map-all (liftStep n (suc k)) (λ s p → p) (steps-augmented n a))
