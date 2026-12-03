{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ThreeStageSphereProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep

read : {ℓ : Level} {X Y Z W : Pointed ℓ} (n : ℕ)
  (f : Y →∙ X) (g : Z →∙ Y) (h : W →∙ Z) (z : S₊∙ (2 + n) →∙ W)
  → πAbMap n f .fst (πAbMap n g .fst (πAbMap n h .fst (Rep.At.cl n z)))
    ≡ Rep.At.cl n (((f ∘∙ g) ∘∙ h) ∘∙ z)
read n f g h z = cong (πAbMap n f .fst) (cong (πAbMap n g .fst) (Rep.At.natural n h z) ∙ Rep.At.natural n g (h ∘∙ z))
  ∙ Rep.At.natural n f (g ∘∙ (h ∘∙ z))
  ∙ cong (Rep.At.cl n) (sym (∘∙-assoc f g (h ∘∙ z)) ∙ sym (∘∙-assoc (f ∘∙ g) h z))

open import HopfInvariantOne.Geometry.HomotopyLES using (module FiberLES)
forward-read : {ℓ : Level} {X Y Z W : Pointed ℓ} (n : ℕ)
  (f : Y →∙ X) (g : Z →∙ Y) (h : W →∙ Z) (z : S₊∙ (2 + n) →∙ W)
  → FiberLES.forward f n .fst (FiberLES.forward g n .fst (FiberLES.forward h n .fst (Rep.At.cl n z)))
    ≡ Rep.At.cl n (((f ∘∙ g) ∘∙ h) ∘∙ z)
forward-read n f g h z = read n f g h z
