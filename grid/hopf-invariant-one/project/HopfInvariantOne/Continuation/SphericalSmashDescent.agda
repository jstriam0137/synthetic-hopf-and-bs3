{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSmashDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Continuation.LeftSphereCupRead as Cup

module At {C Q T : Pointed₀} (ε : C →∙ Q) (y : T →∙ Q) (p q : ℕ) where
  private
    S = S₊∙ p
    d = p + q
    H J′ : Pointed₀ → Type₀
    H K = coHomRed q ℤ/2 K
    J′ K = coHomRed d ℤ/2 (S ⋀∙ K)
    pull : {A B : Pointed₀} → (A →∙ B) → H B → H A
    pull = coHomFun∙ q
    smash : {A B : Pointed₀} → (A →∙ B) → J′ B → J′ A
    smash f = coHomFun∙ d (idfun∙ S ⋀→∙ f)
    read = Cup.At.read Q p q
  abstract
    descent : ((u v : H Q) → pull ε u ≡ pull ε v → pull y u ≡ pull y v) →
      (u v : J′ Q) → smash ε u ≡ smash ε v → smash y u ≡ smash y v
    descent equal u v h = Cup.At.expansion T p q (smash y u) ∙ cong (Cup.At.cup T p q)
      (Cup.Pullback.natural y p q u ∙ equal (read u) (read v) same ∙ sym (Cup.Pullback.natural y p q v))
      ∙ sym (Cup.At.expansion T p q (smash y v))
      where
      same : pull ε (read u) ≡ pull ε (read v)
      same = sym (Cup.Pullback.natural ε p q u) ∙ cong (Cup.At.read C p q) h ∙ Cup.Pullback.natural ε p q v
