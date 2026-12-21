{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadNull where

-- An explicit nullhomotopy after evaluating the adjoint of the odd
-- Whitehead square in a loop space. The only parameter is a filling
-- of the restriction to a single translated sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; isEvenT)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; invSphere)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
import SpherePairDetection
import LoopProductComparison
import WhiteheadDifference

module At (k : ℕ) (even : isEvenT (suc k · suc k)) where
  open WhiteheadDifference.At k
  m = n + n
  module In (Z : Pointed₀) (level : isOfHLevel (n + m) (typ (Ω Z)))
     (q : Ω Y →∙ Ω Z) where
    u : L → typ (Ω Z)
    u = fst q
    Boundary = (x : S₊ n) → u (c ∙ σ x) ≡ u c
    private
      pair : S₊ m → L → typ (Ω Z)
      pair s v = u (fst w s ∙ v)
      module P = LoopProductComparison.On (S₊∙ m) (Ω Y) (n + m)
        (isConnected⋁↪ {n = k + n} {m = k}
          (sphereConnected m) (isConnectedPath (suc n) (sphereConnected (suc n)) _ _))
        (pt Z) level pair

      abstract
        compare : (s : S₊ m) (v : L) → pair s v ≡ u v → u (fst w s) ≡ refl
        compare s v e = cong u (rUnit _)
          ∙ P.compare s v (e ∙ cong u (lUnit v ∙ cong (_∙ v) (sym (snd w))))
          ∙ cong u (sym (rUnit _) ∙ snd w) ∙ snd q

    module Along (axes : Boundary) where
      private
        start : σ b ≡ refl
        start = snd (toSuspPointed X)
        l : (x : S₊ n) → u c ≡ u (word x b)
        l x = sym (axes x) ∙ cong (λ z → u (c ∙ z)) (rUnit _ ∙ cong (σ x ∙_) (sym start))
        r : (y : S₊ n) → u c ≡ u (word b y)
        r y = sym (axes y) ∙ cong (λ z → u (c ∙ z)) (lUnit _ ∙ cong (_∙ σ y) (sym start))
        module Order = SpherePairDetection.Swap.Axes n even (λ x y → u (word x y)) (u c) l r

        zero : (x y : S₊ n) → u (fst w (x ⌣S y)) ≡ refl
        zero x y = compare (x ⌣S y) (word y (invSphere x))
          (cong u (difference x y) ∙ Order.swap (invSphere x) y)

      opaque
        null : (s : S₊ m) → u (fst w s) ≡ refl
        null = SpherePairDetection.Detect.On.read k (pt Z) (λ s → u (fst w s)) zero
