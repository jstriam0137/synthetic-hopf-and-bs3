{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddWhiteheadReflection where

-- The unpointed symmetry behind SquareOrder.OddSquare, factored
-- out so that we may also retain its component as a based path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
open import Cubical.HITs.Join using (join; inl; inr; push; join→; join-commFun)
open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre)
open import Cubical.Homotopy.Group.Base using (π'Gr)
import StableStems.JoinSwap as Swap

-- For odd n ≥ 3 the Whitehead square of the identity on Sⁿ is killed by 2.
-- The parity hypothesis records the sign of the swap on Sᵈ * Sᵈ, d = n − 1.
module On (u k : ℕ) (parity : suc (suc u) · suc (suc u) ≡ k + k) where
  d = suc (suc u)
  n = suc d
  G = π'Gr (d + d) (S₊∙ n)

  square : S₊∙ (suc (d + d)) →∙ S₊∙ n
  square = [_∣_] {n = d} {m = d} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))

  private
    module Orientation = Swap.Orientation.Even u k parity
    SelfJoin = join (S₊ d) (S₊ d)
    reflect-both : SelfJoin → SelfJoin
    reflect-both = join→ invSphere invSphere
    chart = join→Sphere d d
    back = sphere→Join d d
    w = fst ([_∣_]-pre {n = d} {m = d} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n)))

    -- Inverting both factors preserves the label of each suspension loop.
    abstract
      label : (a b : S₊ d) → invSphere a ⌣S invSphere b ≡ a ⌣S b
      label a b = ⌣Sinvₗ a (invSphere b) ∙ cong invSphere (⌣Sinvᵣ a b)
        ∙ invSphere² (d + d) (a ⌣S b)

      unchanged : (z : SelfJoin) → chart (reflect-both z) ≡ chart z
      unchanged (inl a) = refl
      unchanged (inr b) = refl
      unchanged (push a b i) j = cong σS (label a b) j i

      cancel : (z : SelfJoin) → z ≡ reflect-both z
      cancel z = sym (Iso.ret (IsoSphereJoin d d) z)
        ∙ cong back (sym (unchanged z)) ∙ Iso.ret (IsoSphereJoin d d) (reflect-both z)

    -- The swap reverses the joining path. Inverting its two labels
    -- compensates for this reversal in the Whitehead attaching map.
    loop : (a : S₊ d) → ptSn n ≡ ptSn n
    loop a = σS a ∙ refl

    abstract
      reverse : (a : S₊ d) → sym (loop (invSphere a)) ≡ loop a
      reverse a = cong sym (sym (rUnit _) ∙ σ-invSphere (suc u) a) ∙ rUnit _

      invariant : (z : SelfJoin) → w (reflect-both (join-commFun z)) ≡ w z
      invariant (inl a) = refl
      invariant (inr b) = refl
      invariant (push a b i) j =
        (symDistr (loop (invSphere a)) (loop (invSphere b))
          ∙ cong₂ _∙_ (reverse b) (reverse a)) j i

  abstract
    fixed : fst square ∘ invSphere' ≡ fst square
    fixed = funExt λ x → cong w (Orientation.inverse-swap x ∙ cancel (join-commFun (back x)))
      ∙ invariant (back x)
