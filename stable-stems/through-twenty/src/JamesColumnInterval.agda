{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesColumnInterval where

-- In the comparison ΩΣSᵈ → ΩS²ᵈ⁺¹ the two summands in degree n
-- have cohomological degrees n and n − d. Both vanish strictly
-- between consecutive multiples of d. This gives all the intervening
-- columns at once, independently of the James map and coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; injSuc; _·_; _+_; +-suc; +-assoc; +-comm)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Foundations.Pointed using (_→∙_)
import SuspensionRestriction as R
import OddJames as O
import SuspensionColumns as Columns

module At (r : ℕ) (V : Type₀) (c : isConnected 3 V) where
  d = 2 + r
  e = 2 · d
  open R.On (S₊∙ d) V c using (U)
  module Q = Columns.For (S₊∙ d) V c using (module On)
  private
    Gap : ℕ → Type₀
    Gap u = Σ[ k ∈ ℕ ] Σ[ a ∈ ℕ ] Σ[ b ∈ ℕ ]
      (b + (3 + a) ≡ suc e) × (k · e + suc a ≡ u)

    abstract
      gap : (j n b : ℕ) → b + n ≡ r → Gap (j · d + suc n)
      gap zero n b p = 0 , n , d + b , (solveℕ! ∙ cong ((3 + d) +_) p ∙ solveℕ!) , refl
      gap (suc zero) n b p = 0 , d + n , b , (solveℕ! ∙ cong ((3 + d) +_) p ∙ solveℕ!) , solveℕ!
      gap (suc (suc j)) n b p =
        let k , a , z , h , q = gap j n b p
        in suc k , a , z , h , (sym (+-assoc e (k · e) (suc a)) ∙ cong (e +_) q ∙ solveℕ!)

  module On (h : U → V) (A : AbGroup ℓ-zero) where
    module C = Q.On h A
    H : Type₀ → ℕ → Type₀
    H X n = S.∥ (X → EM A n) ∥₂
    Away : Type₀ → ℕ → Type₀
    Away X l = (k a b : ℕ) → b + (3 + a) ≡ suc l → isContr (H X (k · l + suc a))

    module Given (domain : Away U d) (target : Away V e) where
      private
        abstract
          off : (j n b : ℕ) → b + n ≡ r → isContr (H V (j · d + suc n))
          off j n b p =
            let k , a , z , h , q = gap j n b p
            in subst (λ u → isContr (H V u)) q (target k a z h)

          step : (j n b : ℕ) → b + n ≡ r → isEquiv (C.column (suc (n + suc j · d)))
          step j n b p = subst (λ u → isEquiv (C.column u)) (+-comm (suc j · d) (suc n))
            (C.vanishing (suc j · d + suc n) (off (suc j) n b p)
              (subst (λ u → isContr S.∥ (V → S₊∙ d →∙ EM∙ A u) ∥₂) (+-assoc d (j · d) (suc n))
                (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
                (sym (O.On.sphere A d (j · d + suc n))) (off j n b p)))
              (domain (suc j) n b (solveℕ! ∙ cong (3 +_) p)))

      abstract
        extend : (j n b : ℕ) → b + n ≡ suc r → C.Below (suc j · d) → C.Below (n + suc j · d)
        extend j zero b p a = a
        extend j (suc n) b p a = extend j n (suc b) (sym (+-suc b n) ∙ p) a ,
          step j n b (injSuc (sym (+-suc b n) ∙ p))

        block : (j : ℕ) → C.Below (suc j · d) → C.Below (suc r + suc j · d)
        block j = extend j (suc r) 0 refl
