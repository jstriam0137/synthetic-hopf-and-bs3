{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesStageCone where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SmashProduct using (_⋀_)

private
  module SmashCone where
    -- The cofiber of the pushout product of a point with f is a
    -- retract of X ⋀ cofib f. Keep the entire path lifting problem
    -- in the construction. Its space of solutions is contractible,
    -- including when the two collapsed edges meet.
    open import Cubical.HITs.Pushout using (Pushout; inl; inr; push; cofib; cofib∙)

    module On (X : Pointed₀) {A B : Type₀} (f : A → B) where
      private
        o = pt X
        U = typ X
      Rim = Pushout (λ a → o , a) f

      boundary : Rim → U × B
      boundary (inl (x , a)) = x , f a
      boundary (inr b) = o , b
      boundary (push a i) = o , f a

      D = cofib boundary
      M = X ⋀ cofib∙ f
      private
        Q = cofib f
        b₀ : M
        b₀ = inl tt
        pair : U → Q → M
        pair x q = inr (x , q)

        Edge : (x : U) (a : A) → b₀ ≡ pair x (inl tt) → Type₀
        Edge x a = singlP (λ i → b₀ ≡ pair x (push a i))
        unique : (x : U) (a : A) (p : b₀ ≡ pair x (inl tt)) → isProp (Edge x a p)
        unique x a p = isContr→isProp (isContrSinglP (λ i → b₀ ≡ pair x (push a i)) p)

        left : (x : U) (a : A) → Edge x a (push (inl x))
        left x a = fst (isContrSinglP (λ i → b₀ ≡ pair x (push a i)) (push (inl x)))
        right : (a : A) → Edge o a (push (inr (inl tt)))
        right a = push (inr (inr (f a))) , λ i → push (inr (push a i))
        seam : (a : A) → PathP (λ i → Edge o a (push (push tt i))) (left o a) (right a)
        seam a = isProp→PathP (λ i → unique o a _) _ _

      forward : D → M
      forward (inl tt) = b₀
      forward (inr (x , b)) = pair x (inr b)
      forward (push (inl (x , a)) j) = fst (left x a) j
      forward (push (inr b) j) = push (inr (inr b)) j
      forward (push (push a i) j) = fst (seam a i) j

      private
        z : D
        z = inl tt
        μ : U → Q → D
        μ x (inl tt) = z
        μ x (inr b) = inr (x , b)
        μ x (push a i) = push (inl (x , a)) i

        Wall : (x : U) (a : A) → I → Type₀
        Wall x a i = z ≡ μ x (push a i)
        Box : (x : U) (a : A) → Type₀
        Box x a = singlP (Wall x a) refl
        unique-box : (x : U) (a : A) → isProp (Box x a)
        unique-box x a = isContr→isProp (isContrSinglP (Wall x a) refl)
        initial : (x : U) (a : A) → Box x a
        initial x a = push (inl (x , a)) , λ i j → μ x (push a (i ∧ j))
        -- Slide the top edge of the canonical square over the seam.
        slide : (a : A) → I → Box o a
        slide a i = push (push a i) , doubleWhiskFiller {A = Wall o a}
          refl (snd (initial o a)) (λ k → push (push a k)) i
        axis : (q : Q) → z ≡ μ o q
        axis (inl tt) = refl
        axis (inr b) = push (inr b)
        axis (push a i) = snd (slide a i1) i

      back : M → D
      back (inl tt) = z
      back (inr (x , q)) = μ x q
      back (push (inl x) j) = z
      back (push (inr q) j) = axis q j
      back (push (push tt i) j) = z

      private
        after : (x : U) (a : A) → Box x a
        after x a = cong back (fst (left x a)) , λ j → cong back (snd (left x a) j)
        during : (a : A) → I → Box o a
        during a i = cong back (fst (seam a i)) , λ j → cong back (snd (seam a i) j)
        compare : (x : U) (a : A) → after x a ≡ initial x a
        compare x a = unique-box x a _ _
        seam-box : (a : A) → PathP (λ i → during a i ≡ slide a i) (compare o a) refl
        seam-box a = isProp→PathP (λ i → isProp→isSet (unique-box o a) _ _) _ _

      recover : (d : D) → back (forward d) ≡ d
      recover (inl tt) = refl
      recover (inr (x , b)) = refl
      recover (push (inl (x , a)) j) k = fst (compare x a k) j
      recover (push (inr b) j) = refl
      recover (push (push a i) j) k = fst (seam-box a i k) j

-- Collapse the lower stage using the pushout presentation of J.
-- The result is the cone on the pushout product used in SmashCone.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.James.Inductive.PushoutFormula as J
open import Cubical.HITs.Pushout
open SmashCone using (module On)

private
  X = S₊∙ 2
  Stage = I.𝕁ames X
  up : {n : ℕ} → Stage n → Stage (suc n)
  up = I.incl
  module Step (n : ℕ) where
    module M = On X (up {n})
    l : M.Rim → typ X × Stage (suc n)
    l = J.leftMap X
    r : M.Rim → Stage (suc n)
    r = J.rightMap X
    compare : (u : M.Rim) → l u ≡ M.boundary u
    compare (inl (x , a)) = refl
    compare (inr b) = refl
    compare (push a i) = refl

    switch : Stage (suc (suc n)) ≃ Pushout r l
    switch = compEquiv (J.𝕁ames2+n≃ X n) (symPushout l r)

    cone : cofib (up {suc n}) ≃ M.D
    cone = compEquiv (pushoutEquiv' (λ _ → tt) up (λ _ → tt) inl
        (idEquiv _) (idEquiv _) switch refl refl)
      (compEquiv (isoToEquiv (PushoutDistr.PushoutDistrIso (λ _ → tt) r l))
        (pathToEquiv (cong cofib (funExt compare))))

abstract
  step : (n : ℕ) →
    Σ[ f ∈ (cofib (up {suc n}) → X ⋀ cofib∙ (up {n})) ]
    Σ[ g ∈ (X ⋀ cofib∙ (up {n}) → cofib (up {suc n})) ]
    ((x : cofib (up {suc n})) → g (f x) ≡ x)
  step n = (M.forward ∘ fst cone) , (invEq cone ∘ M.back) ,
    λ x → cong (invEq cone) (M.recover (fst cone x)) ∙ retEq cone x
    where
    open Step n
