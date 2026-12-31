{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FullFiniteImage where

-- If the image of a function attains the upper bound on the
-- size of the domain, then the function is injective. This also
-- applies when the witnesses in the image are only given merely.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (Bound; finite-choice; pair-label; pair-label-injective)
open import StemThree.BoundExhaustion using (exhausts)
open import FiniteKernelLift using (Family)

abstract
  product : {X Y : Type₀} {m n : ℕ} → Bound m X → Bound n Y → Bound (m · n) (X × Y)
  product {m = m} {n} a b l u = T.map2 (λ { (v , t) (w , r) → (λ i → pair-label (v i , w i)) ,
    λ i j p → let e = pair-label-injective {m} {n} {v i , w i} {v j , w j} p
      in ≡-× (t i j (cong fst e)) (r i j (cong snd e)) })
    (a l (λ i → fst (u i))) (b l (λ i → snd (u i)))

module At {n : ℕ} {X Y : Type₀} (d : X → Y) (set : isSet X) (small : Bound n X)
  (a : Family n Y) (hit : (i : Fin n) → T.∥ Σ[ x ∈ X ] d x ≡ fst a i ∥₁) where
  private
    module Lifts (v : (i : Fin n) → Σ[ x ∈ X ] d x ≡ fst a i) where
      value : Fin n → X
      value i = fst (v i)
      unique : {i j : Fin n} → d (value i) ≡ d (value j) → i ≡ j
      unique {i} {j} e = snd a (sym (snd (v i)) ∙ e ∙ snd (v j))
      abstract
        inject : (x y : X) → d x ≡ d y → x ≡ y
        inject x y t = T.rec2 (set _ _) (λ { (i , p) (j , q) →
          sym p ∙ cong value (unique {i} {j} (cong d p ∙ t ∙ cong d (sym q))) ∙ q })
          (onto x) (onto y)
          where
          onto : (x : X) → T.∥ Σ[ i ∈ Fin n ] value i ≡ x ∥₁
          onto = exhausts small value (λ {i} {j} e → unique {i} {j} (cong d e))

  abstract
    injective : (x y : X) → d x ≡ d y → x ≡ y
    injective x y t = T.rec (set _ _) (λ v → Lifts.inject v x y t)
      (finite-choice {l = n} {P = λ i → Σ[ z ∈ X ] d z ≡ fst a i} hit)
