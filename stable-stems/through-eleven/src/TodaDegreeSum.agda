{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaDegreeSum where

-- Specialize the pinch law to the three companion brackets in π₁₆(S⁹).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π'; ∙Π; ∙Π-rUnit)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import HigherStems.ScalarComposition using (degree)
open import SuspendedClasses using (normalize)
import HigherStems.Toda as Toda
open import TodaThreeWord using (triple; pinch)
import TodaThreeWord

F = S₊∙ 12 →∙ S₊∙ 9
G = S₊∙ 15 →∙ S₊∙ 12
H = π'Gr 15 (S₊∙ 9)

module Data (f : F) (g : G) (a : S₊∙ 9 →∙ S₊∙ 9)
  (b : S₊∙ 12 →∙ S₊∙ 12) (c : S₊∙ 15 →∙ S₊∙ 15) where
  module L = Toda.Bracket a f g
  module M = Toda.Bracket f b g
  module R = Toda.Bracket f g c
  Sum = Σ[ l ∈ L.Candidate ] Σ[ r ∈ R.Candidate ] Σ[ m ∈ M.Candidate ]
    fst m ≡ GroupStr._·_ (snd H) (fst l) (fst r)
  Law = L.Member (1π' 16) → R.Member (1π' 16) → T.∥ Sum ∥₁

module At (f : F) (g : G) where
  open Data f g (degree 8 3) (degree 11 3) (degree 14 3) public

private
  abstract
    standard : (n : ℕ) → triple (S₊∙ (suc n)) ≡ degree (suc n) 3
    standard n = pinch (S₊∙ (suc n)) ∙ cong (∙Π u) (cong (∙Π u) (sym (∙Π-rUnit u)))
      where
      u : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc n))
      u = idfun∙ _

module From (a : S₊∙ 10 →∙ S₊∙ 7) (b : S₊∙ 13 →∙ S₊∙ 10) where
  f = suspMap 9 a
  g = suspMap 12 b
  left = suspMap 10 f
  right = suspMap 13 g

  private
    u = suspFun∙ (fst f)
    v = suspFun∙ (fst g)
    module V = Data u v (triple (S₊∙ 8)) (triple (S₊∙ 11)) (triple (S₊∙ 14))

    module Witness (p : f ∘∙ g ≡ const∙ _ _) where
      t : (fst f ∘ fst g , refl) ≡ const∙ (S₊∙ 14) (S₊∙ 8)
      t = ΣPathP (refl , rUnit refl) ∙ p
      module P = TodaThreeWord.At (pt (S₊∙ 14)) (fst f) (fst g) t
      abstract
        choice : V.L.LeftNull → V.R.RightNull → V.Sum
        choice x y = V.L.from-choices C.left , V.R.from-choices C.right ,
          V.M.from-choices C.middle , cong ST.∣_∣₂ C.formula
          where
          module C = P.Choices x y

        law : V.Law
        law l r = T.map2 (λ x y → choice (fst (fst x)) (snd (fst y))) l r

  abstract
    addition : ST.∣ f ∘∙ g ∣₂ ≡ 1π' 14 → At.Law left right
    addition q = transport (λ i → Data.Law (normalize 10 f i) (normalize 13 g i)
      (standard 7 i) (standard 10 i) (standard 13 i))
      (λ l r → T.rec T.squash₁ (λ p → Witness.law p l r) (Iso.fun ST.PathIdTrunc₀Iso q))
