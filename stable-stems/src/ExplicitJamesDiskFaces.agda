{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ExplicitJamesDiskFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.James.Inductive.PushoutFormula as F
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import ThirdJamesBoundary using (module Stage)
open import JamesTransitionPushoutFibre using (module Transition)

private
  X = S₊∙ 2

module Face (n : ℕ) (x : S₊ 2) (y : Stage.𝕁 (suc n)) where
  K = fiber (I.incl {X∙ = X} {n = n}) y
  L = Path (S₊ 2) north x
  D = fiber (Stage.f {n = n}) (x , y)

  strip : D → J.join L K
  strip (P.inl (t , u) , p) = J.inr (u , cong snd p)
  strip (P.inr v , p) = J.inl (cong fst p)
  strip (P.push u i , p) = J.push (cong fst p) (u , cong snd p) (~ i)

  outer : L → D
  outer h = P.inr y , λ j → h j , y
  inner : K → D
  inner b = P.inl (x , fst b) , λ j → x , snd b j

  module Seam (h : L) (b : K) where
    u = fst b
    d = snd b
    l r : D
    l = P.inr (I.incl u) , λ j → h j , d j
    r = P.inl (north , u) , λ j → h j , d j
    tail : outer h ≡ l
    tail i = P.inr (d (~ i)) , λ j → h j , d (~ i ∨ j)
    cross : l ≡ r
    cross i = P.push u (~ i) , λ j → h j , d j
    head : r ≡ inner b
    head i = P.inl (h i , u) , λ j → h (i ∨ j) , d j

  restore : J.join L K → D
  restore (J.inl h) = outer h
  restore (J.inr b) = inner b
  restore (J.push h b i) = (Seam.tail h b ∙∙ Seam.cross h b ∙∙ Seam.head h b) i

  strip-restore : (z : J.join L K) → strip (restore z) ≡ z
  strip-restore (J.inl h) = refl
  strip-restore (J.inr b) = refl
  strip-restore (J.push h b i) j = (cong-∙∙ strip (Seam.tail h b) (Seam.cross h b) (Seam.head h b)
    ∙ (λ k → doubleCompPath-filler refl (J.push h b) refl (~ k))) j i

  restore-strip : (z : D) → restore (strip z) ≡ z
  restore-strip (P.inl (t , u) , p) j =
    P.inl (fst (p (~ j)) , u) , λ k → fst (p (~ j ∨ k)) , snd (p k)
  restore-strip (P.inr v , p) j =
    P.inr (snd (p (~ j))) , λ k → fst (p k) , snd (p (~ j ∨ k))
  restore-strip (P.push u i , p) j = doubleCompPath-filler
    (Seam.tail h b) (Seam.cross h b) (Seam.head h b) (~ j) (~ i)
    where h = cong fst p
          b = u , cong snd p

  faces : Iso (J.join L K) D
  faces = iso restore strip restore-strip strip-restore

  fill-face : D → fiber (I.incl {X∙ = X} {n = suc n}) (x I.∷ y)
  fill-face (u , p) = Stage.g u ,
    cong (F.PushMap X) (sym (P.push u)) ∙ cong (λ t → fst t I.∷ snd t) p

-- The BM map reads the same square after flattening the pushout. Its
-- additional paths around the two constant edges contract explicitly.
fill-agrees : (n : ℕ) (b : S₊ 2 × Stage.𝕁 (suc n)) (u : Stage.𝕁Push n)
  (p : Stage.f u ≡ b) →
  Transition.fill-transition n (fst b) (snd b) (u , p) ≡ Face.fill-face n (fst b) (snd b) (u , p)
fill-agrees n b u = J (λ b p → Transition.fill-transition n (fst b) (snd b) (u , p)
  ≡ Face.fill-face n (fst b) (snd b) (u , p)) at-zero
  where
  at-zero : Transition.fill-transition n (fst (Stage.f u)) (snd (Stage.f u)) (u , refl)
    ≡ Face.fill-face n (fst (Stage.f u)) (snd (Stage.f u)) (u , refl)
  at-zero = cong (Stage.g u ,_)
    (cong (λ t → cong (F.PushMap X) (sym t)) (λ j → doubleCompPath-filler refl (P.push u) refl (~ j))
     ∙ rUnit (cong (F.PushMap X) (sym (P.push u))))

fill-connected : (n : ℕ) (x : S₊ 2) (y : Stage.𝕁 (suc n)) →
  isConnectedFun ((suc ((suc n) · 2)) + 2) (Face.fill-face n x y)
fill-connected n x y = subst (isConnectedFun _) (funExt λ { (u , p) → fill-agrees n _ u p })
  (Transition.fill-connected n x y)
