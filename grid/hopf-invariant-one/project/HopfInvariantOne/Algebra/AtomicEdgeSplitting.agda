{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicEdgeSplitting where

-- The literal full Milnor cobar boundary of every ordered atomic word
-- is the sum of all ways of cutting a single edge at an internal
-- vertex. The calculation uses the genuine coproduct and the proved
-- Leibniz law of the actual polynomial concatenation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.FreeComMonoids.Base as FC
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayFirstPageGenerators as Gen
import HopfInvariantOne.Algebra.MayFirstDifferentialGenerators as First
import HopfInvariantOne.Algebra.MayFilteredMap as Map
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as C
import HopfInvariantOne.Algebra.MilnorMultiplication as Multiply
import HopfInvariantOne.Algebra.MilnorGenerators as H

total : {I : Type₀} (G : AbGroup ℓ-zero) → (I → G .fst) → List I → G .fst
total G f [] = AbGroupStr.0g (G .snd)
total G f (x ∷ xs) = AbGroupStr._+_ (G .snd) (f x) (total G f xs)

module Addition (G : AbGroup ℓ-zero) where
  private module A = AbGroupStr (G .snd)
  append : {I : Type₀} (f : I → G .fst) (x y : List I)
    → total G f (x ++ y) ≡ total G f x A.+ total G f y
  append f [] y = sym (A.+IdL _)
  append f (x ∷ xs) y = cong (f x A.+_) (append f xs y) ∙ A.+Assoc _ _ _

  maps : {I J : Type₀} (H : AbGroup ℓ-zero) (h : AbGroupHom H G) (f : I → H .fst) (g : J → G .fst)
    (map-index : I → J) (commutes : (i : I) → h .fst (f i) ≡ g (map-index i)) (x : List I)
    → h .fst (total H f x) ≡ total G g (map map-index x)
  maps H h f g map-index commutes [] = IsGroupHom.pres1 (h .snd)
  maps H h f g map-index commutes (a ∷ l) = IsGroupHom.pres· (h .snd) (f a) _
    ∙ cong₂ A._+_ (commutes a) (maps H h f g map-index commutes l)

edge : (j i t : ℕ) → List (T.Word 2)
edge zero i t = []
edge (suc j) i t = ((j , t + suc i) , (i , t) , tt) ∷ edge j (suc i) t

cuts : (n : ℕ) → T.Word n → List (T.Word (suc n))
cuts zero tt = []
cuts (suc n) ((j , t) , w) = map (λ z → T.append 2 n z w) (edge j 0 t) ++ map ((j , t) ,_) (cuts n w)

polySum : (n : ℕ) → List (T.Word n) → Full.C n .fst
polySum n = total (Full.A n) (T.poly n)

one : (j t : ℕ) → T.poly 1 ((j , t) , tt) ≡ Gen.atom j t
one j t = CommRingStr.·IdR (Full.C 1 .snd) _ ∙ Map.Evaluation.monomial-frobenius 1 FC.⟦ F.zero , j ⟧ t

edge-value : (j i t : ℕ) → First.edgeTail j i t ≡ polySum 2 (edge j i t)
edge-value zero i t = refl
edge-value (suc j) i t = cong₂ (CommRingStr._+_ (Full.C 2 .snd))
  (cong₂ (C.concatenate 1 1) (sym (one j (t + suc i))) (sym (one i t))
    ∙ T.poly-append 1 1 ((j , t + suc i) , tt) ((i , t) , tt))
  (edge-value j (suc i) t)

right-concat : (n : ℕ) (a : Full.C 1 .fst) (b : Full.C (suc n) .fst)
  → C.concatenateRightSuc 1 n a b ≡ C.concatenate 1 (suc n) a b
right-concat n a b = cong₂ (CommRingStr._·_ (Full.C (suc (suc n)) .snd))
  (Multiply.rename-cong (C.left₊ 1 n) (C.left 1 (suc n)) same a) refl
  where
  same : (s : F.Fin 1) → C.left₊ 1 n s ≡ C.left 1 (suc n) s
  same F.zero = refl
  same (F.suc ())

boundary : (n : ℕ) (w : T.Word n) → Full.d n .fst (T.poly n w) ≡ polySum (suc n) (cuts n w)
boundary zero tt = H.d₀-zero _
boundary (suc n) ((j , t) , w) = cong (Full.d (suc n) .fst) (sym (T.poly-append 1 n first w))
  ∙ C.concatenation-Leibniz 1 n (T.poly 1 first) (T.poly n w)
  ∙ cong₂ (CommRingStr._+_ (Full.C (suc (suc n)) .snd))
    (cong (λ z → C.concatenate 2 n z (T.poly n w)) (cong (Full.d 1 .fst) (one j t) ∙ First.boundary-edge-sum j t ∙ edge-value j 0 t)
      ∙ Addition.maps (Full.A (suc (suc n))) (Full.A 2) (C.leftLinear 2 n (T.poly n w)) (T.poly 2) (T.poly (suc (suc n)))
        (λ z → T.append 2 n z w) (λ z → T.poly-append 2 n z w) (edge j 0 t))
    (cong (C.concatenateRightSuc 1 n (T.poly 1 first)) (boundary n w)
      ∙ Addition.maps (Full.A (suc (suc n))) (Full.A (suc n)) (C.rightSucLinear 1 n (T.poly 1 first)) (T.poly (suc n)) (T.poly (suc (suc n)))
        ((j , t) ,_) (λ z → right-concat n (T.poly 1 first) (T.poly (suc n) z) ∙ T.poly-append 1 (suc n) first z) (cuts n w))
  ∙ sym (Addition.append (Full.A (suc (suc n))) (T.poly (suc (suc n))) _ _)
  where first = (j , t) , tt
