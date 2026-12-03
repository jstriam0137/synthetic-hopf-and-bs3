{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochainIncidence where

-- The entire incident boundary evaluates any varying coefficient
-- exactly at the deleted parameter. The remaining map depends only on
-- the dimension, the facet position and this single iterated loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; delete)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
open import HopfInvariantOne.Geometry.ColoredJoinCochain
import HopfInvariantOne.Geometry.ColoredJoinCochainSelected as Selected
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.ColoredJoinBoundaryRecursion as Calc

evaluate : (s : ℕ) (i : F.Fin (suc (suc s))) (Z : Pointed₀) → typ (Loops s Z) → O.Target s i → typ Z
evaluate s F.zero Z h x = on-sphere s Z h .fst x
evaluate zero (F.suc F.zero) Z h north = pt Z
evaluate zero (F.suc F.zero) Z h south = h
evaluate zero (F.suc F.zero) Z h (merid () k)
evaluate (suc s) (F.suc i) Z h north = pt Z
evaluate (suc s) (F.suc i) Z h south = pt Z
evaluate (suc s) (F.suc i) Z h (merid x k) = evaluate s i (Ω Z) h x k

private
  module Base (ps : Colors) (P : Type₀) (s : ℕ) (u : Face ps s) (Z : Pointed₀)
    (φ : parameter ps s u → typ (Loops s Z)) (z : parameter ps s u) (p : P) where
    module K = Calc.OldCoordinate ps P s Z (coordinate ps s u Z φ) (u , z) p
    hit : (b : boundary (pair (suc s))) → K.read-new b ≡ evaluate s F.zero Z (φ z) (O.orientation s F.zero .fst b)
    hit b = K.collapse-last b ∙ cong (λ h → h .fst (O.One.last s .fst b)) (Selected.At.component ps s u Z φ z)

reads : (ps : Colors) (s : ℕ) (i : F.Fin (suc (suc s))) (l : Label ps (suc s)) (Z : Pointed₀)
  (φ : parameter ps s (delete ps s i l .fst) → typ (Loops s Z)) (b : boundary (pair (suc s))) →
  value (coordinate ps s (delete ps s i l .fst) Z φ) (attach (attachment ps (suc s) l) b)
    ≡ evaluate s i Z (φ (delete ps s i l .snd)) (O.orientation s i .fst b)
reads (P ∷ ps) zero i (S.inl u , z) Z φ b = reads ps 0 i (u , z) Z φ b
reads (P ∷ ps) (suc s) i (S.inl u , z) Z φ b = reads ps (suc s) i (u , z) Z φ b
reads (P ∷ ps) zero F.zero (S.inr u , z , p) Z φ b = Base.hit ps P 0 u Z φ z p b
reads (P ∷ ps) (suc s) F.zero (S.inr u , z , p) Z φ b = Base.hit ps P (suc s) u Z φ z p b
reads (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) Z φ (inl h) = refl
reads (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) Z φ (inr (inl ()))
reads (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) Z φ (inr (inr tt)) = refl
reads (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) Z φ (inr (push () k))
reads (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) Z φ (push () k)
reads (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) Z φ (inl d) = refl
reads (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) Z φ (inr (inl b)) = refl
reads (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) Z φ (inr (inr tt)) = refl
reads (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) Z φ (inr (push b k)) j = reads ps s i (u , z) (Ω Z) (λ z → φ (z , p)) b j k
reads (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) Z φ (push b k) = refl
