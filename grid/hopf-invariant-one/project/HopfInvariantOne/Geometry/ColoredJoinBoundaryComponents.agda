{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinBoundaryComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙; north; south; merid)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.CofiberCounit as C

side : (s : ℕ) → F.Fin (suc (suc s)) → Disk s → boundary (pair (suc s))
side s F.zero h = inl h
side zero (F.suc F.zero) tt = inr (inr tt)
side (suc s) (F.suc i) h = inr (cone-fun (side s i) h)

-- This equality is already in the preceding skeleton, before inclusion
-- into the next stage. Each coned old facet computes on its entire radial path.
attaching-face : (ps : Colors) (s : ℕ) (i : F.Fin (suc (suc s))) (l : Label ps (suc s)) (h : Disk s) →
  attach (attachment ps (suc s) l) (side s i h) ≡ read ps s (delete ps s i l) h
attaching-face (P ∷ ps) s i (S.inl u , z) h = cong inl (attaching-face ps s i (u , z) h)
  ∙ sym (read-skip P ps s (delete ps s i (u , z)) h)
attaching-face (P ∷ ps) s F.zero (S.inr u , z , p) h = sym (read-skip P ps s (u , z) h)
attaching-face (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) tt = refl
attaching-face (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) (inl h) =
  cong (λ a → inl (step (skeleton ps) (suc s) a)) (attaching-face ps s i (u , z) h)
attaching-face (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) (inr tt) = refl
attaching-face (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) (push h k) j =
  push (attaching-face ps s i (u , z) h j , p) k

module At (ps : Colors) (s : ℕ) (l : Label ps (suc s)) (u : Face ps s) where
  private
    f = into (pair (suc s))
    g = step (skeleton ps) (suc s)
    a = attachment ps (suc s) l
    q = value (projection ps s u)
  cell-map : cofib∙ f →∙ cofib∙ g
  cell-map = C.cofiber-map∙ f g (attach a) (read ps (suc s) l) (square a)
  connecting-component : cofib∙ f →∙ Susp∙ (typ (chart ps s u))
  connecting-component = suspFun∙ q ∘∙ (C.connecting∙ g ∘∙ cell-map)
  boundary-read : boundary (pair (suc s)) → typ (chart ps s u)
  boundary-read = λ b → q (attach a b)

  private
    compose : (v : typ (Susp∙ (boundary (pair (suc s))))) →
      suspFun∙ q .fst (suspFun∙ (attach a) .fst v) ≡ suspFun∙ boundary-read .fst v
    compose north = refl
    compose south = refl
    compose (merid b i) = refl

    pointed-compose : suspFun∙ q ∘∙ suspFun∙ (attach a) ≡ suspFun∙ boundary-read
    pointed-compose = ΣPathP (funExt compose , sym (rUnit refl))

  actual-connecting : connecting-component ≡ suspFun∙ boundary-read ∘∙ C.connecting∙ f
  actual-connecting =
    cong (suspFun∙ q ∘∙_) (C.connecting-natural∙ f g (attach a) (read ps (suc s) l) (square a))
    ∙ sym (∘∙-assoc (suspFun∙ q) (suspFun∙ (attach a)) (C.connecting∙ f))
    ∙ cong (_∘∙ C.connecting∙ f) pointed-compose

  on-facet : ∀ i h → boundary-read (side s i h) ≡ q (read ps s (delete ps s i l) h)
  on-facet i h = cong q (attaching-face ps s i l h)
