{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinFacetIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells

-- Index zero deletes the last color. Every older facet is a cone;
-- already for a triangle its full radial glue is part of this map.
facet : (s : ℕ) → F.Fin (suc (suc s)) → Disk s → Disk (suc s)
facet s F.zero h = inl h
facet zero (F.suc F.zero) tt = inr tt
facet (suc s) (F.suc i) (inl h) = inl (facet s i h)
facet (suc s) (F.suc i) (inr tt) = inr tt
facet (suc s) (F.suc i) (push h k) = push (facet s i h) k

Label : Colors → ℕ → Type₀
Label ps s = Σ (Face ps s) (parameter ps s)
skip : ∀ {P} ps s → Label ps s → Label (P ∷ ps) s
skip ps zero (u , z) = S.inl u , z
skip ps (suc s) (u , z) = S.inl u , z

delete : (ps : Colors) (s : ℕ) (i : F.Fin (suc (suc s))) → Label ps (suc s) → Label ps s
delete (P ∷ ps) s i (S.inl u , z) = skip ps s (delete ps s i (u , z))
delete (P ∷ ps) s F.zero (S.inr u , z , p) = skip ps s (u , z)
delete (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) = S.inr tt , p
delete (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) = S.inr (v .fst) , v .snd , p
  where v = delete ps s i (u , z)

read : (ps : Colors) (s : ℕ) → Label ps s → Disk s → Stage (skeleton ps) (suc s)
read ps s (u , z) = cell ps s u z

read-skip : ∀ P ps s (l : Label ps s) h → read (P ∷ ps) s (skip ps s l) h ≡ inl (read ps s l h)
read-skip P ps zero (u , z) h = refl
read-skip P ps (suc s) (u , z) h = refl

-- Equality in the actual next skeleton, including its image on every
-- path of the parameter and every path of the entire disk.
incidence : (ps : Colors) (s : ℕ) (i : F.Fin (suc (suc s))) (l : Label ps (suc s)) (h : Disk s) →
  read ps (suc s) l (facet s i h) ≡ step (skeleton ps) (suc s) (read ps s (delete ps s i l) h)
incidence (P ∷ ps) s i (S.inl u , z) h = cong inl (incidence ps s i (u , z) h)
  ∙ cong (step (skeleton (P ∷ ps)) (suc s)) (sym (read-skip P ps s (delete ps s i (u , z)) h))
incidence (P ∷ ps) s F.zero (S.inr u , z , p) h =
  cong (step (skeleton (P ∷ ps)) (suc s)) (sym (read-skip P ps s (u , z) h))
incidence (P ∷ ps) zero (F.suc F.zero) (S.inr u , z , p) tt = refl
incidence (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) (inl h) =
  cong (λ a → inl (step (skeleton ps) (suc (suc s)) a)) (incidence ps s i (u , z) h)
incidence (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) (inr tt) = refl
incidence (P ∷ ps) (suc s) (F.suc i) (S.inr u , z , p) (push h k) j =
  push (incidence ps s i (u , z) h j , p) k

face-square : ∀ ps s i (l : Label ps (suc s)) →
  (λ h → read ps (suc s) l (facet s i h)) ≡ (λ h → step (skeleton ps) (suc s) (read ps s (delete ps s i l) h))
face-square ps s i l = funExt (incidence ps s i l)
