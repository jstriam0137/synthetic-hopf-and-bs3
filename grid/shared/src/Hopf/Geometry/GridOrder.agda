{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridOrder where

-- Rank rigidity of ordinary finite cubical incidence.  In particular,
-- every inclusive face is either the same cell or a strict-rank face.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Hopf.Geometry.GridCells

private
  nonstrict-plus-strict : {a b c d : ℕ} → a O.≤ b → c O.< d → a + c O.< b + d
  nonstrict-plus-strict h k = O.≤<-trans (O.≤-+ʳ h) (O.<-+ˡ k)

line-face-classify : {N : ℕ} {p q : LineCell N} →
  LineFace p q → (p ≡ q) ⊎ (line-rank p O.< line-rank q)
line-face-classify {p = vertex i} {q = vertex j} h = inl (cong vertex h)
line-face-classify {p = vertex i} {q = edge j} h = inr O.≤-refl
line-face-classify {p = edge i} {q = vertex j} ()
line-face-classify {p = edge i} {q = edge j} h = inl (cong edge h)

face-classify : {N n : ℕ} {p q : Cell N n} → Face p q → (p ≡ q) ⊎ ProperFace p q
face-classify {n = zero} {p = []} {q = []} h = inl refl
face-classify {n = suc n} {p = p ∷ ps} {q = q ∷ qs} h
  with line-face-classify (fst h) | face-classify (snd h)
... | inl e | inl f = inl (cong₂ _∷_ e f)
... | inr h' | _ = inr (h , O.<-+-≤ h' (rank-monotone (snd h)))
... | inl e | inr (k , k') = inr (h , nonstrict-plus-strict (line-rank-monotone (fst h)) k')

rank-rigid : {N n : ℕ} {p q : Cell N n} → Face p q → rank p ≡ rank q → p ≡ q
rank-rigid {p = p} {q = q} h ranks with face-classify h
... | inl e = e
... | inr k = Empty.rec (O.<-irrefl (subst (rank p O.<_) (sym ranks) (snd k)))

face-antisym : {N n : ℕ} {p q : Cell N n} → Face p q → Face q p → p ≡ q
face-antisym h k with face-classify h
... | inl e = e
... | inr s = Empty.rec (O.<-asym (snd s) (rank-monotone k))

face-then-proper : {N n : ℕ} {p q r : Cell N n} → Face p q → ProperFace q r → ProperFace p r
face-then-proper h k = face-trans h (fst k) , O.≤<-trans (rank-monotone h) (snd k)

proper-then-face : {N n : ℕ} {p q r : Cell N n} → ProperFace p q → Face q r → ProperFace p r
proper-then-face h k = face-trans (fst h) k , O.<≤-trans (snd h) (rank-monotone k)
