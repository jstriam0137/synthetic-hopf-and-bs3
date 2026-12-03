{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductStaircaseBottom where

open import Cubical.Foundations.Prelude hiding (lower; fill)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vert
import HopfInvariantOne.Geometry.StaircaseFirstTrack as First
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local

private
  contract-tail : ∀ {ℓ} {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c)
    → PathP (λ t → a ≡ q (~ t)) (p ∙∙ q ∙∙ refl) p
  contract-tail {a = a} {b = b} p q =
    J (λ c q → PathP (λ t → a ≡ q (~ t)) (p ∙∙ q ∙∙ refl) p)
      (doubleCompPath≡compPath p refl refl ∙ cong (p ∙_) (sym (rUnit refl)) ∙ sym (rUnit p)) q

module At {ℓ : Level} (grid : Stair.Grid ℓ) (i j : ℕ) where
  open Stair.Grid grid renaming (vertical to v)
  private
    module S = Stair.Construction grid
    module V = Vert.Construction grid
    module N = V.Next 0 i j (V.step 0 (suc i) j) (V.step-first 0 (suc i) j)
  -- The inclusion of the first edge of the two-edge pushout.
  insert : S.Stair 1 i (suc j) →∙ S.Stair 2 i j
  insert .fst (inl b) = inl b
  insert .fst (inr c) = inr (inl c)
  insert .fst (push x t) = push x t
  insert .snd = refl
  private
    upper = V.step 1 i j ∘∙ insert
    lower = S.first 1 i j ∘∙ V.step 0 i (suc j)
    enter : typ (D i (suc j)) → typ (S.Stair 1 i j)
    enter = inl
    leave : typ (D (suc i) j) → typ (S.Stair 1 i j)
    leave = inr
    edge : (x : typ (D (suc i) (suc j)))
      → enter (horizontal i (suc j) .fst x) ≡ leave (v (suc i) j .fst x)
    edge = push
    module Seam (x : typ (D (suc i) (suc (suc j)))) where
      p = cong enter (λ t → square i (suc j) (~ t) .fst x)
      a = v (suc i) (suc j) .fst x
      q = edge a
      actual : cong (upper .fst) (push x) ≡ p ∙∙ q ∙∙ refl
      actual = N.M.glue-computation x ∙
        cong (λ k → p ∙∙ q ∙∙ cong leave (sym k))
        (N.right-square-point x ∙ First.At.Base.track grid (suc i) j a)
      projected : cong (lower .fst) (push x) ≡ p
      projected = cong (cong enter) (Local.Construction.glue-normalization grid i (suc j) x)
      fill : PathP (λ t → p i0 ≡ q (~ t)) (cong (upper .fst) (push x)) (cong (lower .fst) (push x))
      fill = actual ◁ contract-tail p q ▷ sym projected
    hom : (z : typ (S.Stair 1 i (suc j))) → upper .fst z ≡ lower .fst z
    hom (inl b) = refl
    hom (inr c) = sym (push c)
    hom (push x k) t = Seam.fill x t k
  -- This pointed path includes the mixed comparison on the pushout glue.
  square-zero : upper ≡ lower
  square-zero = ΣPathP (funExt hom ,
    sym (lUnit _) ∙ sym (rUnit _) ∙ cong (cong enter) (rUnit (v i (suc j) .snd)) ∙ rUnit _)

  bottom-face : (x : typ (D (suc i) (suc (suc j)))) →
    PathP (λ t → Seam.p x i0 ≡ Seam.q x (~ t)) (cong (upper .fst) (push x)) (cong (lower .fst) (push x))
  bottom-face = Seam.fill
