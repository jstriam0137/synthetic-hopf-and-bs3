{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductShiftedGridSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.StaircaseFirstTrack as First
import HopfInvariantOne.Continuation.ProductShiftedGrid as Shift
import HopfInvariantOne.Continuation.ProductStaircaseBottom as Bottom

module Normal {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  private
    open Stair.Grid grid renaming (horizontal to h; vertical to v)
    module S = Stair.Construction grid
    module V = Down.Construction grid
    module N = V.Next n i j (V.step n (suc i) j) (V.step-first n (suc i) j)
  module At (x : typ (D (suc i) (suc (suc (n + j))))) where
    private
      head : typ (D i (suc (n + j))) → typ (S.Stair (suc n) i j)
      head = inl
      tail' : typ (S.Stair n (suc i) j) → typ (S.Stair (suc n) i j)
      tail' = inr
    a = v (suc i) (suc (n + j)) .fst x
    p = cong head (λ t → square i (suc (n + j)) (~ t) .fst x)
    q : head (h i (suc (n + j)) .fst a) ≡ tail' (S.first n (suc i) j .fst (v (suc i) (n + j) .fst a))
    q = push a
    with-track : cong (V.step (suc n) i j .fst) (push x)
      ≡ p ∙∙ q ∙∙ cong tail' (sym (λ t → V.step-first n (suc i) j t .fst a))
    with-track = N.M.glue-computation x ∙ cong (λ k → p ∙∙ q ∙∙ cong tail' (sym k)) (N.right-square-point x)

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Shift.At grid
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  private
    tail-for : (n i j : ℕ) → typ (S.Stair n (suc i) j) → typ (S.Stair (suc n) i j)
    tail-for n i j = inr
  module Zero (i j : ℕ) (x : typ (D (suc i) (suc (suc j)))) where
    module N = Normal.At grid 0 i j x
    straight : cong (V.step 1 i j .fst) (push x) ≡ N.p ∙∙ N.q ∙∙ refl
    straight = N.with-track ∙ cong (λ k → N.p ∙∙ N.q ∙∙ cong (tail-for 0 i j) (sym k))
      (First.At.Base.track grid (suc i) j N.a)
  module Suc (n i j : ℕ) (x : typ (D (suc i) (suc (suc (suc (n + j)))))) where
    module N = Normal.At grid (suc n) i j x
    straight : cong (V.step (suc (suc n)) i j .fst) (push x) ≡ N.p ∙∙ N.q ∙∙ refl
    straight = N.with-track ∙ cong (λ k → N.p ∙∙ N.q ∙∙ cong (tail-for (suc n) i j) (sym k))
      (First.At.Successor.track grid n (suc i) j N.a)

module Compatibility {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Shift.At grid
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  private
    up : (n i j : ℕ) → T.Stair (suc n) i j →∙ S.Stair (suc n) i j
    up n i j = V.step (suc n) i j ∘∙ insert (suc n) i j
    down : (n i j : ℕ) → T.Stair (suc n) i j →∙ S.Stair (suc n) i j
    down n i j = insert n i j ∘∙ W.step n i j
    module One (i j : ℕ) (x : typ (D (suc i) (suc (suc (suc j))))) where
      module A = At.Suc grid 0 i j x
      module B = At.Zero shifted i j x
      f = enter 1 i j
      seam : cong (up 1 i j .fst) (push x) ≡ cong (down 1 i j .fst) (push x)
      seam = A.straight ∙ sym (cong (cong f) B.straight ∙ cong-∙∙ f B.N.p B.N.q refl)
    module Further (n i j : ℕ) (x : typ (D (suc i) (suc (suc (suc (suc (n + j))))))) where
      module A = At.Suc grid (suc n) i j x
      module B = At.Suc shifted n i j x
      f = enter (suc (suc n)) i j
      seam : cong (up (suc (suc n)) i j .fst) (push x) ≡ cong (down (suc (suc n)) i j .fst) (push x)
      seam = A.straight ∙ sym (cong (cong f) B.straight ∙ cong-∙∙ f B.N.p B.N.q refl)

    hom : (n i j : ℕ) (z : typ (T.Stair (suc n) i j)) → up n i j .fst z ≡ down n i j .fst z
    hom zero i j (inl b) = refl
    hom zero i j (inr c) = sym (push c)
    hom zero i j (push x k) t = Bottom.At.bottom-face grid i j x t k
    hom (suc n) i j (inl b) = refl
    hom (suc n) i j (inr c) = cong inr (hom n (suc i) j c)
    hom 1 i j (push x k) t = One.seam i j x t k
    hom (suc (suc n)) i j (push x k) t = Further.seam n i j x t k

  natural : (n i j : ℕ) → V.step (suc n) i j ∘∙ insert (suc n) i j ≡ insert n i j ∘∙ W.step n i j
  natural 0 i j = ΣPathP (funExt (hom 0 i j) ,
    sym (lUnit _) ∙ sym (rUnit _)
    ∙ cong (cong (enter 0 i j)) (rUnit (v i (suc j) .snd)) ∙ rUnit _)
  natural (suc n) i j = ΣPathP (funExt (hom (suc n) i j) ,
    sym (lUnit _) ∙ sym (rUnit _)
    ∙ cong (cong (enter (suc n) i j)) (rUnit (cong (T.first (suc n) i j .fst) (v i (suc (suc (n + j))) .snd))) ∙ rUnit _)
