{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridProductWalls where

-- Two independent coordinate-wall families on the raw pair grid.
-- Their iterated union region is exactly the product of the boundaries.
open import Cubical.Foundations.Prelude hiding (empty; lower)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoundary using (Boundary)
import Hopf.Geometry.GridWallRegions as Walls
import Hopf.Geometry.GridAxisWalls as Axis
import Hopf.Geometry.GridProductCells as Product

module JoinWalls (C : Type₀) (FaceC : C → C → Type₀) (N : ℕ) (positiveN : 0 O.< N) where
  module A = Axis.Construction C FaceC N positiveN

  walls-join : (m n : ℕ) (a : C → Cell N m) (b : C → Cell N n)
    (subA : A.Respects a) (subB : A.Respects b) →
    A.coordinate-walls (m + n) (λ p → Product.join (a p) (b p))
      (λ h → Product.face-join (subA h) (subB h)) ≡
    A.coordinate-walls m a subA ++ A.coordinate-walls n b subB
  walls-join zero n a b subA subB = refl
  walls-join (suc m) n a b subA subB =
    cong (A.coordinate-wall (λ p → head (a p)) (λ h → fst (subA h)) ∷_)
      (walls-join m n (λ p → tail (a p)) b (λ h → snd (subA h)) subB)

module Construction (N m n : ℕ) (positiveN : 0 O.< N) where
  PairCell : Type₀
  PairCell = Cell N m × Cell N n

  PairFace : PairCell → PairCell → Type₀
  PairFace p q = Face (fst p) (fst q) × Face (snd p) (snd q)

  module W = Walls.Construction PairCell PairFace
  module A = Axis.Construction PairCell PairFace N positiveN
  module J = JoinWalls PairCell PairFace N positiveN

  pair-coordinates : PairCell → Cell N (m + n)
  pair-coordinates p = Product.join (fst p) (snd p)

  pair-respects : A.Respects pair-coordinates
  pair-respects h = Product.face-join (fst h) (snd h)

  left-walls right-walls : List W.FacetPair
  left-walls = A.coordinate-walls m fst (λ h → fst h)
  right-walls = A.coordinate-walls n snd (λ h → snd h)

  total-walls : List W.FacetPair
  total-walls = left-walls ++ right-walls

  combined-walls : A.coordinate-walls (m + n) pair-coordinates pair-respects ≡ total-walls
  combined-walls = J.walls-join m n fst snd (λ h → fst h) (λ h → snd h)

  left-boundary right-boundary : W.Region
  left-boundary = A.boundary-region fst (λ h → fst h)
  right-boundary = A.boundary-region snd (λ h → snd h)

  product-boundary product-walls : W.Region
  product-boundary = W.clip left-boundary right-boundary
  product-walls = W.walls left-walls (W.walls right-walls W.full)

  product-walls-to-boundary : W.Inclusion product-walls product-boundary
  product-walls-to-boundary p h =
    A.support-to-boundary m fst (λ f → fst f) p (snd h) ,
    A.support-to-boundary n snd (λ f → snd f) p (snd (fst h))

  boundary-to-product-walls : W.Inclusion product-boundary product-walls
  boundary-to-product-walls p h =
    (tt* , A.boundary-to-support n snd (λ f → snd f) p (snd h)) ,
    A.boundary-to-support m fst (λ f → fst f) p (fst h)

  product-membership-iso : (p : PairCell) →
    Iso (W.holds product-walls p) (Boundary (fst p) × Boundary (snd p))
  Iso.fun (product-membership-iso p) = product-walls-to-boundary p
  Iso.inv (product-membership-iso p) = boundary-to-product-walls p
  Iso.sec (product-membership-iso p) h = W.prop product-boundary p _ h
  Iso.ret (product-membership-iso p) h = W.prop product-walls p _ h

  -- This records a genuine box in all m+n coordinates, not a claim that
  -- the inverse image of an arbitrary lower-dimensional projection is solid.
  ProductBoxPresentation : W.Region → Type₀
  ProductBoxPresentation = A.BoxPresentation pair-coordinates

  abstract
    all-product-clips : W.AllClips ProductBoxPresentation total-walls W.full
    all-product-clips = subst (λ fs → W.AllClips ProductBoxPresentation fs W.full)
      combined-walls (A.full-room-clips (m + n) pair-coordinates pair-respects)

    iterated-product-clips :
      W.AllClips (W.AllClips ProductBoxPresentation right-walls) left-walls W.full
    iterated-product-clips = W.consecutive-clips left-walls right-walls all-product-clips
