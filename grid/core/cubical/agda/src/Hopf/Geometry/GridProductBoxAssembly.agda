{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridProductBoxAssembly where

-- Finite box assemblies on the literal pair poset used by the carrier.
-- The coordinate isomorphism is used only for finite leaves and covers;
-- no equivalence between high-rank cochain types is assumed here.
open import Cubical.Foundations.Prelude hiding (empty; lower)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; Dec×)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
import Hopf.Geometry.GridBoxAssembly as Boxes
import Hopf.Geometry.GridProductCells as Product
import Hopf.Geometry.GridProductWalls as ProductWalls

module Construction (N m n : ℕ) (positiveN : 0 O.< N) where
  module G = ProductWalls.Construction N m n positiveN
  open G using (PairCell; PairFace; pair-coordinates; pair-respects)
  module W = G.W
  module A = G.A

  pair-rank : PairCell → ℕ
  pair-rank p = rank (fst p) + rank (snd p)

  PairProper : PairCell → PairCell → Type₀
  PairProper p q = PairFace p q × (pair-rank p O.< pair-rank q)

  pair-face-prop : (p q : PairCell) → isProp (PairFace p q)
  pair-face-prop p q = isProp× (face-prop (fst p) (fst q)) (face-prop (snd p) (snd q))

  pair-proper-prop : (p q : PairCell) → isProp (PairProper p q)
  pair-proper-prop p q = isProp× (pair-face-prop p q) O.isProp≤

  pair-face-refl : (p : PairCell) → PairFace p p
  pair-face-refl p = face-refl (fst p) , face-refl (snd p)

  pair-face-trans : {p q r : PairCell} → PairFace p q → PairFace q r → PairFace p r
  pair-face-trans h k = face-trans (fst h) (fst k) , face-trans (snd h) (snd k)

  pair-rank-monotone : {p q : PairCell} → PairFace p q → pair-rank p O.≤ pair-rank q
  pair-rank-monotone h = O.≤-+-≤ (rank-monotone (fst h)) (rank-monotone (snd h))

  pair-rank-bound : (p : PairCell) → pair-rank p O.≤ m + n
  pair-rank-bound p = O.≤-+-≤ (rank-bound (fst p)) (rank-bound (snd p))

  pair-face-then-proper : {p q r : PairCell} → PairFace p q → PairProper q r → PairProper p r
  pair-face-then-proper {p} {q} {r} h k =
    pair-face-trans {p = p} {q = q} {r = r} h (fst k) ,
    O.≤<-trans (pair-rank-monotone {p = p} {q = q} h) (snd k)

  pair-of : Cell N (m + n) → PairCell
  pair-of p = Product.take m p , Product.drop m p

  proper-pullback : (q : PairCell) (p : Cell N (m + n)) →
    ProperFace (pair-coordinates q) p → PairProper q (pair-of p)
  proper-pullback q p h =
    Product.face-unjoin {p = fst q} {p' = Product.take m p}
      {q = snd q} {q' = Product.drop m p}
      (subst (Face (pair-coordinates q)) (sym (Product.join-split m p)) (fst h)) ,
    subst2 O._<_ (Product.join-rank (fst q) (snd q))
      (sym (Product.split-rank m p)) (snd h)

  box-region : Box N (m + n) → W.Region
  box-region b = A.box-region pair-coordinates pair-respects b

  data RegionAssembly (U : W.Region) : Type₁ where
    principal : (p : PairCell) → W.holds U p →
      ((q : PairCell) → W.holds U q → (q ≡ p) ⊎ PairProper q p) → RegionAssembly U
    split : {L R O : W.Region} → W.CoverData U L R O →
      RegionAssembly L → RegionAssembly R → RegionAssembly O → RegionAssembly U

  reroot : {U V : W.Region} → W.Inclusion U V → W.Inclusion V U → RegionAssembly U → RegionAssembly V
  reroot f g (principal p here classify) = principal p (f p here) (λ q h → classify q (g q h))
  reroot f g (split d l r o) = split
    (record
      { leftIn = λ p h → f p (W.leftIn d p h)
      ; rightIn = λ p h → f p (W.rightIn d p h)
      ; overlapLeft = W.overlapLeft d
      ; overlapRight = W.overlapRight d
      ; overlapMember = W.overlapMember d
      ; covered = λ p h → W.covered d p (g p h)
      }) l r o

  cover-pullback : {b l r o : Box N (m + n)} → Boxes.CoverData b l r o →
    W.CoverData (box-region b) (box-region l) (box-region r) (box-region o)
  W.leftIn (cover-pullback d) p = Boxes.leftIn d (pair-coordinates p)
  W.rightIn (cover-pullback d) p = Boxes.rightIn d (pair-coordinates p)
  W.overlapLeft (cover-pullback d) p = Boxes.overlapLeft d (pair-coordinates p)
  W.overlapRight (cover-pullback d) p = Boxes.overlapRight d (pair-coordinates p)
  W.overlapMember (cover-pullback d) p = Boxes.overlapMember d (pair-coordinates p)
  W.covered (cover-pullback d) p = Boxes.covered d (pair-coordinates p)

  private
    classifier-pullback : (b : Box N (m + n)) (p : Cell N (m + n)) →
      ((q : Cell N (m + n)) → Member b q → (q ≡ p) ⊎ ProperFace q p) →
      (q : PairCell) → W.holds (box-region b) q → (q ≡ pair-of p) ⊎ PairProper q (pair-of p)
    classifier-pullback b p classify q h with classify (pair-coordinates q) h
    ... | inl eq = inl (sym (Iso.ret (Product.grid-product-iso N m n) q) ∙ cong pair-of eq)
    ... | inr proper = inr (proper-pullback q p proper)

  pullback : {b : Box N (m + n)} → Boxes.Assembly b → RegionAssembly (box-region b)
  pullback {b} (Boxes.leaf p here classify) = principal (pair-of p)
    (subst (Member b) (sym (Product.join-split m p)) here)
    (classifier-pullback b p classify)
  pullback (Boxes.split d l r o) = split (cover-pullback d) (pullback l) (pullback r) (pullback o)

  presented-assembly : (U : W.Region) → G.ProductBoxPresentation U → RegionAssembly U
  presented-assembly U presentation =
    reroot (A.fromBox presentation) (A.intoBox presentation) (pullback (A.assembled presentation))

  abstract
    assemble : (b : Box N (m + n)) → RegionAssembly (box-region b)
    assemble b = pullback (Boxes.assemble (m + n) b)

    all-product-region-clips : W.AllClips RegionAssembly G.total-walls W.full
    all-product-region-clips = W.map-all-clips presented-assembly G.all-product-clips

    iterated-product-region-clips :
      W.AllClips (W.AllClips RegionAssembly G.right-walls) G.left-walls W.full
    iterated-product-region-clips =
      W.consecutive-clips G.left-walls G.right-walls all-product-region-clips
