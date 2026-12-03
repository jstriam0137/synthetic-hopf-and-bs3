{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.SmashRelativeJoin where

-- The canonical relative cross-product map at the level of spaces.
-- For two strictly based maps, the suspension of the smash of their
-- actual fibers maps to the fiber of the actual pushout attachment.
-- The construction includes the join glue and the change of basepoint
-- from the product vertex to the chosen smash basepoint.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout.Base as PO
import Cubical.HITs.Join.Base as Join
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; SmashJoinIso)
import HopfInvariantOne.Serre.StrictSmashSquare as SmashSquare
import HopfInvariantOne.Geometry.PointedPushout as Pushout
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fibers

module Construction {ℓ : Level} (X Y : Pointed ℓ) {A B : Type ℓ}
  (f : typ X → A) (g : typ Y → B) where

  A∙ : Pointed ℓ
  A∙ = A , f (pt X)
  B∙ : Pointed ℓ
  B∙ = B , g (pt Y)

  f∙ : X →∙ A∙
  f∙ = f , refl

  g∙ : Y →∙ B∙
  g∙ = g , refl

  module S = SmashSquare.Construction {A = X} {B = Y} f g
  module U = Pushout.Universal S.vertical-before S.horizontal-before

  Ambient : Pointed ℓ
  Ambient = A∙ ⋀∙ B∙
  Latching : Pointed ℓ
  Latching = U.P

  attachment : Latching →∙ Ambient
  attachment = U.rec Ambient (S.horizontal-after , S.vertical-after , S.pointed-square)

  FiberF : Pointed ℓ
  FiberF = fiber∙ f∙
  FiberG : Pointed ℓ
  FiberG = fiber∙ g∙

  fiber-at : A → B → Type ℓ
  fiber-at a b = Σ[ z ∈ typ Latching ] (attachment .fst z ≡ PO.inr (a , b))

  left-point : (a : A) (b : B) → (Σ[ x ∈ typ X ] (f x ≡ a)) → fiber-at a b
  left-point a b (x , p) = PO.inl (PO.inr (x , b)) , λ i → PO.inr (p i , b)

  right-point : (a : A) (b : B) → (Σ[ y ∈ typ Y ] (g y ≡ b)) → fiber-at a b
  right-point a b (y , q) = PO.inr (PO.inr (a , y)) , λ i → PO.inr (a , q i)

  join-glue : (x : typ X) (y : typ Y) (a : A) (p : f x ≡ a) (b : B) (q : g y ≡ b)
    → left-point a b (x , p) ≡ right-point a b (y , q)
  join-glue x y a p b q = J2 {P = λ _ _ → B} {d = λ _ _ → g y}
    (λ a p b q → left-point a b (x , p) ≡ right-point a b (y , q))
    (ΣPathP (PO.push (PO.inr (x , y)) , refl)) p q

  join-glue-refl : (x : typ X) (y : typ Y)
    → join-glue x y (f x) refl (g y) refl
      ≡ ΣPathP (PO.push (PO.inr (x , y)) , refl)
  join-glue-refl x y = J2Refl {P = λ _ _ → B} {d = λ _ _ → g y}
    (λ a p b q → left-point a b (x , p) ≡ right-point a b (y , q))
    (ΣPathP (PO.push (PO.inr (x , y)) , refl))

  join-word : (x : typ X) (y : typ Y) (a : A) (p : f x ≡ a) (b : B) (q : g y ≡ b)
    → Path (typ Latching) (PO.inl (PO.inr (x , b))) (PO.inr (PO.inr (a , y)))
  join-word x y a p b q =
    (cong (λ b → PO.inl (PO.inr (x , b))) (sym q) ∙ PO.push (PO.inr (x , y)))
    ∙ cong (λ a → PO.inr (PO.inr (a , y))) p

  join-projection-word : (x : typ X) (y : typ Y) (a : A) (p : f x ≡ a) (b : B) (q : g y ≡ b)
    → cong fst (join-glue x y a p b q) ≡ join-word x y a p b q
  join-projection-word x y a p b q = J2 {P = λ _ _ → B} {d = λ _ _ → g y}
    (λ a p b q → cong fst (join-glue x y a p b q) ≡ join-word x y a p b q)
    (cong (cong fst) (join-glue-refl x y)
      ∙ lUnit (PO.push (PO.inr (x , y)))
      ∙ rUnit (refl ∙ PO.push (PO.inr (x , y)))) p q

  RebasedLatching : Pointed ℓ
  RebasedLatching = typ Latching , PO.inl (PO.inr (pt X , g (pt Y)))

  RebasedAmbient : Pointed ℓ
  RebasedAmbient = typ Ambient , PO.inr (f (pt X) , g (pt Y))

  rebased-attachment : RebasedLatching →∙ RebasedAmbient
  rebased-attachment = attachment .fst , refl

  join-to-rebased-fiber : Join.join∙ FiberF FiberG →∙ fiber∙ rebased-attachment
  join-to-rebased-fiber .fst (Join.inl x) = left-point (f (pt X)) (g (pt Y)) x
  join-to-rebased-fiber .fst (Join.inr y) = right-point (f (pt X)) (g (pt Y)) y
  join-to-rebased-fiber .fst (Join.push (x , p) (y , q) i) =
    join-glue x y (f (pt X)) p (g (pt Y)) q i
  join-to-rebased-fiber .snd = refl

  source-base : pt RebasedLatching ≡ pt Latching
  source-base i = PO.inl (PO.push (PO.inl (pt X)) (~ i))

  target-base : pt RebasedAmbient ≡ pt Ambient
  target-base i = PO.push (PO.inl (f (pt X))) (~ i)

  source-change : RebasedLatching →∙ Latching
  source-change = idfun _ , source-base

  target-change : RebasedAmbient →∙ Ambient
  target-change = idfun _ , target-base

  rebasing-square : target-change ∘∙ rebased-attachment ≡ attachment ∘∙ source-change
  rebasing-square = ΣPathP (refl , sym (lUnit target-base) ∙ rUnit target-base)

  module Rebase = Fibers.Square rebased-attachment attachment source-change target-change rebasing-square

  join-to-relative : Join.join∙ FiberF FiberG →∙ fiber∙ attachment
  join-to-relative = Rebase.on-fiber ∘∙ join-to-rebased-fiber

  projection-square : Fibers.projection attachment ∘∙ join-to-relative
    ≡ source-change ∘∙ (Fibers.projection rebased-attachment ∘∙ join-to-rebased-fiber)
  projection-square =
    sym (∘∙-assoc (Fibers.projection attachment) Rebase.on-fiber join-to-rebased-fiber)
    ∙ cong (_∘∙ join-to-rebased-fiber) Rebase.projection-square
    ∙ ∘∙-assoc source-change (Fibers.projection rebased-attachment) join-to-rebased-fiber

  projection-point : (z : typ (Join.join∙ FiberF FiberG))
    → join-to-relative .fst z .fst ≡ join-to-rebased-fiber .fst z .fst
  projection-point z = funExt⁻ (cong fst Rebase.projection-square) (join-to-rebased-fiber .fst z)

  suspension-smash-join : Susp∙ (FiberF ⋀ FiberG) ≃∙ Join.join∙ FiberF FiberG
  suspension-smash-join = isoToEquiv (SmashJoinIso {A = FiberF} {B = FiberG}) ,
    sym (Join.push (pt FiberF) (pt FiberG))

  suspension-smash-to-relative : Susp∙ (FiberF ⋀ FiberG) →∙ fiber∙ attachment
  suspension-smash-to-relative = join-to-relative ∘∙ ≃∙map suspension-smash-join
