{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.RelativeProductAdjointComparison where

-- The actual suspension-adjoint of the projected relative cross product
-- equals the difference of the two actual arm nullhomotopies of the
-- corner composite. The four-edge expression is normalized using its
-- computed axis edges and the pointed pushout glue. No assertion of an
-- absolute additive splitting of the two arbitrary lifts is made.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙; rUnit; lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; ⋀→∙Homogeneous≡)
open import Cubical.HITs.Susp.Base using (Susp∙; merid)
open import Cubical.HITs.Susp.Properties using (fromSusp→toΩ)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout.Base as PO
import Cubical.HITs.Join.Base as Join
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fibers
import HopfInvariantOne.Serre.JoinSquareWord as Word
import HopfInvariantOne.Serre.JoinAxisAlgebra as Alg
import HopfInvariantOne.Serre.JoinArmAxes as Axes

private variable ℓ : Level

module Construction (X Y : Pointed ℓ) {A B : Type ℓ} (f : typ X → A) (g : typ Y → B) where
  module Axy = Axes.Construction X Y f g
  module V = Axy.V
  module N = Axy.N
  module J = Axy.J
  open Axy using (F; G; P; f₀; g₀; raw; edge; left-axis; right-axis; lbase; rbase; left-null; right-null)

  actual : Susp∙ (F ⋀ G) →∙ P
  actual = Fibers.projection J.attachment ∘∙ J.suspension-smash-to-relative

  simple-join : Join.join∙ F G →∙ P
  simple-join = raw , left-null f₀

  simply-suspended : Susp∙ (F ⋀ G) →∙ P
  simply-suspended = simple-join ∘∙ ≃∙map J.suspension-smash-join

  normalized-join : J.source-change ∘∙ (Fibers.projection J.rebased-attachment ∘∙ J.join-to-rebased-fiber)
    ≡ simple-join
  normalized-join = ΣPathP (refl ,
    cong (_∙ J.source-base) (sym (rUnit refl)) ∙ sym (lUnit J.source-base) ∙ rUnit J.source-base)

  actual-projection : actual ≡ simply-suspended
  actual-projection = sym (∘∙-assoc (Fibers.projection J.attachment)
      J.join-to-relative (≃∙map J.suspension-smash-join))
    ∙ cong (_∘∙ ≃∙map J.suspension-smash-join) (J.projection-square ∙ normalized-join)

  module On (x : typ F) (y : typ G) where
    module Vxy = V.On x y
    vertex : typ N.T
    vertex = PO.inr (x , y)
    c = left-null f₀
    d = right-null g₀
    a = left-null x
    b = right-null y

    four-edge : fromSusp→toΩ simply-suspended .fst vertex
      ≡ Word.word c (edge f₀ g₀) (edge x g₀) (edge x y) (edge f₀ y)
    four-edge = cong (λ p → sym (simply-suspended .snd) ∙∙ p ∙∙ simply-suspended .snd)
      (cong-∙ (simply-suspended .fst) (merid vertex) (sym (merid (pt N.T)))
        ∙ cong (_∙ edge f₀ g₀)
          (cong-∙∙ raw (sym (Join.push x g₀)) (Join.push x y) (sym (Join.push f₀ y))))

    three-edge : fromSusp→toΩ simply-suspended .fst vertex ≡ sym a ∙∙ edge x y ∙∙ b
    three-edge = four-edge
      ∙ (λ i → Word.word c (Axy.left-zero f₀ i) (Axy.left-zero x i) (edge x y) (Axy.right-zero y i))
      ∙ Word.axis-normalization c d a b (edge x y)

    first : Path (typ P) (PO.inl (PO.inr (x .fst , g (y .fst)))) (raw (Join.inl x))
    first = cong (λ b → PO.inl (PO.inr (x .fst , b))) (y .snd)
    middle : Path (typ P) (PO.inl (PO.inr (x .fst , g (y .fst))))
      (PO.inr (PO.inr (f (x .fst) , y .fst)))
    middle = PO.push (PO.inr (x .fst , y .fst))
    last : Path (typ P) (PO.inr (PO.inr (f (x .fst) , y .fst))) (raw (Join.inr y))
    last = cong (λ a → PO.inr (PO.inr (a , y .fst))) (x .snd)

    edge-traces : edge x y ≡ (sym first ∙ middle) ∙ last
    edge-traces = J.join-projection-word (x .fst) (y .fst) Axy.a₀ (x .snd) Axy.b₀ (y .snd)

    left-path : Vxy.left-path ≡ (first ∙ sym (left-axis x)) ∙ lbase
    left-path = cong (_∙ lbase) (cong-∙ (J.U.left .fst)
      (cong (λ b → PO.inr (x .fst , b)) (y .snd)) (sym (PO.push (PO.inl (x .fst)))))

    right-path : Vxy.right-path ≡ middle ∙ (last ∙ sym (right-axis y)) ∙ rbase
    right-path = cong (λ q → middle ∙ q ∙ rbase) (cong-∙ (J.U.right .fst)
      (cong (λ a → PO.inr (a , y .fst)) (x .snd)) (sym (PO.push (PO.inr (y .fst)))))

    comparison : fromSusp→toΩ simply-suspended .fst vertex ≡ N.comparison .fst vertex
    comparison = three-edge ∙ cong (λ t → sym a ∙∙ t ∙∙ b) edge-traces
      ∙ Alg.arm-loop-normal first middle last (sym (left-axis x)) (sym (right-axis y)) lbase rbase
      ∙ sym (λ i → sym (left-path i) ∙ right-path i)
      ∙ sym Vxy.comparison-computation

  abstract
    actual-adjoint-comparison : fromSusp→toΩ actual ≡ N.comparison
    actual-adjoint-comparison = cong fromSusp→toΩ actual-projection
      ∙ ⋀→∙Homogeneous≡ (isHomogeneousPath (typ P) refl) On.comparison
