{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseLengthTwoAttachment where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.StaircaseLengthTwoCorners as Corner
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Nat

module At (grid : Stair.Grid ℓ-zero) (i j : ℕ) where
  private
    open Stair.Grid grid renaming (horizontal to h; vertical to v)
    module S = Stair.Construction grid using (Stair; first; tail; step-tail)
    module D = Down.Construction grid using (step; step-first; step-tail)
    module C = Corner.At grid i j using (horizontal; vertical; cocone; middle; module L)
    module N = Nat.Construction C.horizontal C.vertical using (post; rec-post; restrict; restrict-rec)
    bottom = S.Stair 0 i j
    a = D.step 0 i j
    b = D.step 1 i j
    m = a ∘∙ b
    i₁ = suc i
    j₁ = suc j
    first = S.first 2 i j
    last = S.tail 1 i j ∘∙ S.tail 0 i₁ j
    x = v i j ∘∙ v i j₁
    y = h i j ∘∙ h i₁ j
    native = N.post m C.cocone
    first-arm : native .fst ≡ x
    first-arm = ∘∙-assoc a b first ∙ cong (a ∘∙_) (D.step-first 1 i j)
      ∙ sym (∘∙-assoc a (S.first 1 i j) (v i j₁)) ∙ cong (_∘∙ v i j₁) (D.step-first 0 i j ∙ ∘∙-idʳ (v i j))
    last-arm : native .snd .fst ≡ y
    last-arm = ∘∙-assoc a b last ∙ cong (a ∘∙_) (sym (∘∙-assoc b (S.tail 1 i j) (S.tail 0 i₁ j))
      ∙ cong (_∘∙ S.tail 0 i₁ j) (D.step-tail 0 i j)
      ∙ ∘∙-assoc (S.tail 0 i j) (D.step 0 i₁ j) (S.tail 0 i₁ j)
      ∙ cong (S.tail 0 i j ∘∙_) (S.step-tail 0 i₁ j))
      ∙ sym (∘∙-assoc a (S.tail 0 i j) (h i₁ j)) ∙ cong (_∘∙ h i₁ j) (S.step-tail 0 i j)

    Edge : (u : Stair.Grid.D grid i (suc j₁) →∙ bottom) → (v : Stair.Grid.D grid (suc i₁) j →∙ bottom) → Type₀
    Edge u v = u ∘∙ C.horizontal ≡ v ∘∙ C.vertical
    transported = subst2 Edge first-arm last-arm (native .snd .snd)
    normalized : P.Cocone C.horizontal C.vertical bottom
    normalized = x , y , transported
    normal-path : native ≡ normalized
    normal-path i .fst = first-arm i
    normal-path i .snd .fst = last-arm i
    normal-path i .snd .snd = subst2-filler Edge first-arm last-arm (native .snd .snd) i

  -- Both arm values and the entire edge track of the normalized cocone
  -- are specified. Its edge is the image of the actual length-two
  -- staircase glue, transported along the two explicit vertex paths.
  projection = m
  head-projection : m ∘∙ first ≡ x
  head-projection = first-arm
  last-projection : m ∘∙ last ≡ y
  last-projection = last-arm
  attachment = C.L.rec bottom normalized
  abstract
    latching-square : attachment ≡ m ∘∙ C.middle
    latching-square = sym (cong (C.L.rec bottom) normal-path) ∙ N.rec-post m C.cocone
    glues : N.restrict bottom attachment ≡ normalized
    glues = N.restrict-rec bottom normalized
