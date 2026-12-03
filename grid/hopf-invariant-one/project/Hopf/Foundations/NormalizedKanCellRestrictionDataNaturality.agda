{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedKanCellRestrictionDataNaturality where

-- The cell comparison is parameterized by a complete program filler.
-- Applying the actual lifted congruence path gives its whole program-map
-- naturality square, with the prescribed top path and all unit faces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
import Hopf.Foundations.NormalizedKan as Kan
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Fillers
import Hopf.Foundations.NormalizedKanCellComparison as Cell

private
  variable ℓX ℓS ℓA ℓB ℓC ℓE : Level

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module N = Kan.Structure unit constant
  module C = Cell.Structure unit constant

  congruenceFillFromFiller : {A : Type ℓA} (interpret : A → N.Map)
    {a b c : A} {p : a ≡ b} {q : b ≡ c} (filler : Fillers.Fillers p q) →
    I → I → I → N.Map
  congruenceFillFromFiller interpret {a = a} {p = p} {q = q} filler k j i =
    outS (N.fillMap {φ = j ∨ ~ j ∨ i ∨ ~ i}
      (λ l → λ { (j = i0) → interpret (snd filler l i)
                 ; (j = i1) → N.concatenateFill (cong interpret p) (cong interpret q) l i
                 ; (i = i0) → interpret a
                 ; (i = i1) → interpret (q l) })
      (inS (interpret (p i))) k)

  congruenceFromFiller : {A : Type ℓA} (interpret : A → N.Map)
    {a b c : A} {p : a ≡ b} {q : b ≡ c} (filler : Fillers.Fillers p q) →
    cong interpret (fst filler) ≡ N.concatenate (cong interpret p) (cong interpret q)
  congruenceFromFiller interpret filler j i = congruenceFillFromFiller interpret filler i1 j i

  comparisonWithFiller : {A : Type ℓA} {B : Type ℓB}
    (before : A → N.Map) (interpret : B → N.Map) (program : A → B)
    (lower : (a : A) → before a ≡ interpret (program a))
    {a b : A} {c : B} (path : a ≡ b) (tail : program b ≡ c)
    (filler : Fillers.Fillers (cong program path) tail)
    (local : before b ≡ interpret c)
    (movingTail : PathP (λ i → lower b i ≡ interpret c) local (cong interpret tail)) →
    PathP (λ i → lower a i ≡ interpret c)
      (N.concatenate (cong before path) local) (cong interpret (fst filler))
  comparisonWithFiller before interpret program lower {a = a} {c = c}
    path tail filler local movingTail i j = outS (N.compose
      {φ = i ∨ ~ i ∨ j ∨ ~ j}
      (λ k → λ { (i = i0) → middle i0 j
                 ; (i = i1) → congruenceFromFiller interpret filler (~ k) j
                 ; (j = i0) → lower a i
                 ; (j = i1) → interpret c })
      (inS (middle i j)))
    where
    middle : (i : I) → lower a i ≡ interpret c
    middle i = N.concatenate (λ k → lower (path k) i) (movingTail i)

  abstract
    programMapSquare : {A : Type ℓA} {B : Type ℓB} {D : Type ℓC}
      (before : A → N.Map) (g : B → D) (interpret : D → N.Map) (program : A → B)
      (lower : (a : A) → before a ≡ interpret (g (program a)))
      {a b : A} {c : B} (path : a ≡ b) (tail : program b ≡ c)
      (local : before b ≡ interpret (g c))
      (movingTail : PathP (λ i → lower b i ≡ interpret (g c))
        local (cong (λ b → interpret (g b)) tail)) →
      PathP (λ k → PathP (λ i → lower a i ≡ interpret (g c))
        (N.concatenate (cong before path) local)
        (cong interpret (cong-∙ g (cong program path) tail k)))
        (C.comparison before (λ b → interpret (g b)) program lower path tail local movingTail)
        (C.comparison before interpret (λ a → g (program a)) lower
          path (cong g tail) local movingTail)
    programMapSquare before g interpret program lower path tail local movingTail k =
      comparisonWithFiller before interpret (λ a → g (program a)) lower
        path (cong g tail) (Fillers.ordinaryLift g (cong program path) tail k)
        local movingTail
