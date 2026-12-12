{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedKanLineFiller where

-- The next cell may contain a chosen dependent path of lower program
-- fillers rather than congruence of one globally fixed translation.
-- This kernel consumes the resulting actual program line and its whole
-- normalized comparison square. The complete program filler is retained.
open import Cubical.Foundations.Prelude
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.NormalizedKan as Kan
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Fillers
import Hopf.Foundations.NormalizedKanCellRestrictionDataNaturality as Existing

private
  variable ℓX ℓS ℓT ℓB ℓD ℓE : Level

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module N = Kan.Structure unit constant
  module Prior = Existing.Structure unit constant

  comparison : {B : Type ℓB}
    (before : I → N.Map) (program : I → B) (interpret : B → N.Map)
    (lower : (i : I) → before i ≡ interpret (program i))
    {target : B} (tail : program i1 ≡ target)
    (filler : Fillers.Fillers (λ i → program i) tail)
    (local : before i1 ≡ interpret target)
    (movingTail : PathP (λ i → lower i1 i ≡ interpret target)
      local (cong interpret tail)) →
    PathP (λ i → lower i0 i ≡ interpret target)
      (N.concatenate (λ i → before i) local) (cong interpret (fst filler))
  comparison before program interpret lower {target = target}
    tail filler local movingTail i j = outS (N.compose
      {φ = i ∨ ~ i ∨ j ∨ ~ j}
      (λ k → λ { (i = i0) → middle i0 j
                 ; (i = i1) → Prior.congruenceFromFiller interpret filler (~ k) j
                 ; (j = i0) → lower i0 i
                 ; (j = i1) → interpret target })
      (inS (middle i j)))
    where
    middle : (i : I) → lower i0 i ≡ interpret target
    middle i = N.concatenate (λ k → lower k i) (movingTail i)

  -- Mapping the RETAINED program filler commutes with the entire square.
  -- No equation identifying a mapped chosen concatenation is needed.
  programNatural : {B : Type ℓB} {D : Type ℓD}
    (before : I → N.Map) (program : I → B) (g : B → D)
    (interpret : D → N.Map)
    (lower : (i : I) → before i ≡ interpret (g (program i)))
    {target : B} (tail : program i1 ≡ target)
    (filler : Fillers.Fillers (λ i → program i) tail)
    (local : before i1 ≡ interpret (g target))
    (movingTail : PathP (λ i → lower i1 i ≡ interpret (g target))
      local (cong (λ b → interpret (g b)) tail)) →
    comparison before program (λ b → interpret (g b)) lower
      tail filler local movingTail
    ≡ comparison before (λ i → g (program i)) interpret lower
        (cong g tail) (Fillers.mapFiller g filler) local movingTail
  programNatural before program g interpret lower tail filler local movingTail = refl

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {E : Type ℓE}
  (unit : X → S) (pre : S → T) (constant : X → E) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  module P = Kan.Precompose unit pre constant

  inputNatural : {B : Type ℓB}
    (before : I → Before.N.Map) (program : I → B)
    (interpret : B → Before.N.Map)
    (lower : (i : I) → before i ≡ interpret (program i))
    {target : B} (tail : program i1 ≡ target)
    (filler : Fillers.Fillers (λ i → program i) tail)
    (local : before i1 ≡ interpret target)
    (movingTail : PathP (λ i → lower i1 i ≡ interpret target)
      local (cong interpret tail)) (i j : I) →
    P.map (Before.comparison before program interpret lower tail filler local movingTail i j)
    ≡ After.comparison (λ k → P.map (before k)) program
      (λ b → P.map (interpret b)) (λ k → cong P.map (lower k))
      tail filler (cong P.map local) (λ k l → P.map (movingTail k l)) i j
  inputNatural before program interpret lower tail filler local movingTail i j = refl

  inputSquare : {B : Type ℓB}
    (before : I → Before.N.Map) (program : I → B)
    (interpret : B → Before.N.Map)
    (lower : (i : I) → before i ≡ interpret (program i))
    {target : B} (tail : program i1 ≡ target)
    (filler : Fillers.Fillers (λ i → program i) tail)
    (local : before i1 ≡ interpret target)
    (movingTail : PathP (λ i → lower i1 i ≡ interpret target)
      local (cong interpret tail)) →
    (λ i j → P.map (Before.comparison before program interpret lower
      tail filler local movingTail i j))
    ≡ After.comparison (λ k → P.map (before k)) program
      (λ b → P.map (interpret b)) (λ k → cong P.map (lower k))
      tail filler (cong P.map local) (λ k l → P.map (movingTail k l))
  inputSquare before program interpret lower tail filler local movingTail = refl
