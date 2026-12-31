{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenEstimate where

-- The two surviving factors have filtrations two and seven.
-- A lift of the cone obstruction accounts for filtration six but
-- has zero image on the sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import BinaryTowerLES using (V)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; isPropImageBound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import TowerEstimate using (Separated)
open import StableProfiles
open import StableTower
import StableTimeline
import StableDivision
import TowerPrimary
import LayerOrder
import InvisibleAxis as Axis
import SixteenDifferential
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (X₀; module B₀; module C₀; module B₁; module C₁; module B₂; module B₃; module C₃; module B₄;
     module C₄; module B₅; module C₅; module B₆; module C₆; module B₇)
  module A = SixteenDifferential.Over t
  f₀ = idGroupHom {G = V 61 X₀}
  f₁ = B₀.proj 61
  f₂ = compGroupHom (B₁.proj 61) f₁
  f₃ = compGroupHom (B₂.proj 61) f₂
  f₄ = compGroupHom (B₃.proj 61) f₃
  f₅ = compGroupHom (B₄.proj 61) f₄
  f₆ = compGroupHom (B₅.proj 61) f₅
  f₇ = compGroupHom (B₆.proj 61) f₆
  f₈ = compGroupHom (B₇.proj 61) f₇
  private module L = C₆.Axis (5 , tt) using (r; kernel; dichotomy)

  abstract
    seventh-bound : Separated f₀ → ImageBound 2 (fst f₇)
    seventh-bound sep = TowerPrimary.count-at (StableTimeline.Suffix.tower₇ t) 59 (StableDivision.positive t 15 (4 , refl)) f₇
      (λ j → sep (compGroupHom j f₇))

    sixth-bound : Separated f₀ → A.M.Missing → ImageBound 2 (fst f₆)
    sixth-bound sep h = T.rec (isPropImageBound 2 (fst f₆))
      (λ { (v , e , nz) → Axis.At.remove (B₆.proj 61) f₆ L.r (L.kernel tt)
        v (cong (fst f₄) e ∙ pres1 (snd f₄)) (L.dichotomy v nz) (seventh-bound sep) }) (A.detect h)

    third-bound : Separated f₀ → A.M.Missing → ImageBound 2 (fst f₃)
    third-bound sep h = Axis.At.descend (B₃.proj 61) f₃ (C₃.all 61 tt)
      (Axis.At.descend (B₄.proj 61) f₄ (C₄.all 61 tt)
        (Axis.At.descend (B₅.proj 61) f₅ (C₅.all 61 tt) (sixth-bound sep h)))

    second-bound : Separated f₀ → A.M.Missing → ImageBound 4 (fst f₂)
    second-bound sep h = extension-from-lift f₂ (B₂.F.A→B 61) {m = 2} {n = 2}
      (fst (B₂.proj 61)) (λ l u → TowerPrimary.capacity (LayerOrder.At.bound P2 43 61) l
        (λ i → fst (B₂.F.A→B 61) (u i))) (B₂.F.Ker-A→B⊂Im-fib→A 61) (third-bound sep h)

    bound : Separated f₀ → A.M.Missing → Bound 4 (fst (V 61 X₀))
    bound sep h = Axis.At.descend (B₀.proj 61) f₀ (C₀.all 61 tt)
      (Axis.At.descend (B₁.proj 61) f₁ (C₁.all 61 tt) (second-bound sep h))
