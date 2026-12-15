{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthClassification where

-- The two axes are the Toda bracket ν̄ and the composite ση.
-- The equivalences use the previously constructed homomorphisms,
-- so their values on the marked generators are preserved.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (GroupStr)
import Cubical.HITs.SetTruncation as S
open import HopfLiftDesuspension using (suspend-composite-at)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupEquivDirProd; idGroupEquiv)
import Cubical.HITs.PropositionalTruncation as T
open import StableStems.Range using (module Stem)
open import SphereSections using (πˢ; sphere≤; from-base)
import StemSeven.RimRunJames as Pairs
import JamesTest as J
import BoundaryHalves as D
import ModTwoStem as M
import ColumnComparison as C
import LoopDetection
import StableProducts as Product
import EightDescent as Split
import EightProduct as Corrected
import SevenDescent as Seven
import CriticalSuspension as CS
import StemEightBound as B
open B public using (C₂; Klein; Cube; A₇; A₈; A₉; a₁; a₂; a₃)
import StemEight as E
open E public using (ν̄; ση; e₁; e₂)

module James (h : J.James) (p : J.Agreement h) where
  columns : M.Columns h
  columns A two = C.On.columns h p A two

  acyclic : LoopDetection.Mod 2 (M.On.G h p) 9
  acyclic = M.On.acyclic h p (M.compare h columns)

  halves : D.On.Halves h p
  halves = M.On.from-columns h p columns

abstract
  image : B.ImageTwo
  image = D.reduce (T.map (λ { (h , p) → h , p , James.halves h p }) Pairs.extension)

  bound : B.EightBound
  bound = B.reduce image

  complete : isEquiv (fst E.hom)
  complete = B.Nine.complete bound

  cone : E.UpperBound.Bound
  cone = fst B.cone-criterion bound

sixfold-image : GroupEquiv C₂ B.Image.group
sixfold-image = B.Image.chart image

stable : GroupEquiv Klein (Stem.G 8 0)
stable = (fst E.hom , complete) , snd E.hom

first : fst (fst stable) e₁ ≡ ν̄
first = E.first

second : fst (fst stable) e₂ ≡ ση
second = E.second

eighth-stem : (k : ℕ) → GroupEquiv Klein (Stem.G 8 k)
eighth-stem k = compGroupEquiv stable (Stem.stabilize 8 k)

eighth-stem-at-first : (k : ℕ) →
  fst (fst (eighth-stem k)) e₁ ≡ fst (fst (Stem.stabilize 8 k)) ν̄
eighth-stem-at-first = E.Sphere.on-first

eighth-stem-at-second : (k : ℕ) →
  fst (fst (eighth-stem k)) e₂ ≡ fst (fst (Stem.stabilize 8 k)) ση
eighth-stem-at-second = E.Sphere.on-second

spectrum : (k : ℕ) → GroupEquiv Klein (πˢ 8 (sphere≤ (k + 8)))
spectrum k = compGroupEquiv stable (from-base 8 k)

in-spectrum : fst (fst (spectrum 0)) e₂ ≡ Product.Eight.product Product.Eight.σ Product.Eight.η
in-spectrum = E.Product.on-second

-- At the last unstable sphere the new first axis is the Whitehead square.
seventeen-nine : GroupEquiv Cube A₉
seventeen-nine = (fst B.Nine.hom , B.Nine.unstable bound) , snd B.Nine.hom

square : fst (fst seventeen-nine) a₁ ≡ CS.Square.square
square = B.Nine.first

bracket : fst (fst seventeen-nine) a₂ ≡ CS.Lifts.ν̄
bracket = B.Nine.second

composite : fst (fst seventeen-nine) a₃ ≡ CS.Lifts.ση
composite = B.Nine.third

fifteen-seven : GroupEquiv Cube A₇
fifteen-seven = compGroupEquiv seventeen-nine (invGroupEquiv B.seven-nine)

sixteen-eight : GroupEquiv (DirProd Cube C₂) A₈
sixteen-eight = compGroupEquiv (GroupEquivDirProd fifteen-seven idGroupEquiv) B.eight-product

-- A convenient description of the first two axes on S⁷ is by their
-- images under the corrected double suspension. The third is σ′η₁₄.
corrected : (v : fst Cube) →
  fst (fst B.seven-nine) (fst (fst fifteen-seven) v) ≡ fst (fst seventeen-nine) v
corrected v = secEq (fst B.seven-nine) _

extra : fst (fst fifteen-seven) a₃ ≡ Seven.extra
extra = cong (invEq (fst B.seven-nine)) (composite
  ∙ sym (cong S.∣_∣₂ (suspend-composite-at 14 15 Split.σ₈ Split.η₁₅))
  ∙ sym Corrected.on-extra) ∙ retEq (fst B.seven-nine) Seven.extra

-- Three suspended axes and the octonionic Hopf map followed on
-- its source side by η₁₅.
suspended : (v : fst Cube) →
  fst (fst sixteen-eight) (v , GroupStr.1g (snd C₂)) ≡ fst B.E₇ (fst (fst fifteen-seven) v)
suspended v = Split.Product.first-axis _

hopf-axis : fst (fst sixteen-eight) (GroupStr.1g (snd Cube) , (1 , tt)) ≡ Split.ση₈
hopf-axis = cong (λ z → fst (fst B.eight-product) (z , (1 , tt)))
  (IsGroupHom.pres1 (snd fifteen-seven)) ∙ Split.Product.second-axis
