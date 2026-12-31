{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicRow where

-- A system of two eleventh-stem classes and their four boundary
-- values, extracted from the repeated ternary word.

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import StableStems.Range using (module Stem)
open import CubicRowGeometry
import CubicRowHeads
import SeventhSigns

private module CubicRowSystem where
  import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Susp using (suspFun)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (-Π; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HigherStems.ScalarComposition using (degree)
  open import HigherStems.SuspendedDegree using (ordinary-degree-class)
  open import SuspendedClasses using (normalize)
  open import SuspensionComposition using (S; iterate; module Along)
  open import ThirdStageRaise using (step)
  open import BetaOne as B using (α₁)
  open import TodaRow using (Row)
  import TodaRowRealization
  import HigherStems.Toda as Toda
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    module A = GroupStr (snd (Stem.G 7 7))
    module B₁ = GroupStr (snd (Stem.G 7 10))
    module C = GroupStr (snd (Stem.G 7 13))
    E = iterate 22 15 3
    H = iterate 25 18 3

  module Signed (w : SeventhSigns.First.Signs) where
    open CubicRowHeads.Follow w
    module Choices (s : Scalar) (root : ∣ For.U s ∣₂ ≡ Left.α) where
      open For s
      abstract
        second : ∣ V ∣₂ ≡ Middle.α
        second = cong ∣_∣₂ (normalize 24 (-Π (Along.ordinary 15 8 9 s)))
          ∙ presinv (snd (suspMapπ'Hom {A = S 17} 24)) ∣ Along.ordinary 15 8 9 s ∣₂
          ∙ cong B₁.inv
            (cong (fst (suspMapπ'Hom {A = S 17} 24)) (sym (Along.computes 22 15 2 U)) ∙ cong (fst E) root)
          ∙ sym link7

        third : ∣ W ∣₂ ≡ Right.α
        third = sym (Along.computes 22 15 6 U) ∙ cong (fst (iterate 22 15 6)) root
          ∙ sym (GroupTheory.invInv (Stem.G 7 13) _)
          ∙ cong C.inv (sym (presinv (snd H) (fst E Left.α)) ∙ cong (fst H) (sym link7))
          ∙ sym link10

      module At (x : Left.P.Vary g) (y : Right.P.Vary (α₁ 20)) where
        module X = Left.P.Vary x using (l; r; t)
        module Y = Right.P.Vary y using (l; r; t)
        module Row₀ = TodaRowRealization.Make d f g e (α₁ 17) (α₁ 20) (degree 27 3)
          X.t X.l X.r Y.t Y.l Y.r using (module L; module R; module U; module V; module W; line)
        open Row₀ using ()
        abstract
          l₀ : ∣ Row₀.L.r ∣₂ ≡ ∣ L ∣₂
          l₀ = LeftExact.positive x ∙ cong A.inv (sym root)
          u₀ : ∣ -Π Row₀.U.r ∣₂ ≡ ∣ U ∣₂
          u₀ = cong A.inv (LeftExact.negative x) ∙ GroupTheory.invInv (Stem.G 7 7) _ ∙ sym root
          v₀ : ∣ Row₀.V.r ∣₂ ≡ ∣ V ∣₂
          v₀ = MiddleExact.middle (Toda.Bracket.from-choices g e (α₁ 17) (X.r , Y.t)) ∙ sym second
          w₀ : ∣ -Π Row₀.W.r ∣₂ ≡ ∣ W ∣₂
          w₀ = cong C.inv (RightExact.positive y) ∙ GroupTheory.invInv (Stem.G 7 13) _ ∙ sym third
          r₀ : ∣ Row₀.R.r ∣₂ ≡ ∣ R ∣₂
          r₀ = RightExact.negative y ∙ cong C.inv (sym third)

          combine-row :
            suspFun (fst e) ≡ fst h → suspFun (fst (α₁ 17)) ≡ fst k →
            suspFun (fst (α₁ 20)) ≡ fst q → suspFun (fst (degree 27 3)) ≡ fst p →
            fst Row₀.L.r ≡ fst L → fst (-Π Row₀.U.r) ≡ fst U → fst Row₀.V.r ≡ fst V →
            fst (-Π Row₀.W.r) ≡ fst W → fst Row₀.R.r ≡ fst R →
            Test.Rows L R
          combine-row a b c a' b' c' l r t = transport (λ i →
            Row (fst d) (fst f) (fst g) (fst e) (a i) (b i) (c i) (a' i)
              (b' i) (c' i) (l i) (r i) (t i)) Row₀.line

          row : T.∥ Test.Rows L R ∥₁
          row = T.rec3 T.squash₁ (λ a b c →
            T.rec3 T.squash₁ (λ a' b' c' →
              T.rec3 T.squash₁ (λ l r t → T.∣ combine-row a b c a' b' c' l r t ∣₁)
                (free v₀) (free w₀) (free r₀))
              (free (ordinary-degree-class 27 3)) (free l₀) (free u₀))
            (free (ordinary-degree-class 21 3)) (free (step 17)) (free (step 20))

      abstract
        obtain : T.∥ Test.Rows L R ∥₁
        obtain = T.rec2 T.squash₁ At.row LeftExact.choose RightExact.choose

    abstract
      lift-scalar : T.∥ Σ[ s ∈ Scalar ] ∣ For.U s ∣₂ ≡ Left.α ∥₁
      lift-scalar = get (invEq D Left.α) (secEq D Left.α)
        where
        D : fst (Stem.G 7 0) Cubical.Foundations.Equiv.≃ fst (Stem.G 7 7)
        D = fst (Stem.stabilize 7 7)
        get : (z : fst (Stem.G 7 0)) → fst D z ≡ Left.α →
          T.∥ Σ[ s ∈ Scalar ] ∣ For.U s ∣₂ ≡ Left.α ∥₁
        get = ST.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁))
          λ s p → T.∣ s , sym (Along.computes 15 8 7 s) ∙ p ∣₁

open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π')
open import ThreeByThree using (Period)
import CubicRowConditions

record Diagram : Type₀ where
  field
    s : Scalar
  open For s public
  field
    first : Period 3 (Stem.G 7 7) ∣ U ∣₂
    live : ¬ (∣ U ∣₂ ≡ 1π' 23)
    last : Period 3 (Stem.G 7 13) ∣ W ∣₂
    values : Test.Output

private
  module At (w : SeventhSigns.First.Signs) where
    module M = CubicRowHeads.Follow w using (module Left; module LeftExact; module RightExact)
    module S = CubicRowSystem.Signed w using (module Choices; lift-scalar)

    module Given (s : Scalar) (root : ∣ For.U s ∣₂ ≡ M.Left.α) where
      open For s
      module C = S.Choices s root using (obtain; third)
      x = subst (Period 3 (Stem.G 7 7)) (sym root) M.LeftExact.three
      y = subst (Period 3 (Stem.G 7 13)) (sym C.third) M.RightExact.three
      config = CubicRowConditions.Apply.complete s x y

      abstract
        obtain : T.∥ Diagram ∥₁
        obtain = T.rec2 T.squash₁ (λ i j → T.map
          (λ u → record { s = s ; first = x ; live = λ z → M.LeftExact.nonzero (sym root ∙ z)
                        ; last = y ; values = u }) (Test.With.obtain config i j))
          actual C.obtain

    abstract
      make : T.∥ Diagram ∥₁
      make = T.rec T.squash₁ (λ { (s , p) → Given.obtain s p }) S.lift-scalar

abstract
  row : T.∥ Diagram ∥₁
  row = T.rec T.squash₁ At.make SeventhSigns.first
