{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthCircle where

-- The remaining five pairs of the long circle model after the bottom
-- two cells have been removed. The (16,17) pair uses a lift of 16ι₁₆.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEquiv; idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.NineRunExcision using (up; quotient; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.PairCollapse using (collapse)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import LongMoorePairs using (bottom)
open import TwelfthCellTest using (Clear; Cancel; move; carry)
open import TwelfthCellPairs using (S; module Pair; module Special)
import StemSeven.MiddleDegree as MD
import EnhancedDegrees as D
import LongMooreStages
import MooreIncidence as M
import CellExponent
import StemSeven.MooreCone as Cone

module On (s : Long) where
  open Long s
  open Enhanced e using (a₆; a₇; a₈; a₉; a₁₀; t; r₆; e₆; r₈; e₈)
  open LongMooreStages.On s using (module B; module A₇; module A₈; module A₉; module A₁₀; module A₁₁; module A₁₂; module A₁₃)
    renaming (module W to Previous)
  module U = Pair 0 (B.m₁₀ ∘ a₆) (A₇.map ∘ a₇) (bottom 0 B.g)
    using (Y; next; exponent; clear)
  module V = Pair 2 (A₈.map ∘ a₈) (A₉.map ∘ a₉) U.next
    using (Y; B; g; next; exponent; clear)
  module W = Special (A₁₀.map ∘ a₁₀) (A₁₁.map ∘ a₁₁) V.next
    using (clear)
  module Z = Pair 6 (A₁₂.map ∘ a₁₂) (A₁₃.map ∘ a₁₃) Previous.next
    using (Y; B; clear)

  X = S Z.B
  private
    module Lower = CellExponent.At {S₊∙ 10} 3 (up 5 B.g) (isConnectedSubtr 8 3 (sphereConnected 10))
      using (Y; connected; next; module Exact)
    module Bottom = Lower.Exact 14 9 7 refl (isConnectedSubtr 10 1 (sphereConnected 10)) Lower.connected refl
      using (bound)
    module Base = M.Pair.At 8 (up 4 B.g) 17 (0 , refl)
      using (lift-bottom)
    module Upper = CellExponent.At {S₊∙ 14} 7 (up 5 V.g) (isConnectedSubtr 8 7 (sphereConnected 14))
      using (module Exact; connected)
    module Middle = Upper.Exact 18 13 7 refl (isConnectedSubtr 14 1 (sphereConnected 14)) Upper.connected refl
      using (bound)
    module Four = MD.On t r₆ e₆ r₈ e₈
      using (degree₄)
    top₇ : (x : P.cofib a₆) → collapse (A₇.map x) ≡ collapse x
    top₇ (P.inl _) = refl
    top₇ (P.inr _) = refl
    top₇ (P.push z i) = refl

    top₉ : (x : P.cofib a₈) → collapse (A₉.map x) ≡ collapse x
    top₉ (P.inl _) = refl
    top₉ (P.inr _) = refl
    top₉ (P.push z i) = refl

    top₁₃ : (x : P.cofib a₁₂) → collapse (A₁₃.map x) ≡ collapse x
    top₁₃ (P.inl _) = refl
    top₁₃ (P.inr _) = refl
    top₁₃ (P.push z i) = refl

    abstract
      four-low : Exponent 8 (π'Gr 14 U.Y)
      four-low = subst (λ u → Exponent 8 (π'Gr 14 (P.cofib∙ (up 5 u))))
        (sym (funExt (top₇ ∘ a₇))) λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
          M.Pair.At.four 10 (up 4 (collapse ∘ a₇)) 13 (8 , refl) (7 , refl)
            (D.suspend-degree 5 6 4 (collapse ∘ a₇ , p) d) (D.second 8) x }) Four.degree₄

      four-high : Exponent 8 (π'Gr 18 U.Y)
      four-high = subst (λ u → Exponent 8 (π'Gr 18 (P.cofib∙ (up 5 u))))
        (sym (funExt (top₇ ∘ a₇))) λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
          M.Pair.At.four 10 (up 4 (collapse ∘ a₇)) 17 (4 , refl) (3 , refl)
            (D.suspend-degree 5 6 4 (collapse ∘ a₇ , p) d) (D.sixth 4) x }) Four.degree₄

      five-low : Exponent 2 (π'Gr 14 V.Y)
      five-low = subst (λ u → Exponent 2 (π'Gr 14 (P.cofib∙ (up 5 u))))
        (sym (funExt (top₉ ∘ a₉))) λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
          M.Pair.First.first 12 (up 4 (collapse ∘ a₉)) (12 , refl) (12 , refl) 4
            (D.suspend-degree 5 8 5 (collapse ∘ a₉ , p) d) (D.first 11) x }) (D.On.five e)

      seven-high : Exponent 2 (π'Gr 18 Z.Y)
      seven-high = subst (λ u → Exponent 2 (π'Gr 18 (P.cofib∙ (up 5 u))))
        (sym (funExt (top₁₃ ∘ a₁₃))) λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
          M.Pair.First.first 16 (up 4 (collapse ∘ a₁₃)) (16 , refl) (16 , refl) 6
            (D.suspend-degree 5 12 7 (collapse ∘ a₁₃ , p) d) (D.first 15) x }) pointed

      initial : Exponent 1 (π'Gr 14 (S B.U₁₀))
      initial = move-exp 14 1 (invEquiv (quotient 5 B.g (idEquiv _)))
        (isConnectedSubtr 2 3 (bottom 5 (up 5 B.g))) (pt Lower.Y)
        (Bottom.bound 1 1 (D.fifth 3) (D.fourth 5)) (pt (S B.U₁₀))

      first : Cancel → Clear (S₊∙ 10) → Exponent 2 (π'Gr 17 (S₊∙ 10)) → Clear (S B.U₁₀)
      first cancel lo eight = move {X = S B.U₁₀} {Y = Lower.Y}
        (invEquiv (quotient 5 B.g (idEquiv _))) (isConnectedSubtr 2 6 Lower.next)
        (carry cancel (Cone.On.bottom 9 (up 5 B.g)) 1 lo (Base.lift-bottom 2 (λ v _ → eight v)))

  abstract
    attaching : Exponent 16 (π'Gr 14 (S V.B))
    attaching = V.exponent 8 2 (U.exponent 1 8 initial four-low) five-low

    clear : Cancel → Clear (S₊∙ 10) → Clear (S₊∙ 16) → Exponent 2 (π'Gr 17 (S₊∙ 10)) → Clear X
    clear cancel lo hi eight = Z.clear cancel 1 (W.clear cancel attaching
      (V.clear cancel 0 (U.clear cancel 3 (first cancel lo eight) four-high)
        (Middle.bound 1 1 (D.fifth 7) (D.fourth 9))) hi (D.second 13)) seven-high
