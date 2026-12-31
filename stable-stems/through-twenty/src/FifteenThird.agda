{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenThird where

-- The full 3-primary subgroup of π₁₈(S³) is cyclic of order three.
-- Its marked generator maps to the triple of the order-nine class
-- on S⁷ under any normalized third James invariant.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import PrimeTransfer using (Reduced)

private module ThirdCubicInputs where
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import RelativeMultiple using (Killed)
  open import ThirdCubicInvariant using (James; Agreement)
  open import ThirdCubicBottom using (H)
  open import ThirdCubicRegular using (Five; Upper)

  private module ThirdCubicMarked where
    -- A choice of the normalized third James invariant suffices to
    -- specify the ternary generator. Uniqueness of its order-three lift
    -- removes the choices used in the fibre comparison.
    open import Cubical.Foundations.Pointed
    import Cubical.Data.Empty as Empty
    open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import ThreeByThree using (Period)
    open import ChosenCharts using (C)
    open import ThirdCubicBridge using (Bridge; Extended; extended)
    open import ThirdCubicDescent using (Charts; module Given; module Three)
    open import ThirdCubicValue using (Element)
    open import ThirdCubicLine using (G; B; comm; module Primary; module Data)
    import CyclicPrimaryImage as Image

    module With (c : Charts) (m : Element) (five : Killed 2 Five) (upper : Killed 6 Upper)
      (nineteen : isContr (π' 19 (S₊∙ 7))) where
      module M = Data c m five upper nineteen
      module A = Given c
      module At (full : ¬ Period 3 H M.start) (h : James) (a : Agreement h) where
        read = compGroupHom (Three.down 16) (π'∘∙Hom 16 h)
        target = pos 3 ℤ[ B ]· M.t
        Witness = Σ[ x ∈ fst G ] Period 3 G x × (fst read x ≡ target)
        private
          module P = GroupStr (snd G)
          module Q = GroupStr (snd B)
          module R (e : Extended h) (u : S₊∙ 5 →∙ Bridge.X (Extended.basic e))
            (p : fst (A.At.g h (Extended.basic e)) S.∣ u ∣₂ ≡ A.α) = M.At full h e u p

          abstract
            use : {D : Type₀} → isProp D →
              ((e : Extended h) (u : S₊∙ 5 →∙ Bridge.X (Extended.basic e)) →
                fst (A.At.g h (Extended.basic e)) S.∣ u ∣₂ ≡ A.α → D) → D
            use {D} prop f = T.rec prop go (extended h a)
              where
              go : (e : Extended h) → D
              go e = T.rec prop (λ { (v , t) → take v t }) (Bridge.onto (Extended.basic e) A.α)
                where
                take : (v : π' 5 (Bridge.X (Extended.basic e))) →
                  fst (A.At.g h (Extended.basic e)) v ≡ A.α → D
                take = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → prop)) (f e)

            unique : isProp Witness
            unique (x , t , p) (y , r , q) = Σ≡Prop (λ _ → isProp× (P.is-set _ _) (Q.is-set _ _))
              (use (P.is-set _ _) (λ e u z → R.unique-lift e u z {x} {y} t r (p ∙ sym q)))

            marked : Witness
            marked = use unique (λ e u z → R.α e u z , R.period e u z , R.mark e u z)

        α = fst marked
        period = fst (snd marked)
        mark = snd (snd marked)
        abstract
          nonzero : ¬ (α ≡ 1π' 18)
          nonzero p = use Empty.isProp⊥ λ e u z →
            R.nonzero e u z (cong fst (unique (R.α e u z , R.period e u z , R.mark e u z) marked) ∙ p)

          reduced : Reduced 3 G
          reduced x p = use (P.is-set _ _) (λ e u z → R.reduced e u z x p)

          generates : (x : fst G) → Period 3 G x → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ G ]· α ≡ x ∥₁
          generates x p = use {D = T.∥ Span α ∥₁} T.squash₁ λ e u z →
            T.∣ subst Span (cong fst (unique (R.α e u z , R.period e u z , R.mark e u z) marked))
              (R.generates e u z x p) ∣₁
            where
            Span : fst G → Type
            Span v = Σ[ n ∈ ℕ ] pos n ℤ[ G ]· v ≡ x

        module Axis = Image.Three G comm α period nonzero
        chart : GroupEquiv (C 3) Primary.group
        chart = Axis.chart generates

  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ChosenCharts using (C; _⊕_)
  open import ThreeByThree using (Period)
  open import ThirdCubicDescent using (Charts)
  open import ThirdCubicValue using (Element; module Seven; E²)
  open import ThirdCubicLine using (G; module Primary)

  open import PeriodCharts using (along; period)

  private
    abstract
      all-two : Killed 2 (C 2 ⊕ C 2 ⊕ C 2)
      all-two (x , y , z) = ≡-× (period 1 1 x) (≡-× (period 1 1 y) (period 1 1 z))

      all-six : Killed 6 ((C 3 ⊕ C 2) ⊕ C 2)
      all-six ((x , y) , z) = ≡-× (≡-× (period 2 2 x) (period 1 3 y)) (period 1 3 z)

      full : (e : GroupEquiv (C 9) Seven.K.group) (t : fst H) →
        fst (fst (fst e) (1 , tt)) ≡ t → ¬ Period 3 H t
      full e t p q = snotz (Chart.detect 8 _ e 3 (kerGroup≡ Seven.K.scale
        (homPresℤ· Seven.include (Chart.generator 8 _ e) (pos 3)
          ∙ cong (pos 3 ℤ[ H ]·_) p ∙ q)))

  module Given (c : Charts)
    (low : T.∥ GroupEquiv (C 2 ⊕ C 2 ⊕ C 2) Five ∥₁)
    (upper : GroupEquiv ((C 3 ⊕ C 2) ⊕ C 2) Upper)
    (nineteen : isContr (π' 19 (S₊∙ 7))) where
    private
      abstract
        two : Killed 2 Five
        two x = T.rec (S.squash₂ _ _) (λ e → along 2 e all-two x) low

    module At (m : Element) (e : GroupEquiv (C 9) Seven.K.group)
      (p : fst (fst (fst e) (1 , tt)) ≡ fst E² (Element.ζ m)) (h : James) (a : Agreement h) =
      ThirdCubicMarked.With.At c m two (along 6 upper all-six) nineteen (full e _ p) h a

open import ChosenCharts using (C)
open import ThirdCubicLine public using (G; comm; module Primary)
open import ThirdCubicInvariant using (James; Agreement; exists)
open ThirdCubicInputs using (module Given)
open import ThirdCubicImage using (charts)
open import FourteenThirdComplete using (element)
open import ElevenThreePrimary using (Root; roots; module OnSeven)
import TwelfthIntegral
import TwelfthFiveChart
import ThirteenBottomComplete

private
  module A = Given charts TwelfthFiveChart.five ThirteenBottomComplete.eighteen-five TwelfthIntegral.seven

module Mark (w : Root) (h : James) (a : Agreement h) =
  A.At (element w) (OnSeven.marked w) (OnSeven.one w) h a

abstract
  reduced : Reduced 3 G
  reduced x p = T.rec (S.squash₂ _ _) (λ w → T.rec (S.squash₂ _ _)
    (λ { (h , a) → Mark.reduced w h a x p }) exists) roots

  chart : T.∥ GroupEquiv (C 3) Primary.group ∥₁
  chart = T.map2 (λ w → λ { (h , a) → Mark.chart w h a }) roots exists
