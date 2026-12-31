{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthWhitehead where

-- A Moore extension of the square of S¹³ gives a half of
-- [ι₁₃,η₁₃²] killed by double suspension. The first suspension
-- cannot kill it since that kernel has exponent two. Its image
-- is therefore the nonzero class [ι₁₄,η₁₄].

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import MooreEtaHalf as Half

private module Death where
  -- The twofold suspension factors through a class in π₂₈(S¹⁵)
  -- followed on the right by η. That group has odd order.

  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import LowProducts using (η)
  import MooreUnitPair as P

  private module Raise where
    -- An extension over the mod-two Moore space followed by the
    -- coextension of η halves the composite with η².
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import SuspendedCofiber using (module Adjunction; module On)
    open import SuspensionComposition using (module Degree)
    open import ThreeByThree using (Period)
    import LowMooreAdjoint as Single
    import MooreUnitAction as Action
    open ST using (∣_∣₂)
    open Adjunction

    module Into (Y : Pointed₀) where
      A = π'Gr 24 Y
      G = π'Gr 26 Y
      Ext = up 14 P.M →∙ Y
      β = up∙ 14 (η 8 ∘∙ η 9)

      restrict : Ext → fst A
      restrict f = ∣ f ∘∙ up∙ 14 P.bottom ∣₂

      value : Ext → Half.Symbol.Right → fst G
      value f q = ∣ f ∘∙ up∙ 14 (Half.candidate q) ∣₂

      private
        module C = On.At P.degree 14 Y
        abstract
          switch : (q : Half.Symbol.Right) →
            up∙ 13 P.switch ∘∙ up∙ 13 (Half.candidate q) ≡ up∙ 13 (P.bottom ∘∙ (η 8 ∘∙ η 9))
          switch q = sym (up∙-composition 13 P.switch (Half.candidate q))
            ∙ cong (up∙ 13) (∘∙-assoc (P.bottom ∘∙ η 8) P.top (Half.candidate q)
              ∙ cong ((P.bottom ∘∙ η 8) ∘∙_) (Half.top q) ∙ ∘∙-assoc P.bottom (η 8) (η 9))

      abstract
        extend : (x : S₊∙ 25 →∙ Y) → Period 2 A ∣ x ∣₂ → C.Extension x
        extend x p = C.extend x (cong (fst (π'∘∙Hom 24 x))
          (Degree.preserves 10 14 P.degree (pos 2) P.Base.mark)
          ∙ homPresℤ· (π'∘∙Hom 24 x) ∣ idfun∙ _ ∣₂ (pos 2)
          ∙ cong (pos 2 ℤ[ A ]·_) (cong ∣_∣₂ (∘∙-idˡ x)) ∙ p)

        double : P.Shift → (f : Ext) (q : Half.Symbol.Right) →
          pos 2 ℤ[ G ]· value f q ≡ ST.map (_∘∙ β) (restrict f)
        double shift f q = Half.Into.double Y 25 f (up∙ 13 (Half.candidate q)) (up∙ 13 P.switch)
            (Action.shifted shift 13 (Single.down f))
          ∙ cong ∣_∣₂ (cong (f ∘∙_) (cong Single.s (switch q) ∙ up∙-composition 14 P.bottom (η 8 ∘∙ η 9))
            ∙ sym (∘∙-assoc f (up∙ 14 P.bottom) β))

  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (send)
  open import StableStems.Range using (module Stem)
  open import SuspendedCofiber using (module Adjunction)
  open import SuspensionComposition using (module Along; iterate)
  open import ThirteenComplete using (stable)
  open import MuProduct using (module Right)
  import SuspendedExtensionFactor as Factor
  open ST using (∣_∣₂)
  open Adjunction

  module M = Raise.Into (S₊∙ 13)
  first = iterate 24 12 2
  last = iterate 26 12 2
  private
    X = S₊∙ 15
    module H = Right X 25

    abstract
      odd : (u : π' 28 X) → isInKer H.by-η u
      odd u = sym (snd (inverse 2 3 1 1 refl) (π'Gr 28 X) (fst H.by-η u) (H.twice u))
        ∙ cong (pos 1 ℤ[ π'Gr 28 X ]·_) (send {n = 3} H.by-η u (Chart.period 2 _ (stable 0) u))
        ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· (π'Gr 28 X) (pos 1)

      projected : (q : Half.Symbol.Right) →
        ∣ up∙ 16 P.top ∘∙ up∙ 16 (Half.candidate q) ∣₂ ≡ ∣ η 25 ∣₂
      projected q = cong ∣_∣₂ (sym (up∙-composition 16 P.top (Half.candidate q))
          ∙ cong (up∙ 16) (Half.top q))
        ∙ sym (Along.computes 12 11 16 (η 9))

      high : (g : up 16 P.M →∙ X) → ∣ g ∘∙ up∙ 16 P.bottom ∣₂ ≡ 1π' 27 →
        (q : Half.Symbol.Right) → ∣ g ∘∙ up∙ 16 (Half.candidate q) ∣₂ ≡ 1π' 29
      high g p q = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (ST.map (_∘∙ up∙ 16 (Half.candidate q))) (sym t)
        ∙ cong ∣_∣₂ (∘∙-assoc v (up∙ 16 P.top) (up∙ 16 (Half.candidate q)))
        ∙ cong (ST.map (v ∘∙_)) (projected q) ∙ odd ∣ v ∣₂ })
        (Factor.At.factor P.degree 15 g p)

      restriction : (f : M.Ext) → ∣ up∙ 2 f ∘∙ up∙ 16 P.bottom ∣₂ ≡ fst first (M.restrict f)
      restriction f = sym (cong ∣_∣₂ (up∙-composition 2 f (up∙ 14 P.bottom)))
        ∙ sym (Along.computes 24 12 2 (f ∘∙ up∙ 14 P.bottom))

  abstract
    dies : (f : M.Ext) → isInKer first (M.restrict f) → (q : Half.Symbol.Right) →
      isInKer last (M.value f q)
    dies f p q = Along.computes 26 12 2 (f ∘∙ up∙ 14 (Half.candidate q))
      ∙ cong ∣_∣₂ (up∙-composition 2 f (up∙ 14 (Half.candidate q)))
      ∙ high (up∙ 2 f) (restriction f ∙ p) q

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.Sum as Sum
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import IndexedSuspension using (same)
open import LowProducts using (η; η²; η·η; module ηη)
open import SuspendedCofiber using (module Adjunction)
open import SuspensionComposition using (module Along)
open import FourteenthCorrection using (A₁₃)
open import FourteenTopAxes
import EtaSuspensionMarks as Marks
import SquareOrder
import HopfKernel.Brunerie as Whitehead
import MooreUnitResult
open ST using (∣_∣₂)
open IsGroupHom
open Adjunction using (up∙; up∙-composition)

private
  module W = Whitehead.Critical 11
  module M = Death.M

  abstract
    two : fst (fst (second-stem 21)) (1 , tt) ≡ ∣ η 22 ∘∙ η 23 ∣₂
    two = second-stem-at-one 21
      ∙ cong ∣_∣₂ (same 26 24 (η² 21) (Stem.suspend 2 (η² 0) 21) (Marks.square 21))
      ∙ sym (η·η 21)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 25 24 (ηη.left 21) (η 22) (Marks.left 21))
        (same 26 25 (ηη.right 21) (η 23) (Marks.right 21)))

    square : ∣ M.β ∣₂ ≡ fst (fst (second-stem 21)) (1 , tt)
    square = cong ∣_∣₂ (up∙-composition 14 (η 8) (η 9))
      ∙ cong (ST.map (_∘∙ up∙ 14 (η 9))) (sym (Along.computes 11 10 14 (η 8)))
      ∙ cong (ST.map (η 22 ∘∙_)) (sym (Along.computes 12 11 14 (η 9))) ∙ sym two

    first : isInKer Death.first W.square
    first = cong (fst TwelfthNext) W.square-suspends-to-zero ∙ pres1 (snd TwelfthNext)
      where
      TwelfthNext : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 25 (S₊∙ 14)) (π'Gr 26 (S₊∙ 15))
      TwelfthNext = SuspensionComposition.iterate 25 13 1

    identify : (f : M.Ext) → M.restrict f ≡ W.square → (q : Half.Symbol.Right) →
      pos 2 ℤ[ A₁₃ ]· M.value f q ≡ Q₁₃.w
    identify f p q = M.double MooreUnitResult.shift f q
      ∙ cong (ST.map (_∘∙ M.β)) p ∙ cong (ST.map (W.w ∘∙_)) square

abstract
  half : T.∥ Σ[ x ∈ fst A₁₃ ] (pos 2 ℤ[ A₁₃ ]· x ≡ Q₁₃.w) × isInKer Death.last x ∥₁
  half = T.map2 (λ { (f , p) q → M.value f q , identify f p q ,
    Death.dies f (cong (fst Death.first) p ∙ first) q })
    (M.extend W.w (SquareOrder.OddSquare.On.twice 10 72 refl)) Half.exists

  next : ¬ (Q₁₃.w ≡ 1π' 27) → ¬ (Q₁₄.w ≡ 1π' 28)
  next l p = T.rec Empty.isProp⊥ (λ { (x , e , d) →
    T.rec Empty.isProp⊥ (λ s → l (sym e ∙ Q₁₃.two x (Sum.rec (λ u → u) (λ u → u ∙ p) s)))
      (Q₁₄.possible (fst E₁₃ x) d) }) half
