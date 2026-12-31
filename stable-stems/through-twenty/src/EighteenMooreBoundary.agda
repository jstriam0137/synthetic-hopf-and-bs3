{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenMooreBoundary where

-- A Moore extension of W₁₇ gives a half of W₁₇η² whose double
-- suspension lies in the image of right multiplication by η.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import SuspendedCofiber using (module Adjunction)
import MooreEtaHalf as Half

private module EighteenMooreImage where
  -- The suspended half factors through an η product on S¹⁹.
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
  open import SuspensionComposition using (module Along; iterate)
  open import MuProduct using (module Right)
  open import LowProducts using (η)
  import MooreUnitPair as P
  import EighteenMooreExtension as R
  import SuspendedExtensionFactor as Factor
  open ST using (∣_∣₂)
  open Adjunction

  open import EighteenMoorePinch using (module M; first; last; X; read; η₃₆; projected)

  private
    abstract
      high : (g : up 24 P.M →∙ X) → ∣ g ∘∙ up∙ 24 P.bottom ∣₂ ≡ 1π' 35 →
        (q : Half.Symbol.Right) → isInIm read ∣ g ∘∙ up∙ 24 (Half.candidate q) ∣₂
      high g p q = T.map give (Factor.At.factor P.degree 23 g p)
        where
        give : (Σ[ v ∈ (S₊∙ 36 →∙ X) ] ∣ v ∘∙ up∙ 24 P.top ∣₂ ≡ ∣ g ∣₂) →
          Σ[ u ∈ π' 36 X ] fst read u ≡ ∣ g ∘∙ up∙ 24 (Half.candidate q) ∣₂
        give (v , t) = ∣ v ∣₂ , sym
          (cong (ST.map (_∘∙ up∙ 24 (Half.candidate q))) (sym t)
            ∙ cong ∣_∣₂ (∘∙-assoc v (up∙ 24 P.top) (up∙ 24 (Half.candidate q)))
            ∙ cong (ST.map (v ∘∙_)) (projected q))

      restriction : (f : M.Ext) → ∣ up∙ 2 f ∘∙ up∙ 24 P.bottom ∣₂ ≡ fst first (M.restrict f)
      restriction f = sym (cong ∣_∣₂ (up∙-composition 2 f (up∙ 22 P.bottom)))
        ∙ sym (Along.computes 32 16 2 (f ∘∙ up∙ 22 P.bottom))

  abstract
    factors : (f : M.Ext) → isInKer first (M.restrict f) → (q : Half.Symbol.Right) →
      isInIm read (fst last (M.value f q))
    factors f p q = T.map (λ { (v , t) → v , t ∙ sym
      (Along.computes 34 16 2 (f ∘∙ up∙ 22 (Half.candidate q))
        ∙ cong ∣_∣₂ (up∙-composition 2 f (up∙ 22 (Half.candidate q)))) })
      (high (up∙ 2 f) (restriction f ∙ p) q)

open import Cubical.Data.Int.Base using (pos)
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
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import ReadSuspensions using (on-map)
import IndexedSuspensions as I
open import SuspensionComposition using (raise)
open import LowProducts using (η; η²; η·η; module ηη)
open import SuspensionComposition using (module Along)
open import EighteenUpperColumns using (A₁₇; module Seventeen; E₁₇)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
import BinaryWhiteheadColumn
import EighteenMoorePinch as Pinch
import EtaSuspensionMarks as Marks
import SquareOrder
import HopfKernel.Brunerie as Whitehead
import MooreUnitResult
module D = EighteenMooreImage
open ST using (∣_∣₂)
open IsGroupHom
open Adjunction using (up∙; up∙-composition)

module Q₁₇ = BinaryWhiteheadColumn.Column (second-stem 29) Seventeen.Current.attaching E₁₇
  Seventeen.Current.killed (Seventeen.Current.preimage (14 , refl) (13 , refl))

private
  module W = Whitehead.Critical 15 using (square; square-suspends-to-zero; w)

  abstract
    eta-iterates : (k j : ℕ) →
      I.Maps.pack (j + Stem.index 1 k) (j + suc (k + 1))
        (raise (Stem.index 1 k) (suc (k + 1)) j (η k)) ≡
      I.Maps.pack (Stem.index 1 (j + k)) (suc ((j + k) + 1)) (η (j + k))
    eta-iterates k zero = refl
    eta-iterates k (suc j) = cong I.Maps.step (eta-iterates k j)

    two : fst (fst (second-stem 29)) (1 , tt) ≡ ∣ η 30 ∘∙ η 31 ∣₂
    two = second-stem-at-one 29
      ∙ cong ∣_∣₂ (same 34 32 (η² 29) (Stem.suspend 2 (η² 0) 29) (Marks.square 29))
      ∙ sym (η·η 29)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 33 32 (ηη.left 29) (η 30) (Marks.left 29))
        (same 34 33 (ηη.right 29) (η 31) (Marks.right 29)))

    square : ∣ Pinch.M.β ∣₂ ≡ fst (fst (second-stem 29)) (1 , tt)
    square = cong ∣_∣₂ (up∙-composition 22 (η 8) (η 9))
      ∙ cong (ST.map (_∘∙ up∙ 22 (η 9))) (sym (Along.computes 11 10 22 (η 8))
        ∙ on-map 11 10 22 (η 8)
        ∙ cong ∣_∣₂ (I.Maps.unpack 33 32 (raise 11 10 22 (η 8)) (η 30) (eta-iterates 8 22)))
      ∙ cong (ST.map (η 30 ∘∙_)) (sym (Along.computes 12 11 22 (η 9))
        ∙ on-map 12 11 22 (η 9)
        ∙ cong ∣_∣₂ (I.Maps.unpack 34 33 (raise 12 11 22 (η 9)) (η 31) (eta-iterates 9 22))) ∙ sym two

    first : isInKer Pinch.first W.square
    first = cong (fst next) W.square-suspends-to-zero ∙ pres1 (snd next)
      where
      next : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 33 (S₊∙ 18)) (π'Gr 34 (S₊∙ 19))
      next = SuspensionComposition.iterate 33 17 1

    identify : (f : Pinch.M.Ext) → Pinch.M.restrict f ≡ W.square → (q : Half.Symbol.Right) →
      pos 2 ℤ[ A₁₇ ]· Pinch.M.value f q ≡ Q₁₇.w
    identify f p q = Pinch.M.double MooreUnitResult.shift f q
      ∙ cong (ST.map (_∘∙ Pinch.M.β)) p ∙ cong (ST.map (W.w ∘∙_)) square

abstract
  half : T.∥ Σ[ x ∈ fst A₁₇ ] (pos 2 ℤ[ A₁₇ ]· x ≡ Q₁₇.w) ×
    isInIm Pinch.read (fst Pinch.last x) ∥₁
  half = T.map2 (λ { (f , p) q → Pinch.M.value f q , identify f p q ,
    D.factors f (cong (fst Pinch.first) p ∙ first) q })
    (Pinch.M.extend W.w (SquareOrder.OddSquare.On.twice 14 128 refl)) Half.exists
