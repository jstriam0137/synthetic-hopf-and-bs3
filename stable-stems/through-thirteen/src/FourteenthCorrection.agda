{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthCorrection where

-- The James image on π₂₆(S¹²) consists exactly of the even
-- multiples of ν₂₁. Each can be realized by a class in the
-- suspension kernel, since a multiple of W₁₂ν₂₃ reads 2ν₂₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (ν; module StableRight)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Unit using (tt)
open import StemSeven.Cyclic120 using (module Chart)
open import TwelfthTen using ()
open TwelfthTen.Division
open import ThirteenColumns using () renaming (module W₁₁ to Eleven; module W₁₂ to Twelve)
open import ThirteenJames using () renaming (A₁₁ to Previous)
import ThirteenRelation as Relation
import ThirteenPresentation as P
import HopfKernel.Brunerie as Whitehead
import NineKernel
import SquareOrder
import TwelveHopf
open import JamesInvariant using (module James; module With)
open ST using (∣_∣₂)
open IsGroupHom using (pres1)

module Critical = James 9 19 (9 , refl) (8 , refl)
module J = James 9 22 (6 , refl) (5 , refl)
module Byν = With 9 19 (9 , refl) (8 , refl) (ν 15) (6 , refl) (5 , refl)
module D₁₂ = NineKernel.James.Degree 10 24
module C = Chart 23 J.Z (third-stem 16)
A₁₂ = J.Y
A₁₃ = π'Gr 26 (S₊∙ 13)
E₁₁ = J.E
E₁₂ = D₁₂.E
H₁₂ = J.H
wν : fst A₁₂
wν = ∣ Twelve.W.w ∘∙ ν 18 ∣₂
twice-ν : fst J.Z
twice-ν = pos 2 ℤ[ J.Z ]· C.generator

private
  module W = Whitehead.Critical 10
  obstruction = fst J.P C.generator

  abstract
    mark : obstruction ≡ fst P.up P.relation
    mark = cong (fst J.P) (third-stem-at-one 16) ∙ sym P.suspends

    nonzero : ¬ (obstruction ≡ 1π' 24)
    nonzero zero = Relation.live (sym (P.unique (1π' 22)
      (pres1 (snd P.up) ∙ sym zero ∙ mark ∙ P.suspends)))

    order : pos 2 ℤ[ Previous ]· obstruction ≡ 1π' 24
    order = cong (pos 2 ℤ[ Previous ]·_) mark
      ∙ sym (homPresℤ· P.up P.relation (pos 2))
      ∙ cong (fst P.up) P.twice ∙ pres1 (snd P.up)

  module O = Parity Previous obstruction nonzero order
  module X = Exchange W.E Critical.H
  module D = Exchange H₁₂ E₁₂
  id₂₁ = ∣ idfun∙ (S₊∙ 21) ∣₂
  twice-id = pos 2 ℤ[ Critical.Z ]· id₂₁
  by-ν₂₁ = StableRight.precompose 3 16 (ν 16) (S₊∙ 21)

  opaque
    -- Exactness gives a class over twice the identity. Subtract
    -- a suspension with the same suspension, using the eleventh stem.
    -- The result is a multiple of the critical Whitehead square.
    twice-identity : T.∥ Σ[ k ∈ ℤ ] k ℤ[ Critical.Z ]· fst Critical.H W.square ≡ twice-id ∥₁
    twice-identity = T.rec T.squash₁ (λ { (x , q) → T.rec T.squash₁ (λ { (u , z , p) →
      T.map (λ { (k , r) → k , sym (homPresℤ· Critical.H W.square k)
        ∙ cong (fst Critical.H) r ∙ p ∙ q }) (W.kernel→multiple u z) })
      (X.cover Critical.E TwelveHopf.double Critical.suspends x) })
      (Critical.exact-P twice-id (homPresℤ· Critical.P id₂₁ (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 20 (S₊∙ 11) ]·_) (cong ∣_∣₂ (∘∙-idˡ Eleven.W.w))
        ∙ SquareOrder.OddSquare.On.twice 8 50 refl))

    apply-ν : fst by-ν₂₁ twice-id ≡ twice-ν
    apply-ν = homPresℤ· by-ν₂₁ id₂₁ (pos 2) ∙ cong (pos 2 ℤ[ J.Z ]·_)
      (cong ∣_∣₂ (∘∙-idʳ (ν 16)) ∙ sym (third-stem-at-one 16))

opaque
  killed : isInKer E₁₂ wν
  killed = D₁₂.killed ∣ ν 18 ∣₂

  twice : T.∥ Σ[ k ∈ ℤ ] k ℤ[ J.Z ]· fst H₁₂ wν ≡ twice-ν ∥₁
  twice = T.map (λ { (k , q) → k ,
    cong {x = fst H₁₂ wν} {y = fst by-ν₂₁ (fst Critical.H W.square)} (k ℤ[ J.Z ]·_) (Byν.natural W.square)
    ∙ sym (homPresℤ· by-ν₂₁ (fst Critical.H W.square) k)
    ∙ cong {x = k ℤ[ Critical.Z ]· fst Critical.H W.square} {y = twice-id} (fst by-ν₂₁) q ∙ apply-ν }) twice-identity

  even : (x : fst A₁₂) → Σ[ k ∈ ℕ ] pos k ℤ[ J.Z ]· twice-ν ≡ fst H₁₂ x
  even x = k , sym (multiply J.Z C.generator k 2)
    ∙ cong (λ j → pos j ℤ[ J.Z ]· C.generator) (sym eq)
    ∙ C.generates y
    where
    y : fst J.Z
    y = fst H₁₂ x
    n : ℕ
    n = fst (invEq (fst (third-stem 16)) y)
    h : Σ[ k ∈ ℕ ] n ≡ k · 2
    h = O.halve n (sym (homPresℤ· J.P C.generator (pos n))
      ∙ cong (fst J.P) (C.generates y) ∙ J.killed x)
    k : ℕ
    k = fst h
    eq : n ≡ k · 2
    eq = snd h

  descend : (x : fst A₁₂) → isInIm (compGroupHom E₁₁ E₁₂) (fst E₁₂ x)
  descend x = T.rec T.squash₁ (λ { (k , q) →
    let m , p = even x
        u = k ℤ[ A₁₂ ]· wν
    in D.descend E₁₁ J.exact x (pos m ℤ[ A₁₂ ]· u)
      (homPresℤ· H₁₂ u (pos m) ∙ cong (pos m ℤ[ J.Z ]·_) (homPresℤ· H₁₂ wν k ∙ q) ∙ p)
      (homPresℤ· E₁₂ u (pos m) ∙ cong (pos m ℤ[ A₁₃ ]·_)
        (homPresℤ· E₁₂ wν k ∙ cong (k ℤ[ A₁₃ ]·_) killed ∙ rUnitℤ· A₁₃ k)
        ∙ rUnitℤ· A₁₃ (pos m)) }) twice
