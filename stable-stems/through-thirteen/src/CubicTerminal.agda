{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicTerminal where

-- The fibre of the word map in dimension eleven is free cyclic.
-- Translation by its marked generator changes the rank of the
-- terminal bracket by 3·30. Use the representative in [0,90).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemSeven.JamesBoundary using (read-third-null)
open import ThirdCyclic using (H; t; read; cyclic)
open import SevenFibreHopf using (module Adj)
open import ThirdSquare using (Good)
open import UnstableClient using (twelve-five)
open import CubicDegreeSystems using (γ; right; module At; module Descend)
import StemSeven.JamesReading as J
import CubicStableNull
import LiftDegreeNull
open ST using (∣_∣₂; ∥_∥₂)
open IsGroupHom

open import FreeCell using (axis; injective)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import RimInjection using (b)
import ThirdShuffle
import ThirdSquare
import CubicDegreeSystems as Degree
import Cubical.HITs.PropositionalTruncation as T

private
  module A = Adj (S₊∙ 4) 10
  B = π'Gr 10 (Ω (S₊∙ 5))

  opaque
    bound : (x : fst B) → pos 30 ℤ[ B ]· x ≡ 1π' 11
    bound x = isoFunInjective (fst A.adj) _ _ (homPresℤ· A.up x (pos 30)
      ∙ Chart.period 29 _ twelve-five (fst A.up x) ∙ sym (pres1 (snd A.up)))

    kill : (i : ℤ) → isInKer read (fst axis i)
    kill i = homPresℤ· read t i ∙ cong (i ℤ[ B ]·_) (cong ∣_∣₂ read-third-null)
      ∙ rUnitℤ· B i

    onto : isSurjective read
    onto = post-surjective 10 J.read-word J.M.read-connected

module Selected where
  module O = LiftDegreeNull.Over {n = 8} J.read-word onto axis injective kill
    (λ x p → Cubical.HITs.PropositionalTruncation.map
      (λ { (k , e) → k , sym e }) (cyclic x p)) 30 bound 3 89 refl

  module For (c : Good) where
    module V = At c
    module U = O.At V.y γ
    module S = CubicStableNull.Low c

    opaque
      terminal : ∥ V.U.LeftNull ∥₂
      terminal = U.select S.vanishes S.selected right

    System = V.System × V.U.LeftNull

    joint : ∥ System ∥₂
    joint = ST.rec ST.squash₂ (λ r → ST.map (r ,_) terminal) V.system

  System = Σ[ c ∈ Good ] For.System c

  open Descend ST.squash₂ (λ c → ST.map (c ,_) (For.joint c)) public
    renaming (chosen to system)

  -- Evaluate the terminal placement and the middle placement on
  -- this one component. The shuffle compares their sum.
  evaluate : ∥ System ∥₂ → fst H
  evaluate = ST.rec ST.squash₂ λ { (c , (p , q , r) , u) → At.U.value c (u , r) }

  outer : fst H
  outer = evaluate system

  middle : fst H
  middle = fst (π'∘∙Hom 10 b) Degree.Value.middle

  private
    module Y = GroupStr (snd H)

  abstract
    member : (c : Good) → At.U.Member c outer
    member c = subst (At.U.Member c) (sym (cong evaluate (computes c))) (at (For.joint c))
      where
      at : (w : ∥ For.System c ∥₂) → At.U.Member c (evaluate (ST.map (c ,_) w))
      at = ST.elim (λ _ → isProp→isSet T.squash₁) λ { ((p , q , r) , u) → T.∣ (u , r) , refl ∣₁ }

    shuffle : isInKer ThirdShuffle.precompose (outer Y.· middle)
    shuffle = T.rec (ST.squash₂ _ _) (λ c → ThirdShuffle.At.pre (At.y c)
      (outer , member c) (middle , At.on-stage c)) ThirdSquare.exists

open Selected public
