{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuValue where

-- The two geometric tests and the cyclic target determine the exact
-- James image of every member of the Moore construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.TwoValues using (module Pair)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (twelve-five)
open import LowMooreMu using (Candidate; module Candidate)
open import NineGeometric using (U; target)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
import NineGeometric as Geo
import MuJamesTest
import MuDetection
import JamesTest

private
  module Involution (G : Group₀) (comm : Comm G) (e : GroupEquiv (ℤGroup/ 30) G) where
    module C = Chart 29 G e
    module M = GroupStr (snd G)
    t = pos 15 ℤ[ G ]· C.generator
    module P = Pair G t (sym (multiply G C.generator 2 15) ∙ C.period _)

    abstract
      unique : (x : fst G) → ¬ (x ≡ M.1g) → pos 2 ℤ[ G ]· x ≡ M.1g → x ≡ t
      unique x nz two = choose (P.times (fst (invEq (fst e) x)))
        (sym (homPresℤ· scale C.generator (pos (fst (invEq (fst e) x))))
          ∙ cong (fst scale) (C.generates x) ∙ cong (x M.·_)
             (multiply G x 7 2 ∙ cong (pos 7 ℤ[ G ]·_) two ∙ rUnitℤ· G (pos 7)) ∙ M.·IdR _)
        where
        choose : {v : fst G} → P.Either v → v ≡ x → x ≡ t
        choose (inl a) p = Empty.rec (nz (sym p ∙ a))
        choose (inr a) p = sym p ∙ a
        scale : GroupHom G G
        scale = Torsion.scale G comm 15

module On (h : JamesTest.James) (p : JamesTest.Agreement h) (c : Candidate) where
  open Geo.On h p using (H)
  private
    module F = MuJamesTest.On h p c
    module D = MuDetection.With (Candidate.coextension c) F.a F.fourth

  abstract
    detect : ¬ (fst H ∣ Candidate.μ₃ c ∣₂ ≡ 1π' 12)
    detect q = D.detects (F.reduce q)

    value : fst H ∣ Candidate.μ₃ c ∣₂ ≡ target
    value = Involution.unique U (π'-comm 10 {A = S₊∙ 5}) twelve-five (fst H ∣ Candidate.μ₃ c ∣₂) detect
      (sym (homPresℤ· H ∣ Candidate.μ₃ c ∣₂ (pos 2)) ∙ cong (fst H) (Candidate.twice c) ∙ IsGroupHom.pres1 (snd H))
