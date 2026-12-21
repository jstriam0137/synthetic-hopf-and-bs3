{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesCube where

-- The lift of ν² in the second James stage, followed by ν,
-- gives a class with James invariant ν³. Its triple has the
-- same invariant and is stably zero.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open IsGroupHom
open S using (∣_∣₂)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; bot□)
open import LowProducts using (ν; ν²; ν·ν)
open import SevenFibreHopf using (module Adj)
open import SuspensionComposition using (iterate; module Post)
open import FiveFibre using (James; Agreement)
open import JamesEighteen using (source; H)
open import ThirteenFive using (stabilize)
import FiveCoextension
import StemSeven.JamesReading as J
import MuClassification as M
import MuProduct as Mu
import NineClassification as Nine
import SplitKernel
import LoopHopf
import NineKernel
import ThirteenRightNu as N

Y = π'Gr 17 (S₊∙ 9)
q : fst Y
q = ∣ suspMap 13 ν² ∘∙ ν 10 ∣₂

private
  module A = Adj (S₊∙ 4) 13
  module B = Adj (S₊∙ 8) 13
  module L = LoopHopf.Between (S₊∙ 4) (S₊∙ 8)
  module X = GroupStr (snd Y)
  σ = toSuspPointed (S₊∙ 8)
  R = iterate 17 8 2

  abstract
    stable : fst R q ≡ Mu.ν³
    stable = Post.natural 17 14 8 (suspMap 13 ν²) 2 ∣ ν 10 ∣₂
      ∙ cong (S.map (_∘∙ ν 12)) (sym (ν·ν 3))
      ∙ cong ∣_∣₂ (∘∙-assoc (ν 6) (ν 9) (ν 12))

    detects : (c : M.Candidate) → ¬ (Mu.ν³ ≡ 1π' 20)
    detects c p = let e = Nine.stable c in snotz (sym (cong (λ z → fst (fst z))
      (sym (retEq (fst e) (GroupStr.1g (snd SplitKernel.Cube)))
        ∙ cong (invEq (fst e)) (pres1 (snd e) ∙ sym p ∙ sym (Mu.cube-axis c))
        ∙ retEq (fst e) SplitKernel.a₁)))

abstract
  live : ¬ (q ≡ 1π' 18)
  live p = T.rec Empty.isProp⊥ (λ c → detects c (sym stable ∙ cong (fst R) p ∙ pres1 (snd R))) M.exists

  twice : q X.· q ≡ X.1g
  twice = cong (q X.·_) (sym (X.·IdR q)) ∙ NineKernel.two q

module At (h : James) (p : Agreement h) where
  private
    abstract
      hit : T.∥ Σ[ x ∈ π' 15 (S₊∙ 5) ] fst (L.H h 13) x ≡ ∣ suspMap 13 ν² ∣₂ ∥₁
      hit = T.map (λ { (v , t) → fst A.up ∣ J.read-word ∘∙ v ∣₂ ,
        cong (fst B.up) (cong (fst (π'∘∙Hom 13 h)) (Iso.ret (fst A.adj) ∣ J.read-word ∘∙ v ∣₂)
          ∙ cong ∣_∣₂ (sym (∘∙-assoc h J.read-word v) ∙ cong (_∘∙ v) p
            ∙ ∘∙-assoc σ J.collapse v ∙ cong (σ ∘∙_) t))
          ∙ cong ∣_∣₂ (sym (bot□ {A = S₊∙ 8} 13 ν²)) }) FiveCoextension.marked-lift

  open import Cubical.Data.Sigma using (_×_)
  abstract
    realize : T.∥ Σ[ x ∈ fst source ] (fst (H h) x ≡ q) × isInKer stabilize x ∥₁
    realize = T.map (λ { (v , t) → pos 3 ℤ[ source ]· fst N.pre v ,
      (homPresℤ· (H h) (fst N.pre v) (pos 3)
        ∙ cong (pos 3 ℤ[ Y ]·_) (L.Right.natural 16 13 (ν 9) h v ∙ cong (S.map (_∘∙ ν 10)) t)
        ∙ cong (q X.·_) (NineKernel.two q) ∙ X.·IdR q) ,
      homPresℤ· stabilize (fst N.pre v) (pos 3) ∙ N.killed v }) hit
