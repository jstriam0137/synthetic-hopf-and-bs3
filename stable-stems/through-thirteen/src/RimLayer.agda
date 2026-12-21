{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import SuspendedClasses using (pointed)
open import LowProducts using (η; ν)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple; pinchMultiple-class)
open import LowProducts using (twelve; η³≡12ν; module StableRight)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Third using (third-stem)
open import MuProduct using (module Triple)
import ChangCorrection as Rim
open import StemSeven.JamesEta using (module W₄)
import StemSeven.JamesSuspension as S

d = degree 6 4
r = pinchMultiple 3 (ν 2)
s = η 5 ∘∙ η 6
u = η 4 ∘∙ s
private
  p = StableRight.precompose 3 2 r (S₊∙ 7)
  X = π'Gr 6 (S₊∙ 7)
  A = π'Gr 9 (S₊∙ 7)
  h = third-stem 2

abstract
  cube : ∣ u ∣₂ ≡ pos 12 ℤ[ A ]· ∣ ν 2 ∣₂
  cube = cong ∣_∣₂ (sym (∘∙-assoc (η 4) (η 5) (η 6))) ∙
    Triple.suspend 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
      (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν) 2

  relation : ∣ d ∘∙ r ∣₂ ≡ ∣ u ∣₂
  relation = cong (fst p) (sym (pinchMultiple-class 6 4 (idfun∙ _))) ∙ homPresℤ· p ∣ idfun∙ (S₊∙ 7) ∣₂ (pos 4)
      ∙ cong (pos 4 ℤ[ A ]·_) (cong ∣_∣₂ (∘∙-idˡ r) ∙ sym (pinchMultiple-class 9 3 (ν 2)))
      ∙ sym (multiply A ∣ ν 2 ∣₂ 4 3) ∙ sym cube

  nonzero : ¬ (∣ u ∣₂ ≡ 1π' 10)
  nonzero q = snotz (cong fst (sym (retEq (fst h) (12 , tt))
    ∙ cong (invEq (fst h)) (twelve 2 ∙ sym cube ∙ q ∙ sym (IsGroupHom.pres1 (snd h)))
    ∙ retEq (fst h) (0 , tt)))

Rep = Σ[ a ∈ (S₊∙ 7 →∙ S₊∙ 4) ] ∣ a ∣₂ ≡ Rim.y

module At (v : Rep) where
  a = fst v

  abstract
    four : ∣ a ∘∙ d ∣₂ ≡ 1π' 7
    four = source-degree 6 4 a ∙ cong (pos 4 ℤ[ Rim.G ]·_) (snd v) ∙ Rim.four

    product : ∣ a ∘∙ η 4 ∣₂ ≡ ∣ W₄.w ∘∙ η 4 ∣₂
    product = sym (S.on-map a) ∙ cong (fst S.byEta) (snd v) ∙ Rim.by
