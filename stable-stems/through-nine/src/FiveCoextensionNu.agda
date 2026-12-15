{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveCoextensionNu where

-- For ν₆ν₉, every postcomposition to S³ is killed by two via
-- π₁₂(S⁶) and by three via π₉(S³). This takes care of the
-- suspended coordinate in the quaternionic splitting.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.JamesJoin using (up)
open import StemSeven.FourthStem using (q; chart)
import StemSeven.JamesSuspension as S
import StemSeven.Cyclic120 as Cyclic
import StemSeven.EtaPre as Pre
import ConventionalSquare as Mark
open import UnstableClient using (nine-three; twelve-six)
open import FiveCoextensionSquare using (module Test; module W)

private
  open IsGroupHom
  A = π'Gr 11 (S₊∙ 3)
  B = π'Gr 11 (S₊∙ 6)
  V = π'Gr 8 (S₊∙ 3)
  T = π'Gr 12 (S₊∙ 4)
  module K = GroupStr (snd A)
  module Two = Cyclic.Chart 1 B twelve-six
  module Three = Cyclic.Chart 2 V nine-three

module For (f : S₊ 8 → S₊ 5) where
  β : S₊∙ 12 →∙ S₊∙ 6
  β = up 1 f ∘ up 4 f , refl

  a : S₊∙ 13 →∙ S₊∙ 7
  a = suspMap 11 β

  private
    u : S₊∙ 9 →∙ S₊∙ 6
    u = up 1 f , refl
    v : S₊∙ 11 →∙ S₊∙ 8
    v = up 3 f , refl
    by-v = Pre.With.At.by v (S₊∙ 3)
    by-β = Pre.With.At.by β (S₊∙ 4)

    written : β ≡ u ∘∙ suspMap 10 v
    written = ΣPathP (refl , rUnit refl) ∙ cong (u ∘∙_) (Pre.With.to-normal v)

    zero : (z : S₊∙ 6 →∙ S₊∙ 3) → ST.∣ z ∘∙ β ∣₂ ≡ 1π' 12
    zero z = sym (K.·IdR x) ∙ cong (x K.·_) (sym twice) ∙ thrice
      where
      post = π'∘∙Hom 11 z
      x = ST.∣ z ∘∙ β ∣₂
      y = ST.∣ z ∘∙ u ∣₂
      twice : pos 2 ℤ[ A ]· x ≡ K.1g
      twice = sym (homPresℤ· post ST.∣ β ∣₂ (pos 2))
        ∙ cong (fst post) (Two.period ST.∣ β ∣₂) ∙ pres1 (snd post)
      thrice : pos 3 ℤ[ A ]· x ≡ K.1g
      thrice = cong (pos 3 ℤ[ A ]·_) (cong ST.∣_∣₂
          (cong (z ∘∙_) written ∙ sym (∘∙-assoc z u (suspMap 10 v))))
        ∙ sym (homPresℤ· by-v y (pos 3))
        ∙ cong (fst by-v) (Three.period y) ∙ pres1 (snd by-v)

    on-susp : (x : π' 6 (S₊∙ 3)) → isInKer by-β (fst S.first x)
    on-susp = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
      cong ST.∣_∣₂ (sym (suspend-composite-at 5 11 z β))
        ∙ cong (fst E) (zero z) ∙ pres1 (snd E)
      where E = suspMapπ'Hom {A = S₊∙ 3} 11

    twice-q : pos 2 ℤ[ T ]· fst by-β ST.∣ q ∣₂ ≡ 1π' 13
    twice-q = sym (homPresℤ· post ST.∣ a ∣₂ (pos 2))
      ∙ cong (fst post) (sym (homPresℤ· E ST.∣ β ∣₂ (pos 2))
        ∙ cong (fst E) (Two.period ST.∣ β ∣₂) ∙ pres1 (snd E)) ∙ pres1 (snd post)
      where
      E = suspMapπ'Hom {A = S₊∙ 6} 11
      post = π'∘∙Hom 12 q

  abstract
    null : ST.∣ W.w ∘∙ a ∣₂ ≡ 1π' 13
    null = Test.kills q chart T by-β on-susp twice-q

    marked : suspMap 12 a ≡ Mark.For.composite f
    marked = sym (Pre.With.to-normal a)
      ∙ cong Pre.With.straight (sym (Pre.With.to-normal β))
      ∙ ΣPathP (cong suspFun (suspFunComp (up 1 f) (up 4 f)) , refl)
      ∙ ΣPathP (suspFunComp (up 2 f) (up 5 f) , refl)
