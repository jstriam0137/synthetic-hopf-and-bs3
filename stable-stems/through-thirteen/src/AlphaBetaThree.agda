{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaThree where

-- An unstable product of exact order three in π₁₆(S³).
-- We use the odd generator of π₆(S³) and the suspension of ANY
-- defining system for the β₁ bracket on the five-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel; rUnit; lUnit; assoc)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; merid; ΩSuspAdjointIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import UnstableClient using (six-three)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (source-degree)
open import TripleSpherePeriods using (Y₄)
open import TripleConeTest using (d; C)
open import CellObstruction using (Null; Extend; attach; free)
import StemSeven.EtaPre as Pre
import BetaBottom
import BetaFive
import BetaTriple
import LongCircleTest
open ST using (∣_∣₂)
open IsGroupHom

G = π'Gr 5 (S₊∙ 3)
H = π'Gr 15 (S₊∙ 3)
module Chart₃ = Chart 11 G six-three

α : fst G
α = pos 4 ℤ[ G ]· Chart₃.generator

private
  abstract
    lift-bottom : Extend (fst d) (fst BetaBottom.bottom)
    lift-bottom = attach (fst d) _ (free (BetaBottom.bottom ∘∙ d)
      (source-degree 4 3 BetaBottom.bottom ∙ Y₄ _))

abstract
  order : pos 3 ℤ[ G ]· α ≡ 1π' 6
  order = sym (multiply G Chart₃.generator 3 4) ∙ Chart₃.period _

module At (u : S₊∙ 15 →∙ S₊∙ 5) (m : BetaFive.Member ∣ u ∣₂) where
  module P₁ = Pre.With u
  action : GroupHom G H
  action = P₁.At.by (S₊∙ 3)
  product : fst H
  product = fst action α

  private
    module A = GroupStr (snd H)

    module Test (h : S₊ 5 → L) where
      y = h (ptSn 5)
      f : S₊∙ 6 →∙ S₊∙ 3
      f = Iso.fun (ΩSuspAdjointIso {A = S₊∙ 5} {B = S₊∙ 3})
        ((λ x → h x ∙ sym y) , rCancel y)

      abstract
        reflect : fst action ∣ f ∣₂ ≡ A.1g → Null (h ∘ fst u)
        reflect e = T.map (λ { (w , p) → h (fst u (ptSn 15)) , funExt (λ x →
          restore x ∙ cong (_∙ y) (subst
            (λ t → cong t (merid x) ≡ cong t (merid (ptSn 15))) (sym p) refl)
            ∙ sym (restore (ptSn 15))) })
          (free (f ∘∙ P₁.straight) (cong ∣_∣₂ (cong (f ∘∙_) P₁.to-normal) ∙ e))
          where
          restore : (x : S₊ 15) → h (fst u x) ≡ (h (fst u x) ∙ sym y) ∙ y
          restore x = rUnit _ ∙ cong (h (fst u x) ∙_) (sym (lCancel y))
            ∙ assoc (h (fst u x)) (sym y) y

    g = Chart₃.generator
    x = fst action g

    abstract
      nine : pos 9 ℤ[ H ]· x ≡ A.1g
      nine = ST.elim {B = λ a → pos 9 ℤ[ H ]· fst action a ≡ A.1g}
        (λ _ → ST.isSetPathImplicit) (λ f →
          sym (homPresℤ· (π'∘∙Hom 15 f) ∣ suspMap 14 u ∣₂ (pos 9))
          ∙ cong (fst (π'∘∙Hom 15 f)) (sym (homPresℤ· E ∣ u ∣₂ (pos 9))
            ∙ cong (fst E) (BetaTriple.nine ∣ u ∣₂ m) ∙ pres1 (snd E))
          ∙ pres1 (snd (π'∘∙Hom 15 f))) g
        where
        E : GroupHom (π'Gr 14 (S₊∙ 5)) (π'Gr 15 (S₊∙ 6))
        E = suspMapπ'Hom {A = S₊∙ 5} 14

      third : pos 3 ℤ[ H ]· x ≡ A.1g
      third = cong (λ z → x A.· (x A.· (x A.· z))) (sym nine)
        ∙ sym (homPresℤ· action g (pos 12)) ∙ cong (fst action) (Chart₃.period g) ∙ pres1 (snd action)

      all : x ≡ A.1g → (v : fst G) → fst action v ≡ A.1g
      all z v = sym (cong (fst action) (Chart₃.generates v))
        ∙ homPresℤ· action g (pos k) ∙ cong (pos k ℤ[ H ]·_) z ∙ rUnitℤ· H (pos k)
        where
        k : ℕ
        k = fst (invEq (fst six-three) v)

      using-generator : ¬ (x ≡ A.1g)
      using-generator z = T.rec Empty.isProp⊥ (λ { (w , p) →
        T.rec Empty.isProp⊥ (λ { (r , test) → BetaBottom.detects u m
          (subst Null (funExt λ s → p (fst u s))
            (test (P.inr ∘ fst u) (Test.reflect (r ∘ P.inr) (all z ∣ Test.f (r ∘ P.inr) ∣₂)))) })
          (LongCircleTest.factor w) }) lift-bottom

  abstract
    three : pos 3 ℤ[ H ]· product ≡ 1π' 16
    three = sym (homPresℤ· action α (pos 3)) ∙ cong (fst action) order ∙ pres1 (snd action)

    nonzero : ¬ (product ≡ 1π' 16)
    nonzero z = using-generator (sym (homPresℤ· action g (pos 4)
      ∙ cong (x A.·_) third ∙ A.·IdR x) ∙ z)
