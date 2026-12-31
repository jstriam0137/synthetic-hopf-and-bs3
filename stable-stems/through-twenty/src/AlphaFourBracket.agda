{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module AlphaFourBracket where

-- Normalize the outer Toda bracket at the prime three before taking
-- its adjoint. The James projection detects every possible value, so
-- the choice of the two nullhomotopies is immaterial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ⁻)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period; Reflects)
open import SevenFibreHopf using (module Adj)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using
  (suspended-degree-class; ordinary-source-degree; ordinary-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedClasses using (normalize)
open import ThirdProjectedBracket using (Y; Z; R; B; W; E²; d; Last; Primitive; module At)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaAdjunction
open IsGroupHom

module Three = Adj (S₊∙ 2)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 15
A = π'Gr 5 (S₊∙ 3)
G = π'Gr 17 (S₊∙ 3)
First = S₊∙ 6 →∙ S₊∙ 3
module Output (a : First) (w : Last) = Toda.Bracket a (degree 5 3) (suspMap 15 w)
Mark : First → Last → Type₀
Mark a w = Σ[ x ∈ fst G ] Period 3 G x × (¬ (x ≡ 1π' 18)) × Output.Member a w x

private
  module V = GroupStr (snd G)
  module U = GroupTheory G using (inv1g; invInv)
  scale = Torsion.scale G (π'-comm 16 {A = S₊∙ 3}) 3
  post = π'∘∙Hom 15 d

  abstract
    after : (w : fst W) → fst E₅ (fst post w) ≡ pos 3 ℤ[ π'Gr 16 (S₊∙ 6) ]· fst E₅ w
    after = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong ∣_∣₂ (suspend-composite-at 4 15 d g)
        ∙ cong (S.map (_∘∙ suspMap 15 g)) (suspended-degree-class 4 3)
        ∙ target-degree g 3

module Given (a : First) where
  g = botᵣ⁻ {A = S₊∙ 2} 5 a
  down = Three.down 4
  up = Three.up 16

  abstract
    indivisible : ((x : fst A) → Period 12 A x) → Period 3 A ∣ a ∣₂ →
      ¬ (∣ a ∣₂ ≡ 1π' 6) → Primitive ∣ g ∣₂
    indivisible all three live y p = live
      (sym (snd (inverse 3 4 1 1 refl) A ∣ a ∣₂ three) ∙ cong (pos 1 ℤ[ A ]·_)
        (cong (pos 4 ℤ[ A ]·_) (sym (Iso.sec (fst (Three.adj 4)) ∣ a ∣₂)
          ∙ cong (fst (Three.up 4)) p ∙ homPresℤ· (Three.up 4) y (pos 3))
          ∙ sym (multiply A _ 4 3) ∙ all _) ∙ rUnitℤ· A (pos 1))

  module With (w : Last) (three : Period 3 A ∣ a ∣₂) (per : Period 3 W ∣ w ∣₂) where
    module Input = Toda.Bracket g d w using (Candidate; Member; from-null-classes)
    private
      module P = Natural.Pre g d w (degree 15 10) using (class-map; member)
      module L = TodaAdjunction.On (S₊∙ 2) g d w a (degree 5 3) (suspMap 15 w) using (send)
      abstract
        same : ∣ w ∘∙ degree 15 10 ∣₂ ≡ ∣ w ∣₂
        same = source-degree 15 10 w ∙ sym (GroupStr.·IdR (snd W) _) ∙ snd (inverse 3 10 1 3 refl) W ∣ w ∣₂ per

        replace : (x : fst B) → Input.Member x → Input.Member (pos 10 ℤ[ B ]· x)
        replace x m = subst Input.Member (factor x)
          (Natural.SameRightClass.member g d (w ∘∙ degree 15 10) w same _ (P.member x m))
          where
          factor : (y : fst B) → P.class-map y ≡ pos 10 ℤ[ B ]· y
          factor = S.elim (λ _ → S.isSetPathImplicit) (ordinary-source-degree 15 10)

        output : ((x : fst G) → Period 30 G x) →
          ((x : fst B) → Input.Member x → ¬ (x ≡ 1π' 17)) → Input.Candidate → Mark a w
        output all live (x , m) = V.inv (fst up u) ,
          (presinv (snd scale) _ ∙ cong V.inv
            (cong (pos 3 ℤ[ G ]·_) (homPresℤ· up x (pos 10)) ∙ sym (multiply G _ 3 10) ∙ all _)
            ∙ U.inv1g) ,
          (λ e → live u r (sym (Iso.ret (fst (Three.adj 16)) u)
            ∙ cong (fst (Three.down 16)) (sym (U.invInv _) ∙ cong V.inv e ∙ U.inv1g)
            ∙ pres1 (snd (Three.down 16)))) ,
          L.send (Iso.sec (fst (Three.adj 4)) ∣ a ∣₂) (ordinary-degree-class 4 3)
            (cong ∣_∣₂ (normalize 15 w)) u r
          where
          u : fst B
          u = pos 10 ℤ[ B ]· x
          r : Input.Member u
          r = replace x m

    abstract
      construct : Reflects 3 E₅ → ((x : fst G) → Period 30 G x) →
        ((x : fst B) → Input.Member x → ¬ (x ≡ 1π' 17)) → T.∥ Mark a w ∥₁
      construct reflect all live = T.map (output all live) (Input.from-null-classes
        (source-degree 4 3 g ∙ send {n = 3} down ∣ a ∣₂ three)
        (reflect _ (send {n = 3} post ∣ w ∣₂ per) (after ∣ w ∣₂ ∙ send {n = 3} E₅ ∣ w ∣₂ per)))
