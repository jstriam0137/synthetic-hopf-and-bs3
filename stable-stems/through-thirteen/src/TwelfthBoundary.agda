{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthBoundary where

-- The James boundary out of π₁₅(S⁵) has an element of order four
-- in its image. Correct an element of order four in π₁₃(S³) by μη
-- to kill the stable image of its Hopf composite, then reflect to S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (four-three)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (module Post)
import StemSeven.EtaPre as Pre
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import ElevenStability using (Stable)
open import ElevenCanonical using (candidate)
open import ElevenTwoPrimary using (μη²; identity)
open import EtaTwoFibre using (next; post)
open import ThirdAxes using (up)
open import PrimaryProjection using (Source)
import MuClassification as Mu
import PrimaryEpsilon
import EtaTwoFibre as F
import EtaTwoStable as Mark
import PrimaryCosets
import ThirdAxes
import StableParity
import ThirdDoubleSuspension
import JamesTest
import TenthLow
import ElevenTwoBound
import ThreeImage
import SeventhDetection
import Cubical.Algebra.Group.Subgroup
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

private
  module X = GroupStr (snd (A 3))
  module Y = GroupStr (snd Stable)
  module B = StableParity.At candidate
  scale = Torsion.scale (A 3) (π'-comm 11 {A = S₊∙ 3}) 2
  high = compGroupHom next up

  abstract
    binary : (x : fst (A 3)) → Period 2 Source (fst next x)
    binary = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong (pos 2 ℤ[ Source ]·_) (Post.natural 12 2 1 HopfMap 1 S.∣ u ∣₂)
        ∙ send {n = 2} (Pre.With.At.by u (S₊∙ 3)) S.∣ η₃ ∣₂ (Chart.period 1 _ four-three _)

    two : (i : Fin 8) → Period 2 (ℤGroup/ 8) i → (i ≡ (0 , tt)) ⊎ (i ≡ (4 , tt))
    two (0 , _) p = inl (toℕ-injective refl)
    two (1 , _) p = Empty.rec (snotz (cong fst p))
    two (2 , _) p = Empty.rec (snotz (cong fst p))
    two (3 , _) p = Empty.rec (snotz (cong fst p))
    two (4 , _) p = inr (toℕ-injective refl)
    two (5 , _) p = Empty.rec (snotz (cong fst p))
    two (6 , _) p = Empty.rec (snotz (cong fst p))
    two (7 , _) p = Empty.rec (snotz (cong fst p))
    two (8 , ())

    classify : {G : Group₀} (e : GroupEquiv (ℤGroup/ 8) G)
      (z : fst G) → Period 2 G z →
      (z ≡ GroupStr.1g (snd G)) ⊎ (z ≡ fst (fst e) (4 , tt))
    classify e z t = Sum.rec
      (λ p → inl (sym (secEq (fst e) z) ∙ cong (fst (fst e)) p ∙ pres1 (snd e)))
      (λ p → inr (sym (secEq (fst e) z) ∙ cong (fst (fst e)) p))
      (two (invEq (fst e) z) (send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv e)) z t))

    decide : (y : fst Stable) → Period 2 Stable y →
      (y ≡ Y.1g) ⊎ (y ≡ μη²)
    decide y t = Sum.rec
      (λ p → inl (cong fst p))
      (λ p → inr (cong fst p ∙ B.scale (4 , tt) ∙ identity candidate))
      (classify B.B.chart point witness)
      where
      point : fst ElevenTwoBound.Small.group
      point = y , multiply Stable y 4 2 ∙ cong (pos 4 ℤ[ Stable ]·_) t ∙ rUnitℤ· Stable (pos 4)
      witness : Period 2 ElevenTwoBound.Small.group point
      witness = Cubical.Algebra.Group.Subgroup.kerGroup≡ ElevenTwoBound.Small.scale t

    alternatives : (x : fst (A 3)) → isInKer high x ⊎ (fst high x ≡ μη²)
    alternatives x = decide (fst high x) (send {n = 2} up (fst next x) (binary x))

    adjust : (x y : fst (A 3)) → Period 2 (A 3) y → fst high y ≡ μη² →
      Σ[ v ∈ fst (A 3) ] (fst scale v ≡ fst scale x) × isInKer high v
    adjust x y killed mark = Sum.rec (λ q → x , refl , q)
      (λ q → x X.· X.inv y ,
        (pres· (snd scale) x (X.inv y) ∙ cong (fst scale x X.·_)
          (presinv (snd scale) y ∙ cong X.inv killed) ∙ cong (fst scale x X.·_) (GroupTheory.inv1g (A 3)) ∙ X.·IdR _) ,
        (pres· (snd high) x (X.inv y) ∙ cong₂ Y._·_ q
          (presinv (snd high) y ∙ cong Y.inv mark) ∙ Y.·InvR _))
      (alternatives x)

    correct : (c : Mu.Candidate) (x : fst (A 3)) →
      Σ[ v ∈ fst (A 3) ] (fst scale v ≡ fst scale x) × isInKer high v
    correct c x = adjust x (Mark.At.W.y c)
      (send {n = 2} ThreeImage.bottom (SeventhDetection.On.m c) (Mu.Candidate.twice c))
      (Mark.At.marked c)

  order : {G : Group₀} → fst G → Type₀
  order {G} x = Period 4 G x × (¬ Period 2 G x)

  abstract
    start : order {G = A 3} TenthLow.γ
    start = TenthLow.period , TenthLow.order-four

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module L = F.On h p
  module J = PrimaryEpsilon.On h p
  private
    abstract
      enter : (x : fst (A 3)) → isInKer high x → isInKer next x
      enter x q = T.rec2 (S.squash₂ _ _) (λ { c (u , r) → ThirdAxes.At.reflect c u r h p
        1 (fst next x) (binary x) q (J.J.annihilate (fst post x)) }) Mu.exists PrimaryCosets.exists

      build : (c : Mu.Candidate) (x : fst (A 3)) → order {G = A 3} x →
        Σ[ v ∈ fst (A 3) ] order {G = A 3} v × isInKer next v
      build c x (t , live) = let v , eq , z = correct c x in
        v , (multiply (A 3) v 2 2 ∙ cong (fst scale) eq ∙ sym (multiply (A 3) x 2 2) ∙ t ,
             λ q → live (sym eq ∙ q)) , enter v z

      include : (Σ[ v ∈ fst (A 3) ] order {G = A 3} v × isInKer next v) →
        Σ[ w ∈ fst L.K ] order {G = L.K} w × isInIm L.d w
      include (x , (t , live) , q) = let y = fst scale x in
        fst L.include x , (send {n = 4} L.include x t , λ r → live
          (ThirdDoubleSuspension.injective y (L.reflect y (sym (multiply (A 3) x 2 2) ∙ t)
            (homPresℤ· L.include x (pos 2) ∙ r)))) , L.incoming x q

  abstract
    boundary : T.∥ Σ[ w ∈ fst L.K ] order {G = L.K} w × isInIm L.d w ∥₁
    boundary = T.map (λ c → include (build c TenthLow.γ start)) Mu.exists
