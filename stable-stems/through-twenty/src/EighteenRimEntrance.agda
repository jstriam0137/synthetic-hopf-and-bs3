{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenRimEntrance where

-- The two incoming suspensions and the cubic action test in degree 21.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T

private module RimEleventhProduct where
  -- Composing a ten-dimensional attaching map into S⁴ with an
  -- eleventh-stem class has no 3-primary part. The S⁷ component
  -- desuspends to S⁶. The S³ component is read by the cubic James map.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isSurjective; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period; Reflects)
  open import RelativeMultiple using (Killed)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import StemSeven.EtaPre as Pre
  import LoopHopf
  open ST using (∣_∣₂)
  open IsGroupHom

  module L = LoopHopf.Between (S₊∙ 2) (S₊∙ 6) using (module Right; H; James)
  A = π'Gr 9 (S₊∙ 7)
  B = π'Gr 8 (S₊∙ 3)
  C = π'Gr 9 (S₊∙ 4)
  U = π'Gr 20 (S₊∙ 7)
  V = π'Gr 20 (S₊∙ 10)
  W = π'Gr 20 (S₊∙ 4)
  module X = GroupStr (snd C)
  module Y = GroupStr (snd W)
  module Z = GroupStr (snd (π'Gr 8 (S₊∙ 7)))
  rise = suspMapπ'Hom {A = S₊∙ 6} 8
  E = suspMapπ'Hom {A = S₊∙ 6} 19
  low = suspMapπ'Hom {A = S₊∙ 3} 8
  high = suspMapπ'Hom {A = S₊∙ 3} 19
  double = compGroupHom (suspMapπ'Hom {A = S₊∙ 8} 18) (suspMapπ'Hom {A = S₊∙ 9} 19)

  module Given (q : S₊∙ 7 →∙ S₊∙ 4) (e : GroupEquiv (DirProd A B) C)
      (formula : (x : fst A) (y : fst B) →
        fst (fst e) (x , y) ≡ fst (π'∘∙Hom 9 q) x X.· fst low y)
      (upper : Killed 24 A) (bottom : Killed 3 B)
      (two : Killed 2 (π'Gr 8 (S₊∙ 7))) (onto : isSurjective rise)
      (miss : (x : fst (π'Gr 19 (S₊∙ 6))) → Period 3 U (fst E x) → isInKer E x)
      (h : L.James) (reflect : Reflects 9 (L.H h 18))
      (cover : isSurjective double) where
    private
      module At (a : S₊∙ 19 →∙ S₊∙ 8) where
        b = suspMap 18 a
        pre = Pre.With.At.by b (S₊∙ 4)
        pre₇ = Pre.With.At.by b (S₊∙ 7)
        pre₃ = Pre.With.At.by a (S₊∙ 3)
        pre₆ = Pre.With.At.by a (S₊∙ 6)
        l = π'∘∙Hom 9 q
        r = π'∘∙Hom 20 q
        scale = Torsion.scale C (π'-comm 8 {A = S₊∙ 4}) 8

        abstract
          first : (x : fst A) → Period 3 A x → isInKer pre (fst l x)
          first x t = T.rec (ST.squash₂ _ _) (λ { (v , p) →
            cong (fst pre) (cong (fst l) (sym p)) ∙ square v
            ∙ cong (fst r) (miss _ (subst (Period 3 U) (up v)
              (send {n = 3} pre₇ _ (subst (Period 3 A) (sym p) t)))) ∙ pres1 (snd r) }) (onto x)
            where
            up : (v : π' 9 (S₊∙ 6)) → fst pre₇ (fst rise v) ≡ fst E (fst pre₆ v)
            up = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
              (sym (suspend-composite-at 8 19 g b))
            square : (v : π' 9 (S₊∙ 6)) → fst pre (fst l (fst rise v)) ≡ fst r (fst E (fst pre₆ v))
            square v = sym (Pre.With.commute b q (fst rise v)) ∙ cong (fst r) (up v)

          second : (y : fst B) → isInKer pre (fst low y)
          second y = square y ∙ cong (fst high) (reflect _ order zero) ∙ pres1 (snd high)
            where
            square : (z : fst B) → fst pre (fst low z) ≡ fst high (fst pre₃ z)
            square = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
              (sym (suspend-composite-at 8 19 g b))
            small : fst (L.H h 7) y ≡ Z.1g
            small = sym (Z.·IdR _) ∙ cong (fst (L.H h 7) y Z.·_) (sym (two _))
              ∙ send {n = 3} (L.H h 7) y (bottom y)
            order : Period 9 (π'Gr 19 (S₊∙ 3)) (fst pre₃ y)
            order = send {n = 9} pre₃ y (multiply B y 3 3 ∙ cong (pos 3 ℤ[ B ]·_) (bottom y)
              ∙ rUnitℤ· B _)
            zero : isInKer (L.H h 18) (fst pre₃ y)
            zero = L.Right.natural 18 7 a h y ∙ cong (fst (Pre.With.At.by a (S₊∙ 7))) small
              ∙ pres1 (snd (Pre.With.At.by a (S₊∙ 7)))

          test : (z : fst C) → Period 8 W (fst pre z)
          test z = sym (homPresℤ· pre z (pos 8)) ∙ cong (fst pre)
            (cong (pos 8 ℤ[ C ]·_) (sym (secEq (fst e) z) ∙ formula x y)
              ∙ pres· (snd scale) (fst l x) (fst low y)
              ∙ cong₂ X._·_ (sym (homPresℤ· l x (pos 8))) (sym (homPresℤ· low y (pos 8))))
            ∙ pres· (snd pre) _ _ ∙ cong₂ Y._·_
              (first _ (sym (multiply A x 3 8) ∙ upper x)) (second _) ∙ Y.·IdR _
            where
            x : fst A
            x = fst (invEq (fst e) z)
            y : fst B
            y = snd (invEq (fst e) z)

    abstract
      eight : (f : S₊∙ 10 →∙ S₊∙ 4) (z : fst V) → Period 8 W (fst (π'∘∙Hom 20 f) z)
      eight f z = T.rec (ST.squash₂ _ _) (λ { (u , e) →
        subst (λ v → Period 8 W (fst (π'∘∙Hom 20 f) v)) e (all u) }) (cover z)
        where
        all : (u : π' 19 (S₊∙ 8)) → Period 8 W (fst (π'∘∙Hom 20 f) (fst double u))
        all = ST.elim (λ _ → ST.isSetPathImplicit) λ a → At.test a ∣ f ∣₂

open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compSurjective; isInjective→isMono)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.FourthStem using (q)
open import UnstableClient using (quaternionic; nine-three; second-stem; third-stem)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (Period)
open RimEleventhProduct using (module Given; W; V; double; rise)
open import CubicJamesDescent using (module Degree)
open import ThirdCubicInvariant using (James; Agreement; exists)
import SevenThirdChart
import FourteenFifthBounds
import SeventeenThirdTernary
import TwelveHopf
import ZetaDescent
import ZetaTail
open import RimProductAxes using (E)
import ZetaImage

abstract
  cover : isSurjective double
  cover x = T.map (λ { (v , t) → fst (iterate 15 4 3) v , t }) (ZetaImage.onto-five-ten x)

  shift : isSurjective (iterate 19 8 1)
  shift x = T.map (λ { (v , t) → fst (iterate 18 7 1) v , t }) (cover x)

  triple : isSurjective (Degree.E 18)
  triple = compSurjective E (iterate 21 10 2) ZetaDescent.onto-ten TwelveHopf.double

  step : isEquiv (fst E)
  step = isEmbedding×isSurjection→isEquiv
    (injEmbedding S.squash₂ (isInjective→isMono E ZetaTail.ten-mono) , ZetaDescent.onto-ten)

  earlier : isSurjective rise
  earlier x = T.∣ invEq (fst (Stem.step 3 1)) x , secEq (fst (Stem.step 3 1)) x ∣₁

private
  module At (h : James) (a : Agreement h) = Given q (quaternionic 8) (λ _ _ → refl)
    (Chart.period 23 _ (third-stem 2)) (Chart.period 2 _ nine-three)
    (Chart.period 1 _ (second-stem 3)) earlier
    (SevenThirdChart.At.misses FourteenFifthBounds.nine)
    h (SeventeenThirdTernary.On.K.reflect h a) cover

abstract
  eight : (f : S₊∙ 10 →∙ S₊∙ 4) (z : fst V) → Period 8 W (fst (π'∘∙Hom 20 f) z)
  eight f z = T.rec (S.squash₂ _ _) (λ { (h , a) → At.eight h a f z }) exists
