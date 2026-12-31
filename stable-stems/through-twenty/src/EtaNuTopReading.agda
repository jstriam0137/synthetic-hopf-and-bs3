{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaNuTopReading where

-- The R₅[8] row restricts to Sq⁴ on this three-cell complex.
-- Evaluate it on the square formed by the Toda representative
-- and a lift to the fifth stage of the binary tower.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Relation.Nullary using (¬_)
import HopfReader
import Toda

private module EtaNuTopCone where
  -- The coextension of ν in Cη gives a three-cell complex in
  -- degrees 61, 63 and 67. Sq² sees the bottom pair and Sq⁴ sees
  -- the quotient pair. We use only the latter detection.
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
  import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
  open import SeparatedCells using (H)
  import CompareTop

  module At (η : S₊∙ 62 →∙ S₊∙ 61) (ν : S₊∙ 65 →∙ S₊∙ 62) where
    module C = PointedArrow η
    module E = Toda.Triple (idfun∙ (S₊∙ 61)) η ν using (Right; coextension; lift; projection)
    open E public using (Right; coextension; projection)
    private
      module Support = Cells.At 61 60 η using (vanishes)
      module Coordinates = SeparatedCells.Cone 60 59 η (0 , refl) using (generator)
      gap : (x : H 66 C.Cofiber) → x ≡ 0ₕ∙ 66
      gap = Support.vanishes 64 (λ p → <→≢ (2 , refl) (sym p)) (λ p → <→≢ (4 , refl) (sym p))

    module Over (r : Right) where
      c = coextension r
      module A = PointedArrow c using (Cofiber; quotient)
      private
        module R = CompareTop.Attach.Along 61 63 (2 , refl) c (suspMap 64 ν) projection (E.lift r) gap
        gen : H 63 (S₊∙ 63)
        gen = ST.∣ Sphere.Initial.fundamental 62 ∣₂

      abstract
        small : (d : ℕ) → 2 + d < 61 → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ (2 + d)
        small d low x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
          ∙ cong (fst L.connecting)
            (Sphere.Initial.other-degree 65 d (λ t → <→≢ (<-trans low (5 , refl)) (cong suc t)) z)
          ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x
            (Support.vanishes d (λ p → <→≢ (<-trans low (1 , refl)) (cong suc p)) (<→≢ low) _))
          where module L = LES.Sequence c ℤ/2 (suc d)

        below-top : (x : H 66 A.Cofiber) → x ≡ 0ₕ∙ 66
        below-top x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
          ∙ cong (fst L.connecting)
            (Sphere.Initial.other-degree 65 64 (<→≢ (0 , refl)) z)
          ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x (gap _))
          where module L = LES.Sequence c ℤ/2 65

        upper : HopfReader.At.Detects 63 4 66 (suspMap 64 ν) →
          (x : H 63 A.Cofiber) → ¬ (coHomFun∙ 63 A.quotient x ≡ 0ₕ∙ 63) →
          ¬ (Sq.SqRed⁺ 63 4 x ≡ 0ₕ∙ 67)
        upper sq x nz zero = T.rec Empty.isProp⊥ (λ { (y , p , e) →
          sq y (λ q → Parity.Sphere.fundamental-nonzero 61 (sym p ∙ q))
            (R.reflects (Sq.SqRed⁺ 63 4 y)
              (Sq.SqRed⁺-natural 63 4 R.F.map y ∙ cong (Sq.SqRed⁺ 63 4) e ∙ zero)) })
          (R.extends gen x (Coordinates.generator _ nz))

open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (<-+ˡ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import SteenrodChains using (Chain; _#_)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (module At; H)
open import FreeSteenrodLayer using (module Layer)
open import StableProfiles using (P4; R5)
import AdamsDoubleReadout as Read
import RestrictRow
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr; AbGroupHom)

import EvaluateLift
open ST using (∣_∣₂)

open IsGroupHom

private
  module E = Layer P4 41 using (module C; L; expression; fundamental; term)
  module R = RestrictRow.AtLayer P4 40 25
  β = 8 # (1 ∷ [])
  head = 5 # (4 ∷ [])
  tail : Chain → Chain
  tail [] = []
  tail (i ∷ l) = l

  abstract
    first : E.term 25 β ≡ Sq.SqRed⁺ 66 1 (E.fundamental 8)
    first = At.R.faithful E.L 67 _ _ (E.C.actual 25 β refl
      ∙ sym (At.R.word-agrees E.L 66 (1 ∷ []) (E.fundamental 8)))

    second : E.term 25 head ≡ Sq.SqRed⁺ 63 4 (E.fundamental 5)
    second = At.R.faithful E.L 67 _ _ (E.C.actual 25 head refl
      ∙ sym (At.R.word-agrees E.L 63 (4 ∷ []) (E.fundamental 5)))

module On (η : S₊∙ 62 →∙ S₊∙ 61) (ν : S₊∙ 65 →∙ S₊∙ 62) where
  module M = EtaNuTopCone.At η ν
  private
    abstract
      leading : (r : M.Right) (z : M.Over.A.Cofiber r →∙ E.L) →
        coHomFun∙ 67 z (E.expression 25 (R5 8)) ≡
          Sq.SqRed⁺ 63 4 (coHomFun∙ 63 z (E.fundamental 5))
      leading r z = pres· (snd h) (E.term 25 β) (E.expression 25 (tail (R5 8)))
        ∙ cong (V._+ fst h (E.expression 25 (tail (R5 8)))) erase ∙ V.+IdL _
        ∙ R.On.leading 19 (6 , refl) {C}
          (λ i j → M.Over.small r _ (<-+ˡ {k = 42} j)) z head (tail (tail (R5 8))) tt
        ∙ cong (coHomFun∙ 67 z) second
        ∙ Sq.SqRed⁺-natural 63 4 z (E.fundamental 5)
        where
        C : Pointed₀
        C = M.Over.A.Cofiber r
        h : AbGroupHom (H E.L 67) (H C 67)
        h = coHomHom∙ {G = ℤ/2} 67 z
        module V = AbGroupStr (snd (H C 67))
        erase : fst h (E.term 25 β) ≡ V.0g
        erase = cong (fst h) first ∙ Sq.SqRed⁺-natural 66 1 z (E.fundamental 8)
          ∙ cong (Sq.SqRed⁺ 66 1) (M.Over.below-top r _)
          ∙ pres1 (snd (Sq.SqRed⁺Hom {A = C} 66 1))

  module Given {X : Pointed₀} (o : Spots P4 41 X) (u : S₊∙ 61 →∙ X) where
    module A = State P4 41 X o
    private module V = EvaluateLift.At A.S.q using (module On; Boundary; Y; p)
    module J = Toda.Triple u η ν
    module K = Read.At 64 using (Reads)
    abstract
      reads : HopfReader.At.Detects 63 4 66 (suspMap 64 ν) →
        (b : V.Y →∙ EM∙ ℤ/2 66) → V.Boundary 66 ∣ b ∣₂ (E.expression 25 (R5 8)) →
        (l : J.Left) (r : M.Right) (v : S₊∙ 66 →∙ V.Y) →
        V.p ∘∙ v ≡ J.extension l ∘∙ M.coextension r →
        ¬ (coHomFun∙ 63 (J.extension l) ∣ o (5 , tt) ∣₂ ≡ 0ₕ∙ 63) → K.Reads v ∣ b ∣₂
      reads n b bd l r v p nz = F.detects 66 ∣ b ∣₂ (E.expression 25 (R5 8)) bd
        (λ z → M.Over.upper r n (coHomFun∙ 63 F.evaluate (E.fundamental 5))
          (λ a → nz (sym restrict ∙ a)) (sym (leading r F.evaluate) ∙ z))
        where
        module F = V.On (M.coextension r) (J.extension l) v p
        restrict : coHomFun∙ 63 F.B.quotient (coHomFun∙ 63 F.evaluate (E.fundamental 5)) ≡
          coHomFun∙ 63 (J.extension l) ∣ o (5 , tt) ∣₂
        restrict = F.restrict 63 (E.fundamental 5)
          ∙ cong (coHomFun∙ 63 (J.extension l)) (Read.Component.reads P4 41 X o (5 , tt))
