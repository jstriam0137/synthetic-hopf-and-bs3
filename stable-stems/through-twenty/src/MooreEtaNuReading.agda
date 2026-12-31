{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreEtaNuReading where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (<-+ˡ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import SteenrodChains using (Chain; _#_)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (module At; H)
open import FreeSteenrodLayer using (module Layer)
open import StableProfiles using (P3; R4)
import AdamsDoubleReadout as Read
import RestrictRow
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr; AbGroupHom)
open import Cubical.Relation.Nullary using (¬_)
import HopfReader
import MooreEtaCone
import MooreEtaNuCone
import EvaluateLift
import Toda
open ST using (∣_∣₂)

open IsGroupHom

-- Only the term on the filtration-three Hopf square survives
-- restriction to the four-cell complex. It is Sq⁴Sq²Sq¹.
private
  module E = Layer P3 42 using (module C; L; expression; fundamental; term)
  module R = RestrictRow.AtLayer P3 41 24
  head = 5 # (4 ∷ 2 ∷ 1 ∷ [])
  tail : Chain → Chain
  tail [] = []
  tail (i ∷ l) = l

  abstract
    first : E.term 24 head ≡ Sq.SqRed⁺ 63 4 (Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 (E.fundamental 5)))
    first = At.R.faithful E.L 67 _ _ (E.C.actual 24 head refl
      ∙ sym (At.R.word-agrees E.L 60 (4 ∷ 2 ∷ 1 ∷ []) (E.fundamental 5)))

open MooreEtaCone using (module C)

module On (η : S₊∙ 61 →∙ S₊∙ 60) (ν : S₊∙ 65 →∙ S₊∙ 62)
  (r : MooreEtaCone.At.Right η) where
  module M = MooreEtaNuCone.At.Step η ν r
  private
    abstract
      leading : (q : M.Right) (z : M.Over.A.Cofiber q →∙ E.L) →
        coHomFun∙ 67 z (E.expression 24 (R4 8)) ≡
          Sq.SqRed⁺ 63 4 (Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 (coHomFun∙ 60 z (E.fundamental 5))))
      leading q z = R.On.leading 17 (7 , refl) {M.Over.A.Cofiber q}
          (λ i j → M.Over.small q _ (<-+ˡ {k = 43} j)) z head (tail (R4 8)) tt
        ∙ cong (coHomFun∙ 67 z) first
        ∙ Sq.SqRed⁺-natural 63 4 z (Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 (E.fundamental 5)))
        ∙ cong (Sq.SqRed⁺ 63 4)
          (Sq.SqRed⁺-natural 61 2 z (Sq.SqRed⁺ 60 1 (E.fundamental 5))
            ∙ cong (Sq.SqRed⁺ 61 2) (Sq.SqRed⁺-natural 60 1 z (E.fundamental 5)))

  module Given {X : Pointed₀} (o : Spots P3 42 X) (w : M.U.A.Cofiber →∙ X) where
    module A = State P3 42 X o
    private module V = EvaluateLift.At A.S.q
    module K = Read.At 64 using (Reads)
    bottom = (w ∘∙ M.U.A.quotient) ∘∙ C.quotient
    abstract
      reads : HopfReader.At.Detects 61 2 62 (suspMap 60 η) →
        HopfReader.At.Detects 63 4 66 (suspMap 64 ν) →
        (b : V.Y →∙ EM∙ ℤ/2 66) → V.Boundary 66 ∣ b ∣₂ (E.expression 24 (R4 8)) →
        (q : M.Right) (v : S₊∙ 66 →∙ V.Y) →
        V.p ∘∙ v ≡ w ∘∙ M.coextension q → Read.At.Reads 58 bottom ∣ o (5 , tt) ∣₂ →
        K.Reads v ∣ b ∣₂
      reads sq n b bd q v p nz = F.detects 66 ∣ b ∣₂ (E.expression 24 (R4 8)) bd
        (λ z → M.Over.detects q sq n (coHomFun∙ 60 F.evaluate (E.fundamental 5))
          (λ a → nz (sym restrict ∙ a)) (sym (leading q F.evaluate) ∙ z))
        where
        module F = V.On (M.coextension q) w v p
        a : coHomFun∙ 60 M.U.A.quotient (coHomFun∙ 60 F.B.quotient
          (coHomFun∙ 60 F.evaluate (E.fundamental 5))) ≡ ∣ o (5 , tt) ∘∙ (w ∘∙ M.U.A.quotient) ∣₂
        a = cong (coHomFun∙ 60 M.U.A.quotient)
          (F.restrict 60 (E.fundamental 5) ∙ cong (coHomFun∙ 60 w) (Read.Component.reads P3 42 X o (5 , tt)))
          ∙ cong ∣_∣₂ (∘∙-assoc (o (5 , tt)) w M.U.A.quotient)
        restrict : coHomFun∙ 60 C.quotient (coHomFun∙ 60 M.U.A.quotient
          (coHomFun∙ 60 F.B.quotient (coHomFun∙ 60 F.evaluate (E.fundamental 5)))) ≡
          ∣ o (5 , tt) ∘∙ bottom ∣₂
        restrict = cong (coHomFun∙ 60 C.quotient) a
          ∙ cong ∣_∣₂ (∘∙-assoc (o (5 , tt)) (w ∘∙ M.U.A.quotient) C.quotient)
