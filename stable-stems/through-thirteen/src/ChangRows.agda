{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangRows where

-- The two row fillings. The second row can vary by η³ = 12ν after
-- composing with η. The prescribed order-four class β kills this.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem)
open import StableStems.ClassicalLow using () renaming (first to first-stem)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (source-degree; target-degree; pinchMultiple; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import LowProducts using (η; ν; module StableRight)
open import MuProduct using (module Right)
open import MooreEtaCell using (Y)
open import ChangLetters using (module Five; β)
import ChangMatrix as M
open import ChangDegrees using (D; d; δ; U)
import ChangPaths
import ChangNull
import StemSeven.EtaPre as Pre
open IsGroupHom

r = pinchMultiple 3 (ν 11)
s = η 14 ∘∙ η 15
private
  p = StableRight.precompose 3 11 r (S₊∙ 16)
  X = π'Gr 15 (S₊∙ 16)
  Z = π'Gr 19 (S₊∙ 17)

  abstract
    marked : ∣ D ∣₂ ≡ pos 4 ℤ[ X ]· ∣ idfun∙ (S₊∙ 16) ∣₂
    marked = cong (fst (π'∘∙Hom 15 d)) (ordinary-degree-class 14 2)
      ∙ source-degree 15 2 d ∙ cong (pos 2 ℤ[ X ]·_) (sym (pinchMultiple-class 15 2 (idfun∙ _)))
      ∙ sym (multiply X ∣ idfun∙ (S₊∙ 16) ∣₂ 2 2)

    relation : ∣ D ∘∙ r ∣₂ ≡ ∣ η 13 ∘∙ s ∣₂
    relation = cong (fst p) marked ∙ homPresℤ· p ∣ idfun∙ (S₊∙ 16) ∣₂ (pos 4)
      ∙ cong (pos 4 ℤ[ M.J ]·_) (cong ∣_∣₂ (∘∙-idˡ r) ∙ sym (pinchMultiple-class 18 3 (ν 11)))
      ∙ M.first-row

    double : ∣ U ∘∙ η 14 ∣₂ ≡ 1π' 18
    double = target-degree (η 13) 2 ∙ Chart.period 1 (π'Gr 17 (S₊∙ 17)) (first-stem 14) ∣ η 14 ∣₂

first : ∥ D ∘∙ r ≡ η 13 ∘∙ s ∥₂
first = ChangPaths.Equal.choose {n = 18} (S₊∙ 16) (fourth-stem 10) (D ∘∙ r) (η 13 ∘∙ s) relation

Rep = Σ[ b ∈ (S₊∙ 17 →∙ Y) ] ∣ b ∣₂ ≡ β

module At (w : Rep) where
  b = fst w
  private
    post = π'∘∙Hom 19 b
    abstract
      raised : (z : fst Z) → fst post (pos 4 ℤ[ Z ]· z) ≡ 1π' 20
      raised = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        let q = StableRight.precompose 3 12 g Y in
        homPresℤ· post ∣ g ∣₂ (pos 4) ∙ sym (homPresℤ· q ∣ b ∣₂ (pos 4))
        ∙ cong (fst q) (cong (pos 4 ℤ[ Five.A ]·_) (snd w) ∙ M.period-β)
        ∙ pres1 (snd q)

      kills : (u : S₊∙ 19 →∙ S₊∙ 17) →
        ∣ b ∘∙ (u ∘∙ suspFun∙ (fst (η 15))) ∣₂ ≡ 1π' 20
      kills u = cong (fst post) (cong ∣_∣₂ (cong (u ∘∙_) (Pre.With.to-normal (η 15)))
        ∙ sym (snd v)) ∙ raised (fst v)
        where
        v : Σ[ x ∈ fst Z ] pos 4 ℤ[ Z ]· x ≡ ∣ u ∘∙ η 16 ∣₂
        v = Chart.divide 23 Z (third-stem 12) 5 4 refl ∣ u ∘∙ η 16 ∣₂
          (multiply Z ∣ u ∘∙ η 16 ∣₂ 3 2
            ∙ cong (pos 3 ℤ[ Z ]·_) (Right.twice (S₊∙ 17) 16 ∣ u ∣₂)
            ∙ rUnitℤ· Z (pos 3))

  second : ∥ b ∘∙ ((U ∘∙ η 14) ∘∙ η 15) ≡ const∙ _ _ ∥₂
  second = ChangNull.For.At.choose b (η 15) kills (U ∘∙ η 14) double
