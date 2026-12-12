{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FourthCupNonzero where

-- On R the square of the degree-four coordinate is twice a
-- generator of the order-four group. It remains nonzero on X₈.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; _·_)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.SeventhFactor as Top
import StemSeven.SeventhBoundary as Bound
import StemSeven.ConeFactor as F
import StemSeven.NineRunLift as Cell
import StemSeven.ConeBoundary as D

open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.InitialPair using (class₂; annihilate₂)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MooreJamesMiddle using (equivalence₄; at-one₄; class₄)
open import StemSeven.RimRunJames using (extension)
open import StemSeven.RimRunGenerator using (π; generate)
open import StemSeven.MiddleCoordinates using (D₂)
import StemSeven.RimRunClasses as Pair
import StemSeven.WordCoordinates
import JamesThreeLetterProduct

private
  open IsGroupHom
  H = coHomGr 8 R
  Z = ℤGroup/ 4
  h = GroupEquiv→GroupHom equivalence₄
  module A = GroupStr (snd H)

  abstract
    two : ¬ (pos 2 ℤ[ H ]· class₄ ≡ A.1g)
    two p = snotz (cong fst (sym (retEq (fst equivalence₄) (pos 2 ℤ[ Z ]· (1 , tt)))
      ∙ cong (invEq (fst equivalence₄)) (homPresℤ· h (1 , tt) (pos 2)
        ∙ cong (pos 2 ℤ[ H ]·_) at-one₄ ∙ p ∙ sym (pres1 (snd h)))
      ∙ retEq (fst equivalence₄) (GroupStr.1g (snd Z))))

    nonzero : ¬ (class₂ ⌣ class₂ ≡ A.1g)
    nonzero p = T.rec isProp⊥ (λ { (f , q) →
      let module M = Pair.On f q
          u = coHomFun 8 π M.b
          k , eq = generate M.b M.relation class₄
          z : pos 2 ℤ[ H ]· u ≡ A.1g
          z = cong (u +ₕ_) (rUnitₕ 8 u) ∙ sym (pres· (snd (coHomMorph 8 π)) M.b M.b)
            ∙ cong (coHomFun 8 π) (sym M.relation) ∙ p
      in two (cong (pos 2 ℤ[ H ]·_) eq ∙ homPresℤ· (multₗHom (coHomGroup 8 R) (pos 2)) u (pos k)
        ∙ cong (pos k ℤ[ H ]·_) z ∙ rUnitℤ· H (pos k)) }) extension

module On (e : Enhanced) where
  open Cell.On e using (X₈; g)
  u = coHomFun 4 g class₂
  abstract
    twice : pos 2 ℤ[ coHomGr 4 X₈ ]· u ≡ 0ₕ 4
    twice = sym (homPresℤ· (coHomMorph 4 g) class₂ (pos 2)) ∙ cong (coHomFun 4 g) (annihilate₂ class₂)

    square : ¬ (u ⌣ u ≡ 0ₕ 8)
    square p = nonzero (Iso.inv ST.PathIdTrunc₀Iso (T.map (λ q →
      funExt (Iso.inv (elim.isIsoPrecompose g 9
        (λ z → (f z ≡ 0ₖ 8) , Tr.isOfHLevelTrunc 10 _ _) (Top.At.covers₈ e))
        (funExt⁻ q))) (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘ g} {b = λ _ → 0ₖ 8}) p)))
      where
      f : R → coHomK 8
      f x = v x ⌣ₖ v x
        where
        v : R → coHomK 4
        v z = JamesThreeLetterProduct.quadratic (fst StemSeven.WordCoordinates.encode (fst z))
