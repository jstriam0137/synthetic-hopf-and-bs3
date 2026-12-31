{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimResidueBasis where

-- The left placement ⟨3, α₁, α₁⟩ is primitive modulo three
-- on S¹⁰. The sign of the intervening suspension is immaterial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (suc; ℕ; _+_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThirdStageRaise using (step)
open import FifthRimGenerator using (K; module Seven)
open import BetaOne as B using (α₁)
open import BetaResidue using (read; G)
open import RimAttachingLift using (a; b)
import HigherStems.Toda as Toda
import TodaSuspension
import ThirdSigned as D
import ThirdMiddle
import BetaTriple
open IsGroupHom

d = degree 9 3
module L = Toda.Bracket d a b
Primitive : fst K → Type₀
Primitive x = (z : fst K) → ¬ (x ≡ pos 3 ℤ[ K ]· z)

private
  module A = GroupStr (snd G)
  module X = GroupStr (snd K)
  module U = TodaSuspension.Between (degree 8 3) (α₁ 4) (α₁ 7)
  E = GroupEquiv→GroupHom (Stem.step 7 0)

  abstract
    target : (j : ℕ) →
      ∣ degree (suc (suc (j + 3))) 3 ∘∙ α₁ (suc j) ∣₂ ≡ 1π' (suc (suc (suc (j + 6))))
    target j = cong (fst (π'∘∙Hom (suc (suc (j + 6))) (degree (suc (suc (j + 3))) 3))) (sym (B.step j))
      ∙ target-degree (α₁ j) 3 ∙ cong (pos 3 ℤ[ Stem.G 3 (suc j) ]·_)
        (B.step j) ∙ B.three (suc j)

    companion : T.∥ D.M.Candidate ∥₁
    companion = D.M.inhabited (Iso.fun ST.PathIdTrunc₀Iso
      (source-degree 11 3 (α₁ 4) ∙ B.three 4)) (Iso.fun ST.PathIdTrunc₀Iso (target 6))

    left : T.∥ D.L.Candidate ∥₁
    left = D.L.inhabited (Iso.fun ST.PathIdTrunc₀Iso (target 3))
      (T.rec T.squash₁ (λ { (v , t) → T.map (λ x → fst (fst x)) t }) BetaTriple.exists)

    live : (l : D.L.Candidate) → ¬ isInKer read (fst l)
    live l z = T.rec isProp⊥ (λ m → ThirdMiddle.live m
      (sym (A.·IdR _) ∙ cong (fst read (fst m) A.·_) (sym z)
       ∙ sym (pres· (snd read) (fst m) (fst l)) ∙ D.left-sum m l)) companion

    injective : (v : fst G) → isInKer E v → v ≡ 1π' 16
    injective v h = let e = fst (Stem.step 7 0) in sym (retEq e v)
      ∙ cong (invEq e) (h ∙ sym (pres1 (snd E))) ∙ retEq e _

    prim : (l : D.L.Candidate) → Primitive (X.inv (fst E (fst l)))
    prim l z p = live l (injective _
      (homPresℤ· E (fst l) (pos 80) ∙ cong (pos 80 ℤ[ K ]·_)
        (sym (GroupTheory.invInv K _) ∙ cong X.inv p)
        ∙ presinv (snd scale) (pos 3 ℤ[ K ]· z)
        ∙ cong X.inv (sym (multiply K z 80 3) ∙ Seven.period z)
        ∙ GroupTheory.inv1g K))
      where
      scale : GroupHom K K
      scale = Torsion.scale K (Cubical.Homotopy.Group.Base.π'-comm 15 {A = S₊∙ 10}) 80

abstract
  basis : T.∥ Σ[ x ∈ fst K ] L.Member x × Primitive x ∥₁
  basis = T.map (λ l → X.inv (fst E (fst l)) , U.member-at d a b
    (ordinary-degree-class 8 3) (step 4) (step 7) (fst l) (snd l) , prim l) left
