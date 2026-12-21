{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangSource where

-- Refine α to the component of a representative with a specified
-- path on the highest cell. The relation in π₁₅(S¹²) can be used
-- coherently because π₁₆(S¹²) vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (η; ν; η³≡12ν)
open import MuProduct using (module Triple)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (target-degree)
open import HopfLiftDesuspension using (suspend-composite-at)
open import NinthStemCandidate using (middle)
open import MooreEtaCell using (Y; i; η₁₂; attaching; inc)
open import ChangPair using (module Upper)
open import ChangLetters using (module Four; α; α-mid; α-top)
import ChangDetection as D
import ChangLift as L
import ChangPaths
import StemSeven.EtaPre as Pre

P₁ = Upper.project
square = η 11 ∘∙ η 12
Rep = Σ[ a ∈ (S₊∙ 16 →∙ Y) ] (∣ a ∣₂ ≡ α) × (P₁ ∘∙ a ≡ square)

private
  module A = GroupStr (snd Four.B)
  h = η 10 ∘∙ η 11
  g₀ = pos 6 ℤ[ L.Four.G ]· ∣ ν 7 ∣₂

  module At (g : S₊∙ 15 →∙ S₊∙ 12) (e : η₁₂ ∘∙ h ≡ middle ∘∙ g) where
    module F = Four.Fill h g e
    abstract
      matches : P₁ ∘∙ F.lift ≡ square
      matches = ΣPathP (funExt eq , sym (rUnit refl))
        ∙ Pre.With.to-normal h ∙ suspend-composite-at 13 14 (η 10) (η 11)
        where
        eq : (x : typ (S₊∙ 16)) → fst P₁ (fst F.lift x) ≡ fst (suspFun∙ (fst h)) x
        eq north = refl
        eq south = refl
        eq (merid x j) k = (cong-∙ (fst P₁) (P.push (fst h x))
          (cong (fst inc) (cong (fst i) (cong (λ f → fst f x) e) ∙ sym (P.push (fst g x))))
          ∙ sym (rUnit (merid (fst h x)))) k j

    make : ∣ g ∣₂ ≡ g₀ → Rep
    make q = F.lift , D.Four.joint ∣ F.lift ∣₂ α
      (F.first ∙ cong A.inv (cong (fst L.Four.project₁) q
        ∙ homPresℤ· L.Four.project₁ ∣ ν 7 ∣₂ (pos 6)) ∙ sym α-mid)
      (cong ∣_∣₂ matches ∙ sym α-top) , matches

  abstract
    link : fst L.Four.t ∣ h ∣₂ ≡ fst L.Four.d g₀
    link = cong ∣_∣₂ (sym (∘∙-assoc (η 9) (η 10) (η 11))) ∙
      Triple.suspend 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
        (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν) 7
      ∙ multiply L.Four.G ∣ ν 7 ∣₂ 6 2
      ∙ cong (pos 6 ℤ[ L.Four.G ]·_) (sym (target-degree (ν 6) 2))
      ∙ sym (homPresℤ· L.Four.d ∣ ν 7 ∣₂ (pos 6))

    via : (v : fst L.Four.G) → v ≡ g₀ → ∥ Rep ∥₂
    via = ST.elim (λ _ → isSetΠ λ _ → ST.squash₂) λ g q →
      ST.map (λ e → At.make g e q)
        (ChangPaths.Equal.choose {n = 14} (S₊∙ 12) (fourth-stem 6)
          (η₁₂ ∘∙ h) (middle ∘∙ g) (link ∙ cong (fst L.Four.d) (sym q)))

selected : ∥ Rep ∥₂
selected = via g₀ refl
