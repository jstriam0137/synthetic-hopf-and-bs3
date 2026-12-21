{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthBetaFibre where

-- The Toda bracket on S⁵ is exactly the fibre of β₁ on S⁷.
-- Translation by its common triple cycles its three members. In
-- particular the sign fixed by the double suspension does not
-- select one of the three possible order-nine generators.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.CyclicPower using (module Generated)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; E₅; E₆)
open import TenthComplete using (module Lower)
open import BetaOne using (α₁)
open import BetaFive using (Member; Candidate; exists; image; triple)
import BetaSeven
import BetaTriple
import JamesOddLower
import FifthInjection
import CyclicTests
import TodaCoset
open IsGroupHom using (pres·; presinv; pres1)

K = kerGroup to-seven
private
  module G = GroupStr (snd (A 5))
  module H = GroupStr (snd (A 7))
  module Coset = TodaCoset.For (α₁ 0) (α₁ 3) (α₁ 6)
  read : Candidate → fst (A 5)
  read c = pos 3 ℤ[ A 5 ]· fst c
  select = T.rec→Set G.is-set read BetaTriple.independent

opaque
  δ : fst (A 5)
  δ = select exists

opaque
  unfolding δ
  computes : (x : fst (A 5)) → Member x → δ ≡ pos 3 ℤ[ A 5 ]· x
  computes x p = cong select (T.squash₁ exists T.∣ x , p ∣₁)

  nonzero : ¬ (δ ≡ 1π' 15)
  nonzero q = T.rec Empty.isProp⊥ (λ { (x , p) →
    Lower.order-nine x p (sym (computes x p) ∙ q) }) exists

  killed : isInKer to-seven δ
  killed = T.rec (H.is-set _ _) (λ { (x , p) →
    cong (fst to-seven) (computes x p) ∙ homPresℤ· to-seven x (pos 3)
      ∙ cong (pos 3 ℤ[ A 7 ]·_) (image x p) ∙ BetaSeven.three }) exists

  indeterminacy : isInIm Coset.post δ
  indeterminacy = T.rec T.squash₁ (λ { (x , p) →
    subst (isInIm Coset.post) (sym (computes x p)) (triple x p) }) exists

private
  module U = GroupStr (snd K)
  module Six = Chart 2 (kerGroup E₆) Lower.kernel-chart
  j : GroupHom K (A 5)
  j = fst , makeIsGroupHom (λ _ _ → refl)
  d : fst K
  d = δ , killed
  module C = Generated K d 2 (kerGroup≡ to-seven
    (homPresℤ· j d (pos 3) ∙ JamesOddLower.triple-kernel δ killed))
  hit : ¬ (C.map (1 , tt) ≡ U.1g)
  hit q = nonzero (cong fst (sym (U.·IdR d) ∙ q))
  module Test = CyclicTests.Test.For 2 (1 , tt) (1 , tt) tt C.hom hit hit

  abstract
    small : Bound 3 (fst K)
    small l f = T.map (λ { (c , p) → c , λ i k q → kerGroup≡ to-seven
      (isInjective→isMono E₅ FifthInjection.injective
        {x = fst (f i)} {y = fst (f k)} (cong fst (p i k q))) })
      (Six.bound l (λ i → fst E₅ (fst (f i)) , snd (f i)))

opaque
  kernel : GroupEquiv (ℤGroup/ 3) K
  kernel = Test.chart small

opaque
  unfolding kernel
  at-one : fst (fst (fst kernel) (1 , tt)) ≡ δ
  at-one = cong fst (U.·IdR d)

  all-shifts : (a : fst K) → isInIm Coset.post (fst a)
  all-shifts a = T.map (λ { (v , q) → k ℤ[ Coset.R ]· v ,
    homPresℤ· Coset.post v k ∙ cong (k ℤ[ A 5 ]·_) q
      ∙ sym (homPresℤ· j d k) ∙ cong fst (secEq (fst kernel) a) }) indeterminacy
    where
    k : Cubical.Data.Int.Base.ℤ
    k = pos (fst (invEq (fst kernel) a))

private
  module RightTranslation {m n : ℕ} {Y Z : Pointed₀}
    (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    module Action = TodaCoset.For f g h
    module M = GroupStr (snd Action.G)
    opaque
      apply : (c : Action.B.K.Candidate) (a : fst Action.G) → isInIm Action.post a →
        Action.B.K.Member (fst c M.· a)
      apply c a = T.rec T.squash₁ (λ { (v , q) → subst Action.B.K.Member
        (cong₂ M._·_ (pres1 (snd Action.pre)) (cong (fst c M.·_) q) ∙ M.·IdL _)
        (Action.translate c (GroupStr.1g (snd Action.L)) v) })

opaque
  translate : (c : Candidate) (a : fst K) → Member (fst c G.· fst a)
  translate c a = RightTranslation.apply (α₁ 0) (α₁ 3) (α₁ 6) c (fst a) (all-shifts a)

open import CyclicSubgroup using (module Orbit)
private
  module Full = Orbit to-seven BetaSeven.β₁ Member (λ _ → T.squash₁) image translate

fibre : (y : fst (A 5)) → Member y ≡ (fst to-seven y ≡ BetaSeven.β₁)
fibre = Full.fibre exists

enumerate : Candidate → Fin 3 ≃ Candidate
enumerate c = compEquiv (fst kernel) (Full.At.action c)

opaque
  three-members : T.∥ Fin 3 ≃ Candidate ∥₁
  three-members = T.map enumerate exists

  not-unique : ¬ isProp Candidate
  not-unique unique = T.rec Empty.isProp⊥ (λ e → snotz (cong fst
    (sym (retEq e (1 , tt)) ∙ cong (invEq e) (unique _ _) ∙ retEq e (0 , tt)))) three-members
