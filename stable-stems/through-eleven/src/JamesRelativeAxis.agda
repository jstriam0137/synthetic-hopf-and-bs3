{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesRelativeAxis where

-- A genuine three-primary relative class, already visible in J₂(S⁴).
-- Its survival under passage to ΩS⁵ is a separate question.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; toSuspPointed)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.TwoValues using (module Cyclic)
open import MuClassification using (C₂; K; thirteen-four)
open import FiveImage using (q; sphere; ν₁₁; z; Fibre; H)
open import JamesSphericalPair using (X; Z; unit; Quiet; Split; split)
import StemSeven.JamesBottomCover as Cover
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesReading as J
import StableStems.Third as Third
import BetaOne as Beta

V = π'Gr 13 X
W = π'Gr 13 Z
forget = J.Q.fib→A 13
w = pos 16 ℤ[ H ]· z

private
  open IsGroupHom
  module C = Cyclic 22 (Third.third-stem 6) ∣ ν₁₁ ∣₂ (Third.third-stem-at-one 6)
  into = π'∘∙Hom 12 B.bottom-comparison
  δ = B.L.B→fib 12
  PW = π'Gr 12 B.L.fib
  U = π'Gr 12 (S₊∙ 4)

  abstract
    connected : isConnectedFun 16 (fst unit)
    connected = isConnectedComp (fst (Ω→ (toSuspPointed (S₊∙ 12)))) (fst (toSuspPointed X)) 16
      (isConnectedΩ→ 16 (toSuspPointed (S₊∙ 12))
        (isConnectedFunSubtr 17 7 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12))))
      (isConnectedFunSubtr 16 6 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11)))

    bit : (i : fst C₂) → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)
    bit = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)} refl refl

    two : (x : fst U) → pos 2 ℤ[ U ]· x ≡ 1π' 13
    two x = T.rec (ST.squash₂ _ _) (λ e →
      cong (pos 2 ℤ[ U ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
      ∙ cong (fst (fst e)) (triple (invEq (fst e) x)) ∙ pres1 (snd e)) thirteen-four
      where
      triple : (v : fst C₂ × fst K) →
        pos 2 ℤ[ DirProd C₂ K ]· v ≡ ((0 , tt) , (0 , tt) , (0 , tt))
      triple (a , b , c) = ≡-× (bit a) (≡-× (bit b) (bit c))

    lift-double : (u : fst H) → isInIm q (pos 2 ℤ[ H ]· u)
    lift-double u = B.L.Ker-B→fib⊂Im-A→B 12 _ (homPresℤ· δ u (pos 2)
      ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ PW ]·_) (sym t)
        ∙ sym (homPresℤ· into v (pos 2)) ∙ cong (fst into) (two v) ∙ pres1 (snd into) })
        (post-surjective 12 B.bottom-comparison B.bottom-comparison-connected (fst δ u)))

module Read (l : B.C →∙ Z) (quiet : Quiet l) where
  test = π'∘∙Hom 13 l
  total = compGroupHom sphere test
  private
    module A = GroupStr (snd W)

    abstract
      vanishes : (y : typ J.Q.fib) → fst y ≡ pt J.stage →
        fst l (fst B.quote-bottom y) ≡ refl
      vanishes (x , p) e = cong (λ z → fst l (fst B.quote-bottom z))
        (cong (x ,_) (lUnit p) ∙ (λ i → e i , (λ j → fst J.collapse (e (i ∧ ~ j))) ∙ p))
        ∙ quiet _

  abstract
    drop : (u : fst Fibre) → isInKer forget u → isInKer test (fst q u)
    drop = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ f p →
      T.rec (ST.squash₂ _ _) (λ e → cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
          vanishes (fst f x) (λ i → fst (e i) x)))) (Iso.fun ST.PathIdTrunc₀Iso p)

    nonzero : (v : X →∙ B.C) → l ∘∙ v ≡ unit → ¬ isInKer test w
    nonzero v eq z₀ = T.rec isProp⊥ (λ { (c , h) →
      ST.elim (λ y → isProp→isSet (isPropΠ {A = fst (π'∘∙Hom 10 Cover.spherical-cover) y ≡ ∣ v ∣₂} (λ _ → isProp⊥))) (λ a r →
        Beta.nonzero 6 (post-injective 13 unit connected _
          (cong (λ u → fst (π'∘∙Hom 13 u) ∣ Beta.α₁ 6 ∣₂) (sym eq)
            ∙ link a r))) c h }) (Cover.cover-onto ∣ v ∣₂)
      where
      annihilate : (x : fst V) → pos 16 ℤ[ W ]· fst total x ≡ A.1g
      annihilate x = cong (pos 16 ℤ[ W ]·_) (cong (fst total) (C.expand x)
          ∙ homPresℤ· total ∣ ν₁₁ ∣₂ (pos (C.coefficient x)))
        ∙ sym (multiply W (fst total ∣ ν₁₁ ∣₂) 16 (C.coefficient x))
        ∙ cong (λ n → pos n ℤ[ W ]· fst total ∣ ν₁₁ ∣₂)
          (Cubical.Data.Nat.·-comm 16 (C.coefficient x))
        ∙ multiply W (fst total ∣ ν₁₁ ∣₂) (C.coefficient x) 16
        ∙ cong (pos (C.coefficient x) ℤ[ W ]·_) (sym (homPresℤ· test z (pos 16)) ∙ z₀)
        ∙ rUnitℤ· W (pos (C.coefficient x))

      via : (u : X →∙ B.C) → ∣ u ∣₂ ≡ ∣ v ∣₂ → ∣ l ∘∙ (v ∘∙ ν₁₁) ∣₂ ≡ ∣ l ∘∙ (u ∘∙ ν₁₁) ∣₂
      via u r = cong (ST.map (λ a → l ∘∙ (a ∘∙ ν₁₁))) (sym r)

      link : (a : X →∙ X) → ∣ Cover.spherical-cover ∘∙ a ∣₂ ≡ ∣ v ∣₂ →
        fst (π'∘∙Hom 13 (l ∘∙ v)) ∣ Beta.α₁ 6 ∣₂ ≡ A.1g
      link a r = cong (fst (π'∘∙Hom 13 (l ∘∙ v))) (Beta.α₁-class 6)
        ∙ homPresℤ· (π'∘∙Hom 13 (l ∘∙ v)) ∣ ν₁₁ ∣₂ (pos 16)
        ∙ cong (pos 16 ℤ[ W ]·_) (cong ∣_∣₂ (∘∙-assoc l v ν₁₁) ∙ via (Cover.spherical-cover ∘∙ a) r
          ∙ cong (λ t → ∣ l ∘∙ t ∣₂) (∘∙-assoc Cover.spherical-cover a ν₁₁))
        ∙ annihilate ∣ a ∘∙ ν₁₁ ∣₂

abstract
  lifts : isInIm q w
  lifts = subst (isInIm q) (sym (multiply H z 2 8)) (lift-double (pos 8 ℤ[ H ]· z))

  survives : (x : fst Fibre) → fst q x ≡ w → ¬ isInKer forget x
  survives x p f = T.rec isProp⊥ (λ { (v , l , e , t) →
    Read.nonzero l t v e (cong (fst (Read.test l t)) (sym p) ∙ Read.drop l t x f) }) split
