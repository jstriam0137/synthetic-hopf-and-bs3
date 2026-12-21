{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimColumns where

-- The two low columns needed to extend the rim by a 10-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; toSuspPointed; north)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Iso)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compSurjective; GroupEquiv→GroupHom; invGroupEquiv; compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SuspendedClasses using (step)
open import StableSecond using (second-stem)
open import StemSeven.SquareTests using (η²)
open import StemSeven.TwoRims using (four)
import QuaternionicAxes as Axis
import RimSphere as R
open ST using (∣_∣₂)
open IsGroupHom

-- A nonzero homomorphism out of C₂ is injective.
abstract
  from-two : {A B : Group₀} (c : GroupEquiv (ℤGroup/ 2) A) →
    (h : GroupHom A B) (a : fst A) → ¬ isInKer h a → isInjective h
  from-two {A} c h a live x p =
    test (invEq (fst c) x) (invEq (fst c) a) (secEq (fst c) x) (secEq (fst c) a)
    where
    test : (s t : Fin 2) → fst (fst c) s ≡ x → fst (fst c) t ≡ a → x ≡ GroupStr.1g (snd A)
    test (0 , _) _ q _ = sym q ∙ pres1 (snd c)
    test (1 , _) (0 , _) _ r = Empty.rec (live (cong (fst h) (sym r ∙ pres1 (snd c)) ∙ pres1 (snd h)))
    test (1 , _) (1 , _) q r = Empty.rec (live (cong (fst h) (sym r ∙ q) ∙ p))
    test (1 , _) (2 , ()) _ _
    test (2 , ()) _ _ _

  mono : isInjective (π'∘∙Hom 8 R.M.rim)
  mono = from-two (second-stem 3) (π'∘∙Hom 8 R.M.rim) ∣ η² ∣₂
    (λ p → four (cong (fst (R.M.Q.fib→A 8)) p ∙ pres1 (snd (R.M.Q.fib→A 8))))

-- A surjective homomorphism from a sphere's degree group gives
-- a spherical generator, without choosing an orientation.
abstract
  spherical : (n k : ℕ) {X : Pointed₀}
    (h : GroupHom (π'Gr k (S₊∙ (suc k))) (π'Gr n X)) → isSurjective h →
    T.∥ Σ[ g ∈ (S₊∙ (suc n) →∙ X) ] isSurjective (π'∘∙Hom n g) ∥₁
  spherical n k {X} h onto = choose (fst h ∣ idfun∙ _ ∣₂) refl
    where
    choose : (a : fst (π'Gr n X)) → fst h ∣ idfun∙ _ ∣₂ ≡ a →
      T.∥ Σ[ g ∈ (S₊∙ (suc n) →∙ X) ] isSurjective (π'∘∙Hom n g) ∥₁
    choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
      λ g e → T.∣ g , (λ y → T.map (λ { (v , t) →
        let z , r = πₙ'Sⁿ-gen-by-idfun k v
        in z ℤ[ π'Gr n (S₊∙ (suc n)) ]· ∣ idfun∙ _ ∣₂ ,
          homPresℤ· (π'∘∙Hom n g) ∣ idfun∙ _ ∣₂ z
          ∙ cong (z ℤ[ π'Gr n X ]·_) (cong ∣_∣₂ (∘∙-idˡ g) ∙ sym e)
          ∙ sym (homPresℤ· h ∣ idfun∙ _ ∣₂ z) ∙ cong (fst h) (sym r) ∙ t })
        (onto y)) ∣₁

private
  Y = Susp∙ (Susp^' 7 (typ R.W))
  d = fst Axis.b ∘ fst (toSuspPointed (S₊∙ 3))
  pushed : S₊∙ 11 →∙ Y
  pushed = up 8 d , refl

  abstract
    connected : isConnectedFun 14 (fst pushed)
    connected = cf-up 8 6 d (isConnectedComp (fst Axis.b) _ 6
      (isConnectedFunSubtr 6 1 _ Axis.b-connected)
      (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3)))

  chart : fst R.quotient north ≡ north → GroupEquiv (π'Gr 10 Y) (π'Gr 9 R.Q)
  chart p = invGroupEquiv (compGroupEquiv (step R.Q 9 9 R.connected (8 , refl))
    (π'Iso {A = Susp∙ (typ R.Q)} {B = Y} 10 (R.quotient , p)))

abstract
  generator : T.∥ Σ[ g ∈ (S₊∙ 10 →∙ R.Q) ] isSurjective (π'∘∙Hom 9 g) ∥₁
  generator = Tr.rec T.squash₁ (λ p →
    let e = chart p
        a = π'∘∙Hom 10 pushed
        b = GroupEquiv→GroupHom e
    in spherical 9 10 (compGroupHom a b) (compSurjective a b
      (post-surjective 10 pushed (isConnectedFunSubtr 12 2 _ connected))
      (λ y → T.∣ invEq (fst e) y , secEq (fst e) y ∣₁)))
    (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (c-up 8 4 Axis.y-connected))
      (fst R.quotient north) north))
