{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryRimLine where

-- A primitive class on the S¹⁰ axis is detected modulo three.
-- The same detector kills products that come from the degree-eleven
-- boundary. No stability hypothesis beyond the two suspensions is used.
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq)
import Cubical.Data.Empty
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; suspFun)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RimReadout using (H; r; j)
import CubicJamesDescent
import RimReadout
import RimRetraction as Axis
import StemSeven.EtaPre as Pre
import CyclicResidueTest
open IsGroupHom
open ST using (∣_∣₂)

p = M.Q.fib→A 9

module Degree (n : ℕ) where
  module Read = RimReadout.Degree (suc n)
  open Read using (D; E; F; K)
  open CubicJamesDescent.Degree n using (J₂; Z₀; module V)

  DetectsIn : Group₀ → fst H → Type₀
  DetectsIn Z v = (g : GroupHom H Z)
    → ((x : fst H) → pos 3 ℤ[ Z ]· fst g x ≡ GroupStr.1g (snd Z))
    → ((a : π' 10 (S₊∙ 7)) → isInKer g (fst r a))
    → (u : fst H) → fst p u ≡ fst p v → isInKer g u → (x : fst H) → isInKer g x

  Detects = DetectsIn D
  Live : fst K → ℕ → Type₀
  Live z c = ¬ (pos c ℤ[ K ]· z ≡ 1π' (3 + n))
  shift = suspMapπ'Hom {A = S₊∙ 9} (suc n)

  module Through (δ : GroupHom J₂ F) (δ₀ : GroupHom (π'Gr 10 M.stage) H)
    (natural : (a : S₊∙ (2 + n) →∙ S₊∙ 9) (x : π' 11 M.stage) →
      fst δ (fst (Pre.With.At.by (suspMap (suc n) a) M.stage) x)
      ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
    (zero : (x : π' 11 M.stage) → isInKer p (fst δ₀ x))
    {P Z : Group₀} (k : ℕ) (e : GroupEquiv (ℤGroup/ suc k) P)
    (column : GroupHom D P) (s : GroupHom P Z)
    (three : (x : fst P) → pos 3 ℤ[ Z ]· fst s x ≡ GroupStr.1g (snd Z))
    (onto : isSurjective shift)
    (base : Axis.fold north ≡ north) (w : S₊∙ 10 →∙ M.Q.fib)
    (mark : Axis.fold ∘ suspFun (fst (j ∘∙ w)) ≡ idfun _)
    (v : S₊∙ 10 →∙ M.Q.fib) (detects : DetectsIn Z ∣ v ∣₂) where
    private
      module R = Read.On base
      row = compGroupHom R.read column
      ℓ = compGroupHom row s
      module A = GroupStr (snd Z)
      module Test = CyclicResidueTest.On k e s three
      module By (a : S₊∙ (2 + n) →∙ S₊∙ 9) where
        b = Pre.With.At.by a M.Q.fib
        q = compGroupHom b row
        g = compGroupHom q s
        module A₀ = Test.Along p q ∣ v ∣₂
        abstract
          all : (u : fst H) → fst p u ≡ fst p ∣ v ∣₂ → isInKer g u → (x : fst H) → isInKer g x
          all = detects g (λ x → three (fst q x)) (λ y → cong (fst (compGroupHom column s)) (R.rim a y)
            ∙ pres1 (snd (compGroupHom column s)))

          same : (u : fst H) → fst p u ≡ fst p ∣ v ∣₂ → fst g u ≡ fst g ∣ v ∣₂
          same u q = GroupTheory.·CancelR Z (A.inv (fst g ∣ v ∣₂))
            (cong (fst g u A.·_) (sym (presinv (snd g) _))
             ∙ sym (pres· (snd g) u (B.inv ∣ v ∣₂))
             ∙ A₀.vanish all _ (pres· (snd p) u _ ∙ cong₂ X._·_ q (presinv (snd p) _) ∙ X.·InvR _)
             ∙ sym (A.·InvR _))
            where
            module B = GroupStr (snd H)
            module X = GroupStr (snd (π'Gr 9 (S₊∙ 4)))

          product : (x : π' 11 M.stage) →
            isInKer ℓ (fst δ (fst (Pre.With.At.by (suspMap (suc n) a) M.stage) x))
          product x = cong (fst ℓ) (natural a x) ∙ A₀.vanish all (fst δ₀ x) (zero x)

          live : ¬ isInKer (compGroupHom E (compGroupHom column s)) ∣ suspMap (suc n) a ∣₂ →
            ¬ isInKer g ∣ v ∣₂
          live prim k = prim (cong (fst (compGroupHom column s))
            (sym (R.section w mark ∣ suspMap (suc n) a ∣₂)) ∙ all ∣ v ∣₂ refl k ∣ w ∣₂)

    line = compGroupHom E (compGroupHom column s)
    test = ℓ
    f = compGroupHom δ ℓ
    abstract
      test-period : (x : fst F) → pos 3 ℤ[ Z ]· fst test x ≡ GroupStr.1g (snd Z)
      test-period x = three (fst row x)

      small : (x : fst J₂) → pos 3 ℤ[ Z ]· fst f x ≡ GroupStr.1g (snd Z)
      small x = three (fst row (fst δ x))

      products : (z : Z₀) (x : π' 11 M.stage) → isInKer f (fst (Pre.With.At.by z M.stage) x)
      products z x = T.rec (A.is-set _ _) (λ { (v , t) → all v t }) (onto ∣ z ∣₂)
        where
        join : fst K → π' 11 M.stage → fst J₂
        join = ST.rec (Cubical.Foundations.HLevels.isSetΠ λ _ → ST.squash₂)
          (λ a → fst (Pre.With.At.by a M.stage))
        all : (u : π' (2 + n) (S₊∙ 9)) → fst shift u ≡ ∣ z ∣₂ →
          isInKer f (fst (Pre.With.At.by z M.stage) x)
        all = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → A.is-set _ _)) λ a t →
          cong (fst f) (sym (cong (λ u → join u x) t))
            ∙ By.product a x

      same : (z : fst K) (u : S₊∙ 10 →∙ M.Q.fib) → fst p ∣ u ∣₂ ≡ fst p ∣ v ∣₂ →
        fst ℓ (fst (π'∘∙Hom (2 + n) u) z) ≡ fst ℓ (fst (π'∘∙Hom (2 + n) v) z)
      same z u e = T.rec (A.is-set _ _) (λ { (t , h) →
        cong (fst ℓ) (sym (cong (fst (π'∘∙Hom (2 + n) u)) h)) ∙ all t
        ∙ cong (fst ℓ) (cong (fst (π'∘∙Hom (2 + n) v)) h) }) (onto z)
        where
        all : (t : π' (2 + n) (S₊∙ 9)) →
          fst ℓ (fst (π'∘∙Hom (2 + n) u) (fst shift t)) ≡
          fst ℓ (fst (π'∘∙Hom (2 + n) v) (fst shift t))
        all = ST.elim (λ _ → isProp→isSet (A.is-set _ _)) λ a → By.same a ∣ u ∣₂ e

      axis : (z : fst K) → ¬ isInKer line z →
        ¬ isInKer ℓ (fst (π'∘∙Hom (2 + n) v) z)
      axis z t bad = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , u) → all v u t bad }) (onto z)
        where
        all : (u : π' (2 + n) (S₊∙ 9)) → fst shift u ≡ z → ¬ isInKer line z →
          ¬ isInKer ℓ (fst (π'∘∙Hom (2 + n) v) z)
        all = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ →
          Cubical.Data.Empty.isProp⊥)) λ a h nz k →
          By.live a (subst (λ z → ¬ isInKer line z) (sym h) nz) (cong (fst ℓ) (cong (fst (π'∘∙Hom (2 + n) v)) h) ∙ k)

  module At (δ : GroupHom J₂ F) (δ₀ : GroupHom (π'Gr 10 M.stage) H)
    (natural : (a : S₊∙ (2 + n) →∙ S₊∙ 9) (x : π' 11 M.stage) →
      fst δ (fst (Pre.With.At.by (suspMap (suc n) a) M.stage) x)
      ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
    (zero : (x : π' 11 M.stage) → isInKer p (fst δ₀ x))
    (k c : ℕ) (size : 3 · c ≡ suc k)
    (e : GroupEquiv (ℤGroup/ suc k) K)
    (step : isEquiv (fst E)) (onto : isSurjective shift)
    (base : Axis.fold north ≡ north) (w : S₊∙ 10 →∙ M.Q.fib)
    (mark : Axis.fold ∘ suspFun (fst (j ∘∙ w)) ≡ idfun _)
    (v : S₊∙ 10 →∙ M.Q.fib) (detects : Detects ∣ v ∣₂) where
    private
      e' = compGroupEquiv e ((fst E , step) , snd E)
      module C = Chart k D e'
      s = Torsion.scale D (π'-comm (2 + n) {A = S₊∙ 11}) c
      abstract
        three : (x : fst D) → pos 3 ℤ[ D ]· fst s x ≡ 1π' (4 + n)
        three x = sym (multiply D x 3 c) ∙ cong (λ j → pos j ℤ[ D ]· x) size ∙ C.period x

      module T₀ = Through δ δ₀ natural zero k e' idGroupHom s three onto base w mark v detects

    open T₀ public using (test; f; test-period; small; products)
    abstract
      axis : (z : fst K) → Live z c →
        ¬ isInKer test (fst (π'∘∙Hom (2 + n) v) z)
      axis z t = T₀.axis z λ k → t (sym (retEq e₁ (pos c ℤ[ K ]· z))
        ∙ cong (invEq e₁) (homPresℤ· E z (pos c) ∙ k ∙ sym (pres1 (snd E)))
        ∙ retEq e₁ (1π' (3 + n)))
        where
        e₁ : fst K Cubical.Foundations.Equiv.≃ fst D
        e₁ = fst E , step
