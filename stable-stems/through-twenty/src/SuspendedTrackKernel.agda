{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedTrackKernel where

-- Controlling the ambiguity of pointed nullhomotopies under
-- postcomposition and iterated suspension.

module Pinch where
  -- Compare the two pinch maps as pointed maps. A path, rather
  -- than its component, permits transport of chosen nullhomotopies.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (suspFun∙; suspFunIdFun; suspFunConst)
  open import Cubical.Homotopy.Group.Base using (∙Π)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isHom-suspMap)
  open import HigherStems.ScalarComposition using (degree)
  import StemSeven.EtaPre as Pre

  module At (n : ℕ) where
    private
      X = S₊∙ (suc n)
      Y = S₊∙ (suc (suc n))
      f = idfun∙ X

      abstract
        unit : suspMap n f ≡ idfun∙ Y
        unit = sym (Pre.With.to-normal f) ∙ λ i → suspFunIdFun i , refl

        base : suspMap n (degree n 0) ≡ degree (suc n) 0
        base = sym (Pre.With.to-normal (degree n 0)) ∙ λ i → suspFunConst (pt X) i , refl

        normalized : (k : ℕ) → suspMap n (degree n k) ≡ degree (suc n) k
        normalized zero = base
        normalized (suc k) = isHom-suspMap n f (degree n k) ∙ cong₂ ∙Π unit (normalized k)

    abstract
      ordinary : (k : ℕ) → suspFun∙ (fst (degree n k)) ≡ degree (suc n) k
      ordinary k = Pre.With.to-normal (degree n k) ∙ normalized k

module Post where
  -- A map killing πₙ₊₂ takes all pointed homotopies between two
  -- (n+1)-sphere maps to the same component. Translation moves
  -- the base of the loop to the constant map.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
  open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
  open import Cubical.Foundations.GroupoidLaws using (lUnit; lCancel)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using
    (π'Gr; π'∘∙Hom; ∙Π; -Π; ∙Π-rCancel; ∙Π-lCancel; ∙Π-lUnit; ∙Π-assoc; ∙Π∘∙)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import HigherStems.TodaNullVariation using (module Adjunct; module Post)
  open ST using (∣_∣₂)

  private
    Kills : ∀ {A B : Type₀} → (A → B) → A → Type₀
    Kills F x = (p : x ≡ x) → ∣ cong F p ∣₂ ≡ ∣ refl ∣₂

    abstract
      cancel : ∀ {A : Type₀} {b c : A} (t : b ≡ c) (r : b ≡ b) →
        sym t ∙ r ∙ t ≡ refl → r ≡ refl
      cancel {b = b} {c = c} t r e = sym (retEq R r) ∙ cong (invEq R)
        (sym (retEq L (r ∙ t)) ∙ cong (invEq L) (e ∙ sym (lCancel t)) ∙ retEq L t ∙ lUnit t)
        ∙ retEq R refl
        where
        R : (b ≡ b) ≃ (b ≡ c)
        R = compPathrEquiv t
        L : (b ≡ c) ≃ (c ≡ c)
        L = compPathlEquiv (sym t)

      via : ∀ {A B : Type₀} {F : A → B} (x : A) (U : A → A) (V : B → B) →
        ((y : A) → V (F (U y)) ≡ F y) → Kills F (U x) → Kills F x
      via {F = F} x U V hom k = subst (λ H → Kills H x) (funExt hom)
        (λ p → cong (ST.map (cong V)) (k (cong U p)))

      compare : ∀ {A B : Type₀} {F : A → B} {x y : A} → Kills F x →
        (p q : x ≡ y) → ∣ cong F p ∣₂ ≡ ∣ cong F q ∣₂
      compare {F = F} {x} k = J
        (λ y p → (q : x ≡ y) → ∣ cong F p ∣₂ ≡ ∣ cong F q ∣₂) (λ q → sym (k q))

  module At {Y Z : Pointed₀} (n : ℕ) (d : Y →∙ Z)
    (zero : (x : fst (π'Gr (suc n) Y)) → isInKer (π'∘∙Hom (suc n) d) x) where
    private
      X = S₊∙ (suc n)
      F : (X →∙ Y) → X →∙ Z
      F = d ∘∙_
      module P = Post X d
      abstract
        loops : Kills F (const∙ _ _)
        loops r = T.rec (ST.squash₂ _ _) (λ p → cong ∣_∣₂
          (cancel (snd (post∘∙ X d)) (cong F r) p))
          (Adjunct.null-loop X Z (P.loop r) (cong ∣_∣₂ (sym (P.natural r))
            ∙ zero ∣ Adjunct.map X Y r ∣₂))

        kills : (x : X →∙ Y) → Kills F x
        kills x = via x (∙Π (-Π x)) (∙Π (F x))
          (λ y → cong (∙Π (F x)) (∙Π∘∙ n (-Π x) y d) ∙ ∙Π-assoc (F x) (F (-Π x)) (F y)
            ∙ cong (λ z → ∙Π z (F y)) (sym (∙Π∘∙ n x (-Π x) d)
              ∙ cong F (∙Π-rCancel x) ∙ snd (post∘∙ X d)) ∙ ∙Π-lUnit (F y))
          (subst (Kills F) (sym (∙Π-lCancel x)) loops)
    abstract
      same : {x y : X →∙ Y} (p q : x ≡ y) → ∣ cong F p ∣₂ ≡ ∣ cong F q ∣₂
      same {x} = compare (kills x)

      transport-null : {x y : X →∙ Y} → ∣ x ∣₂ ≡ ∣ y ∣₂ →
        F y ≡ const∙ _ _ → ST.∥ F x ≡ const∙ _ _ ∥₂
      transport-null e r = T.rec→Set ST.squash₂ (λ p → ∣ cong F p ∙ r ∣₂)
        (λ p q → cong (ST.map (_∙ r)) (same p q)) (Iso.fun ST.PathIdTrunc₀Iso e)

-- Among the components attained after k suspensions choose the
-- least one. Its lifts are unique up to the kernel of Eᵏ, even
-- when the original component set has no specified enumeration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.FinSet.Base using (isFinSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
import DiagonalNull
import TodaSelection
import NullComponents
import LeastAttainedComponent as Least
open ST using (∣_∣₂; ∥_∥₂)

module At {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y) where
  open TodaSelection.Order.Along f g public
  raise : (k : ℕ) → GroupHom (G zero) (G k)
  raise zero = idGroupHom
  raise (suc k) = compGroupHom (raise k) (E k)

  private
    module Chart (k : ℕ) = NullComponents.At (F k ∘∙ R k)
    abstract
      trivial : (k : ℕ) (p q : Null k) → ∣ p ∣₂ ≡ ∣ q ∣₂ → delta k p q ≡ GroupStr.1g (snd (G k))
      trivial k p q t = T.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂
        (cong (A.map k) (cong (sym p ∙_) (sym r) ∙ lCancel p) ∙ A.unit k))
        (Iso.fun ST.PathIdTrunc₀Iso t)

      back : {H : Group₀} (k : ℕ) (p q : Null zero) (h : GroupHom (G k) H) →
        isInKer h (delta k (suspend k p) (suspend k q)) → isInKer (compGroupHom (raise k) h) (delta 0 p q)
      back zero p q h e = e
      back {H} (suc k) p q h e = back k p q (compGroupHom (E k) h)
        (sym (GroupTheory.invInv H _) ∙ cong (GroupStr.inv (snd H))
          (sym (IsGroupHom.presinv (snd h) _)
            ∙ cong (fst h) (sym (cong ∣_∣₂
              (DiagonalNull.Pair.difference (F k) (R k) (suspend k p) (suspend k q))))
            ∙ e)
          ∙ GroupTheory.inv1g H)

  abstract
    kernel : (k : ℕ) (p q : Null zero) → ∣ suspend k p ∣₂ ≡ ∣ suspend k q ∣₂ →
      isInKer (raise k) (delta 0 p q)
    kernel k p q t = back k p q idGroupHom (trivial k (suspend k p) (suspend k q) t)

  module Select {m : ℕ} (k : ℕ) (finite : isFinSet (fst (G zero))) (labels : fst (G k) ≃ Fin m)
    (exists : T.∥ Null zero ∥₁) (origin : ∥ Null k ∥₂) where
    private
      source : isFinSet ∥ Null zero ∥₂
      source = T.rec isPropIsFinSet (λ p → EquivPresIsFinSet (Chart.chart zero ∣ p ∣₂) finite) exists
      module L = Least.At (suspend k) source (compEquiv (invEquiv (Chart.chart k origin)) labels) exists
    open L public using (Selected; attained)

    abstract
      difference : (p q : Selected) → isInKer (raise k) (delta zero (fst p) (fst q))
      difference p q = kernel k (fst p) (fst q) (L.same p q)
