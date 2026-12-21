{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LiftDegreeNull where

-- Lift a null component along a map with surjective next homotopy
-- group and a free cyclic kernel. A second null, for g followed on
-- the right by a degree k, gives a Toda value. Its integral coordinate
-- fixes the ambiguity within the specified component of the image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.TodaNullVariation using (module Adjunct)
import HigherStems.Toda as Toda
import FreeKernel
import TodaDegreeVariation
import PostNull
open ST using (∣_∣₂; ∥_∥₂)

module Over {n : ℕ} {Y Z : Pointed₀}
  (h : Y →∙ Z)
  (let H = π'Gr (suc (suc n)) Y)
  (let B = π'Gr (suc (suc n)) Z)
  (let read = π'∘∙Hom (suc (suc n)) h)
  (onto : isSurjective read)
  (axis : GroupHom ℤGroup H) (mono : isInjective axis)
  (kill : (i : ℤ) → isInKer read (fst axis i))
  (spans : (x : fst H) → isInKer read x → isInIm axis x)
  (m : ℕ) (bound : (x : fst B) → pos m ℤ[ B ]· x ≡ GroupStr.1g (snd B))
  (k s : ℕ) (size : pos k · pos m ≡ pos (suc s)) where

  module F = FreeKernel.Along (π'-comm (suc n) {A = Y}) read axis mono kill spans m bound
  module N = F.Normalize k s size

  module At {C : Pointed₀} (f : C →∙ Y) (g : S₊∙ (suc (suc n)) →∙ C) where
    module V = Toda.Bracket f g (degree (suc n) k)
    module P = PostNull.On h (f ∘∙ g)
    private
      module L = Adjunct (S₊∙ (suc (suc n))) Y
      module D = TodaDegreeVariation.At f g k

      cl : P.Loop → fst H
      cl r = ∣ L.map r ∣₂

      opaque
        represent : (z : fst H) → T.∥ Σ[ r ∈ P.Loop ] cl r ≡ z ∥₁
        represent = ST.elim (λ _ → isProp→isSet T.squash₁)
          λ a → T.∣ Iso.inv L.comparison a , cong ∣_∣₂ (Iso.sec L.comparison a) ∣₁

    module With (base : T.∥ V.LeftNull ∥₁) (target : P.Target) (q : V.RightNull) where
      Good = Σ[ p ∈ V.LeftNull ] (P.send p ≡ target) × N.Normal (V.value (p , q))

      private
        opaque
          change : (p : V.LeftNull) (r : P.Loop) (i : ℤ) → cl r ≡ fst axis i →
            V.value (p ∙ sym r , q) ≡ N.move i (V.value (p , q))
          change p r i e = D.translate p q r ∙ cong
            (λ t → GroupStr._·_ (snd H) (pos k ℤ[ H ]· t) (V.value (p , q))) e

          normalize : (p : V.LeftNull) → P.send p ≡ target → T.∥ Good ∥₁
          normalize p e = T.map put (represent (fst axis i))
            where
            i : ℤ
            i = fst (N.adjust (V.value (p , q)))
            put : (Σ[ r ∈ P.Loop ] cl r ≡ fst axis i) → Good
            put (r , t) = (p ∙ sym r) , transport (sym (P.preserves p r))
              (cong (fst read) t ∙ kill i) ∙ e , subst N.Normal (sym (change p r i t))
                (snd (N.adjust (V.value (p , q))))

          unique : (p : V.LeftNull) (r : P.Loop) → P.send (p ∙ sym r) ≡ P.send p →
            N.Normal (V.value (p , q)) → N.Normal (V.value (p ∙ sym r , q)) → ∣ p ∣₂ ≡ ∣ p ∙ sym r ∣₂
          unique p r e u v = T.rec (ST.squash₂ _ _) use (spans (cl r) (transport (P.preserves p r) e))
            where
            use : (Σ[ i ∈ ℤ ] fst axis i ≡ cl r) → ∣ p ∣₂ ≡ ∣ p ∙ sym r ∣₂
            use (i , t) = T.rec (ST.squash₂ _ _) (λ w → cong ∣_∣₂ (rUnit p
              ∙ cong (λ z → p ∙ sym z) (sym w))) (L.null-loop r (sym t ∙ cong (fst axis)
                (N.unique i (V.value (p , q)) u (subst N.Normal (change p r i (sym t)) v)) ∙ IsGroupHom.pres1 (snd axis)))

          same : (a b : Good) → ∣ fst a ∣₂ ≡ ∣ fst b ∣₂
          same (p , e , u) (p′ , e′ , u′) =
            unique p r (cong P.send t ∙ e′ ∙ sym e) u
              (subst (λ z → N.Normal (V.value (z , q))) (sym t) u′) ∙ cong ∣_∣₂ t
            where
            r : P.Loop
            r = sym (sym p ∙ p′)
            t : p ∙ sym r ≡ p′
            t = assoc p (sym p) p′ ∙ cong (_∙ p′) (rCancel p) ∙ sym (lUnit p′)

      exists : T.∥ Good ∥₁
      exists = T.rec T.squash₁ (λ { (p , e) → normalize p e }) (P.onto onto base target)

      chosen : ∥ V.LeftNull ∥₂
      chosen = T.rec→Set ST.squash₂ (λ a → ∣ fst a ∣₂) same exists

    select : T.∥ V.LeftNull ∥₁ → P.Target → ∥ V.RightNull ∥₂ → ∥ V.LeftNull ∥₂
    select base target = ST.rec ST.squash₂ λ q → With.chosen base target q
