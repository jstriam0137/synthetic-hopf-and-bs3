{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.ReflectionTorsion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (+-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPathP; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

-- A homotopy from the source-reflected map to the original map
-- makes its class self-inverse. Simple connectivity of the target
-- supplies the pointed homotopy under the proposition being proved.
module On (n m : ℕ) (f : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc (suc m)))) where
  private
    G = π'Gr (suc n) (S₊∙ (suc (suc (suc m))))
    module G = GroupStr (snd G)
    y = ST.∣ f ∣₂

    abstract
      inverse-map : fst (-Π f) ≡ fst f ∘ invSphere'
      inverse-map = funExt λ { north → refl ; south → refl ; (merid a i) → refl }

      self-inverse : fst f ∘ invSphere' ≡ fst f → G.inv y ≡ y
      self-inverse fixed = T.rec (G.is-set _ _) (λ p → cong ST.∣_∣₂ (ΣPathP (path , p)))
        (Iso.inv propTruncTrunc1Iso (fst (isConnectedSubtr 1 (suc m)
          (subst (λ j → isConnected j Marks) (sym (+-comm (suc m) 1))
          (isConnectedPathP (suc (suc m)) {A = λ i → path i (ptSn (suc (suc n))) ≡ ptSn (suc (suc (suc m)))}
            (isConnectedPathSⁿ (suc (suc m)) (fst f (ptSn (suc (suc n)))) (ptSn (suc (suc (suc m)))))
            (snd (-Π f)) (snd f))))))
        where
        path : fst (-Π f) ≡ fst f
        path = inverse-map ∙ fixed
        Marks : Type₀
        Marks = PathP (λ i → path i (ptSn (suc (suc n))) ≡ ptSn (suc (suc (suc m)))) (snd (-Π f)) (snd f)

  abstract
    twice : fst f ∘ invSphere' ≡ fst f → pos 2 ℤ[ G ]· y ≡ G.1g
    twice fixed = cong (y G.·_) (G.·IdR y ∙ sym (self-inverse fixed)) ∙ G.·InvR y
