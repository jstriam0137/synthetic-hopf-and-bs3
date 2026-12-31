{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundedKernel where

-- On a bounded source the lifting square for multiplication by p
-- also reflects zero on p-torsion. Restrict divisibility to the kernel
-- before cancelling, so no exponent is needed on the target.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import RelativeMultiple using (Killed; Divisible)
open import PrimaryVanishing using (Free)
open import MultipleLift using (Divides)
open import ThreeByThree using (send; Reflects)
open import PrimeTransfer using (Reduced)
import BoundedDivision

module At (p : ℕ) {G H : Group₀} (f : GroupHom G H)
  (d : Divides p f) (bound : T.∥ Σ[ k ∈ ℕ ] Killed (suc k) G ∥₁) where
  private
    K = kerGroup f
    j : GroupHom K G
    j = fst , makeIsGroupHom (λ _ _ → refl)

    abstract
      divide : Divisible p K
      divide x = T.map (λ { (v , t , r) → (v , r) , kerGroup≡ f
        (homPresℤ· j (v , r) (pos p) ∙ t) })
        (d (fst x) (GroupStr.1g (snd H)) (rUnitℤ· H (pos p) ∙ sym (snd x)))

      free : Free p K
      free x t = T.rec (GroupStr.is-set (snd K) _ _) (λ { (k , a) →
        BoundedDivision.On.cancel p K divide k (λ v → kerGroup≡ f
          (homPresℤ· j v (pos (suc k)) ∙ a (fst v))) x t }) bound

  abstract
    reflect : Reflects p f
    reflect x u v = cong fst (free (x , v) (kerGroup≡ f (homPresℤ· j (x , v) (pos p) ∙ u)))

    reduced : Reduced p H → Reduced p G
    reduced low x t = reflect _ t (homPresℤ· f x (pos p)
      ∙ low _ (cong (pos p ℤ[ H ]·_) (sym (homPresℤ· f x (pos p)))
        ∙ send {n = p} f _ t))
