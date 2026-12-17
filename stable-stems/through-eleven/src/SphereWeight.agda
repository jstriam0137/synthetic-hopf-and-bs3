{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereWeight where

-- The integral Hopf invariant measures the second axis of the wedge.
-- It vanishes on the suspended first axis, has absolute value one on
-- q, and reads two up to sign on the looped Whitehead square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; idfun∙)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; ·IdR)
import Cubical.Data.Nat as Nat
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Degree using (degree)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
import JoinDegree

module At (n : Nat.ℕ) where
  S = S₊∙ (Nat.suc n)
  G = π'Gr n S
  gen = ST.∣ idfun∙ S ∣₂
  coord = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)

  abstract
    coordinate : (f : GroupHom G ℤGroup) → fst f gen ≡ pos 1 →
      (x : fst G) (k : ℤ) → x ≡ k ℤ[ G ]· gen → fst f x ≡ k
    coordinate f h x k e = cong (fst f) e ∙ homPresℤ· f gen k
      ∙ cong (k ℤ[ ℤGroup ]·_) h ∙ sym (ℤ·≡· k (pos 1)) ∙ ·IdR k

    measure : (f : GroupHom G ℤGroup) → abs (fst f gen) ≡ 1 →
      (x : fst G) (k : ℤ) → x ≡ k ℤ[ G ]· gen → abs k ≡ abs (fst f x)
    measure f h x k e = sym (Nat.·-identityʳ (abs k))
        ∙ cong (abs k Nat.·_) (sym h)
        ∙ sym (abs· k (fst f gen))
        ∙ cong abs (ℤ·≡· k (fst f gen)
          ∙ sym (homPresℤ· f gen k) ∙ cong (fst f) (sym e))

    result : (f : GroupHom G ℤGroup) → abs (fst f gen) ≡ 1 →
      (x : S →∙ S) → abs (degree (Nat.suc n) (fst x)) ≡ abs (fst f ST.∣ x ∣₂)
    result f h x =
      cong abs (JoinDegree.pointed n x ∙ coordinate coord (πₙ'Sⁿ≅ℤ-idfun∙ n) ST.∣ x ∣₂ (fst i) (snd i))
      ∙ measure f h ST.∣ x ∣₂ (fst i) (snd i)
      where
      i : Σ[ k ∈ ℤ ] ST.∣ x ∣₂ ≡ k ℤ[ G ]· gen
      i = πₙ'Sⁿ-gen-by-idfun n ST.∣ x ∣₂
